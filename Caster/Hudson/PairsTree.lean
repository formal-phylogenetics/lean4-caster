module

public import Caster.Hudson.PairsPopulation
public import Caster.Hudson.PairTree

/-!
# Two pairs of sites leaving each population of the species tree

Under the multispecies coalescent with recombination, when the total rate `R` between the pairs
`A = (a, a')` and `B = (b, b')` is at least `2 |X|`, the pair views of the two pairs leaving the
population of each cluster other than the root have a joint law within `∑ c(C) / R` of the product
of their laws (`views_leaving_close`), the sum over the clusters `C` below, with
`c(C) = 8 |X|² + 64 |X|⁴ + 32 |X|³ (e^{ℓ(C)} - 1)` and `ℓ(C)` the length of the branch above `C`.
In the root population, the eventual forests of the two pairs are within `∑ c(C) / R` over all the
clusters (`views_root_close`).

## Proof

As `pair_leaving_close`: the pairs entering a population are unions of independent pairs, one for
each child, and the bound passes to products and images (`views_entering_close`); in each
population, the two pairs leaving it are within `c(C) / R` of the product of their kernels
(`pairs_leave_close`, `pairs_ev_close`), and each kernel gives the law of its pair
(`map_outPop_pairView`, `map_evPair`): `pairs_population`.
-/

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

open Finset MeasureTheory ProbabilityTheory Phylogenetics Wastral
open scoped ENNReal

namespace Caster.Hudson

variable {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}

/-! ### Kernels of pairs -/

/-- The mixture of a product of two kernels by a product law is the product of the mixtures. -/
private theorem bind_prod_kernels {β₁ β₂ γ₁ γ₂ : Type*} [MeasurableSpace β₁] [MeasurableSpace β₂]
    [MeasurableSpace γ₁] [MeasurableSpace γ₂] {κ₁ : β₁ → Measure γ₁} {κ₂ : β₂ → Measure γ₂}
    (h₁ : Measurable κ₁) (h₂ : Measurable κ₂) [∀ o, IsProbabilityMeasure (κ₁ o)]
    [∀ o, IsProbabilityMeasure (κ₂ o)] (μ : Measure β₁) (ν : Measure β₂)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    Measurable (fun o : β₁ × β₂ => (κ₁ o.1).prod (κ₂ o.2)) ∧
      (μ.prod ν).bind (fun o => (κ₁ o.1).prod (κ₂ o.2)) = (μ.bind κ₁).prod (ν.bind κ₂) := by
  let K₁ : Kernel (β₁ × β₂) γ₁ := (⟨κ₁, h₁⟩ : Kernel β₁ γ₁).comap Prod.fst measurable_fst
  let K₂ : Kernel (β₁ × β₂) γ₂ := (⟨κ₂, h₂⟩ : Kernel β₂ γ₂).comap Prod.snd measurable_snd
  have : IsMarkovKernel K₁ := ⟨fun p => by simp only [K₁, Kernel.comap_apply]; infer_instance⟩
  have : IsMarkovKernel K₂ := ⟨fun p => by simp only [K₂, Kernel.comap_apply]; infer_instance⟩
  have e : (fun o : β₁ × β₂ => (κ₁ o.1).prod (κ₂ o.2)) = ⇑(K₁ ×ₖ K₂) := by
    funext o
    rw [Kernel.prod_apply]
    rfl
  have hm : Measurable (fun o : β₁ × β₂ => (κ₁ o.1).prod (κ₂ o.2)) := by
    rw [e]
    exact Kernel.measurable _
  refine ⟨hm, ?_⟩
  have := hudson_isProbabilityMeasure_bind (μ := μ) h₁ fun _ => inferInstance
  have := hudson_isProbabilityMeasure_bind (μ := ν) h₂ fun _ => inferInstance
  refine (Measure.prod_eq fun s₁ s₂ hs₁ hs₂ => ?_).symm
  rw [Measure.bind_apply (hs₁.prod hs₂) hm.aemeasurable, Measure.bind_apply hs₁ h₁.aemeasurable,
    Measure.bind_apply hs₂ h₂.aemeasurable]
  simp only [Measure.prod_prod]
  exact lintegral_prod_mul ((Measure.measurable_coe hs₁).comp h₁).aemeasurable
    ((Measure.measurable_coe hs₂).comp h₂).aemeasurable

/-- **Two observations leaving a population**: when the two observations entering the population
of `A` are within `ε` of the product of their laws, and, from every entering state, the pair `Φ`
leaving it is within `δ` of the product of two kernels of the two entering observations, each of
which gives the law of its component of `Φ`, then the pair leaving `A` is within `δ + ε` of the
product of its laws. -/
theorem pairs_population [Nonempty X] (σ : SpeciesTree X) (r : ℕ → ℝ) (A : Finset X) (t : ℝ)
    {β₁ β₂ γ₁ γ₂ : Type*} [MeasurableSpace β₁] [MeasurableSpace β₂] [MeasurableSpace γ₁]
    [MeasurableSpace γ₂] (Φ : State X k × ℝ → (ℕ → ℝ × ℝ) → γ₁ × γ₂)
    (hΦm : Measurable fun q : (ℕ → ℝ × ℝ) × (Finset X → ℕ → ℝ × ℝ) =>
      Φ (enteringState (k := k) σ r q.2 A, t) q.1)
    (E₁ : (Finset X → ℕ → ℝ × ℝ) → β₁) (E₂ : (Finset X → ℕ → ℝ × ℝ) → β₂)
    (hE₁ : Measurable E₁) (hE₂ : Measurable E₂)
    {κ₁ : β₁ → Measure γ₁} {κ₂ : β₂ → Measure γ₂} (hκ₁ : Measurable κ₁) (hκ₂ : Measurable κ₂)
    [∀ o, IsProbabilityMeasure (κ₁ o)] [∀ o, IsProbabilityMeasure (κ₂ o)] {δ ε : ℝ≥0∞}
    (hclose : ∀ η, TVClose (popSourceLaw.map (Φ (enteringState (k := k) σ r η A, t)))
      ((κ₁ (E₁ η)).prod (κ₂ (E₂ η))) δ)
    (hlaw₁ : ∀ η, popSourceLaw.map (fun ω => (Φ (enteringState (k := k) σ r η A, t) ω).1) = κ₁
        (E₁ η))
    (hlaw₂ : ∀ η, popSourceLaw.map (fun ω => (Φ (enteringState (k := k) σ r η A, t) ω).2) = κ₂
        (E₂ η))
    (hE : TVClose ((hudsonLaw X).map fun η => (E₁ η, E₂ η))
      (((hudsonLaw X).map E₁).prod ((hudsonLaw X).map E₂)) ε) :
    TVClose ((hudsonLaw X).map fun η => Φ (enteringState (k := k) σ r η A, t) (η A))
      (((hudsonLaw X).map fun η => (Φ (enteringState (k := k) σ r η A, t) (η A)).1).prod
        ((hudsonLaw X).map fun η => (Φ (enteringState (k := k) σ r η A, t) (η A)).2))
      (δ + ε) := by
  have hEp : Measurable fun η => (E₁ η, E₂ η) := hE₁.prodMk hE₂
  have hb := bind_prod_kernels hκ₁ hκ₂ ((hudsonLaw X).map E₁) ((hudsonLaw X).map E₂)
  set K : β₁ × β₂ → Measure (γ₁ × γ₂) := fun o => (κ₁ o.1).prod (κ₂ o.2)
  have hKm : Measurable K := hb.1
  have hm : ∀ η, Measurable (Φ (enteringState (k := k) σ r η A, t)) := fun η =>
    hΦm.comp (measurable_id.prodMk measurable_const)
  -- the pair leaving `A` is within `δ` of the mixture of the product of the kernels
  have h1 : TVClose ((hudsonLaw X).map fun η => Φ (enteringState (k := k) σ r η A, t) (η A))
      (((hudsonLaw X).map fun η => (E₁ η, E₂ η)).bind K) δ := by
    intro S hS
    have hK : Measurable fun o => K o S := (Measure.measurable_coe hS).comp hKm
    rw [hudson_map_population_apply σ r A t Φ hΦm hS, Measure.bind_apply hS hKm.aemeasurable,
      lintegral_map hK hEp]
    have hc : ∀ η, popSourceLaw {ω | Φ (enteringState (k := k) σ r η A, t) ω ∈ S} ≤
          K (E₁ η, E₂ η) S + δ ∧
        K (E₁ η, E₂ η) S ≤
          popSourceLaw {ω | Φ (enteringState (k := k) σ r η A, t) ω ∈ S} + δ := by
      intro η
      have := hclose η S hS
      rwa [Measure.map_apply (hm η) hS] at this
    constructor
    · calc _ ≤ ∫⁻ η, (K (E₁ η, E₂ η) S + δ) ∂hudsonLaw X := lintegral_mono fun η => (hc η).1
        _ = _ := by
          rw [lintegral_add_right' _ aemeasurable_const, lintegral_const, measure_univ, mul_one]
    · calc _ ≤ ∫⁻ η, (popSourceLaw {ω | Φ (enteringState (k := k) σ r η A, t) ω ∈ S} + δ)
            ∂hudsonLaw X := lintegral_mono fun η => (hc η).2
        _ = _ := by
          rw [lintegral_add_right' _ aemeasurable_const, lintegral_const, measure_univ, mul_one]
  have h2 := hE.bind hKm fun _ => inferInstance
  -- the components
  have hc₁ : (hudsonLaw X).map (fun η => (Φ (enteringState (k := k) σ r η A, t) (η A)).1) =
      ((hudsonLaw X).map E₁).bind κ₁ := by
    ext S hS
    have hk : Measurable fun o => κ₁ o S := (Measure.measurable_coe hS).comp hκ₁
    rw [hudson_map_population_apply σ r A t (fun st ω => (Φ st ω).1) (measurable_fst.comp hΦm) hS,
      Measure.bind_apply hS hκ₁.aemeasurable, lintegral_map hk hE₁]
    refine lintegral_congr fun η => ?_
    have hm1 : Measurable fun ω => (Φ (enteringState (k := k) σ r η A, t) ω).1 :=
      measurable_fst.comp (hm η)
    rw [← hlaw₁ η, Measure.map_apply hm1 hS]
    rfl
  have hc₂ : (hudsonLaw X).map (fun η => (Φ (enteringState (k := k) σ r η A, t) (η A)).2) =
      ((hudsonLaw X).map E₂).bind κ₂ := by
    ext S hS
    have hk : Measurable fun o => κ₂ o S := (Measure.measurable_coe hS).comp hκ₂
    rw [hudson_map_population_apply σ r A t (fun st ω => (Φ st ω).2) (measurable_snd.comp hΦm) hS,
      Measure.bind_apply hS hκ₂.aemeasurable, lintegral_map hk hE₂]
    refine lintegral_congr fun η => ?_
    have hm2 : Measurable fun ω => (Φ (enteringState (k := k) σ r η A, t) ω).2 :=
      measurable_snd.comp (hm η)
    rw [← hlaw₂ η, Measure.map_apply hm2 hS]
    rfl
  have h := h1.trans h2
  rwa [hb.2, ← hc₁, ← hc₂] at h

/-! ### The views entering a population -/

/-- The union of two pairs of pair views, pair by pair. -/
def viewsUnion (p q : PairView X × PairView X) : PairView X × PairView X :=
  (p.1.union q.1, p.2.union q.2)

private theorem measurable_viewsUnion :
    Measurable fun p : (PairView X × PairView X) × (PairView X × PairView X) =>
      viewsUnion p.1 p.2 :=
  (measurable_pairView_union.comp ((measurable_fst.comp measurable_fst).prodMk
    (measurable_fst.comp measurable_snd))).prodMk
    (measurable_pairView_union.comp ((measurable_snd.comp measurable_fst).prodMk
      (measurable_snd.comp measurable_snd)))

private theorem foldr_viewsUnion {α : Type*} (l : List α) (F G : α → PairView X)
    (e₁ e₂ : PairView X) :
    l.foldr (fun B o => viewsUnion (F B, G B) o) (e₁, e₂) =
      (l.foldr (fun B o => (F B).union o) e₁, l.foldr (fun B o => (G B).union o) e₂) := by
  induction l with
  | nil => rfl
  | cons B l ih => simp only [List.foldr_cons, ih]; rfl

/-- **The views entering a population**: when the pair views leaving the children of `A` are
within `ε B` of the products of their laws, the pair views entering `A` are within `∑ ε B` of the
product of their laws. -/
theorem views_entering_close [Nonempty X] (σ : SpeciesTree X) (r : ℕ → ℝ) (a a' b b' : Fin k)
    {A : Finset X} (hA : A ∈ σ.clusters) (ε : Finset X → ℝ≥0∞)
    (hIH : ∀ B ∈ childClusters σ.clusters A,
      TVClose ((hudsonLaw X).map fun η =>
          (pairView a a' (leavingState (k := k) σ r η B), pairView b b' (leavingState σ r η B)))
        (((hudsonLaw X).map fun η => pairView a a' (leavingState (k := k) σ r η B)).prod
          ((hudsonLaw X).map fun η => pairView b b' (leavingState (k := k) σ r η B))) (ε B)) :
    TVClose ((hudsonLaw X).map fun η =>
        (pairView a a' (enteringState (k := k) σ r η A), pairView b b' (enteringState σ r η A)))
      (((hudsonLaw X).map fun η => pairView a a' (enteringState (k := k) σ r η A)).prod
        ((hudsonLaw X).map fun η => pairView b b' (enteringState (k := k) σ r η A)))
      ((childClusters σ.clusters A).toList.map ε).sum := by
  set l := (childClusters σ.clusters A).toList with hl
  have hcl : ∀ B ∈ l, B ∈ σ.clusters := fun B hB => (mem_childClusters.1 (Finset.mem_toList.1 hB)).1
  have hU : Measurable fun o : PairView X => ((sampleView σ A).union o).settle :=
    measurable_pairView_settle.comp (measurable_pairView_union.comp
      (measurable_const.prodMk measurable_id))
  set u : PairView X × PairView X → PairView X × PairView X := fun p =>
    (((sampleView σ A).union p.1).settle, ((sampleView σ A).union p.2).settle) with hu_def
  have hu : Measurable u := (hU.comp measurable_fst).prodMk (hU.comp measurable_snd)
  set e₀ : PairView X × PairView X := (PairView.empty, PairView.empty)
  have hent : ∀ (c c' : Fin k) η, pairView c c' (enteringState (k := k) σ r η A) =
      ((sampleView σ A).union (l.foldr (fun B o =>
        (pairView c c' (leavingState (k := k) σ r η B)).union o) PairView.empty)).settle :=
    fun c c' η => pairView_enteringState σ r η hA c c'
  set ν₂ : Finset X → Measure ((ℕ → ℝ × ℝ) × (ℕ → ℝ × ℝ)) := fun _ =>
    popSourceLaw.prod popSourceLaw
  have hmp := measurePreserving_arrowProdEquivProdArrow (ℕ → ℝ × ℝ) (ℕ → ℝ × ℝ) (Finset X)
    (fun _ => popSourceLaw) (fun _ => popSourceLaw)
  set ep := MeasurableEquiv.arrowProdEquivProdArrow (ℕ → ℝ × ℝ) (ℕ → ℝ × ℝ) (Finset X)
  have hep : Measurable ep := ep.measurable
  have hLa := measurable_pairView_leaving (k := k) σ r a a'
  have hLb := measurable_pairView_leaving (k := k) σ r b b'
  have hEa := measurable_pairView_entering (k := k) σ r a a' A
  have hEb := measurable_pairView_entering (k := k) σ r b b' A
  let P : Finset X → (Finset X → ℕ → ℝ × ℝ) → PairView X × PairView X := fun B η =>
    (pairView a a' (leavingState (k := k) σ r η B), pairView b b' (leavingState σ r η B))
  let Q : Finset X → (Finset X → (ℕ → ℝ × ℝ) × (ℕ → ℝ × ℝ)) → PairView X × PairView X :=
    fun B ζ => Prod.map (fun η => pairView a a' (leavingState (k := k) σ r η B))
      (fun η => pairView b b' (leavingState (k := k) σ r η B)) (ep ζ)
  have hP : ∀ B ∈ l, Measurable (P B) := fun B _ => (hLa B).prodMk (hLb B)
  have hQ : ∀ B ∈ l, Measurable (Q B) := fun B _ => ((hLa B).prodMap (hLb B)).comp hep
  have hPd : ∀ B ∈ l, ∀ η η', (∀ C ∈ σ.clusters, C ⊆ B → η C = η' C) → P B η = P B η' := by
    intro B hB η η' h
    simp only [P, (leavingState_congr σ r _ rfl (hcl B hB) h).2]
  have hQd : ∀ B ∈ l, ∀ ζ ζ', (∀ C ∈ σ.clusters, C ⊆ B → ζ C = ζ' C) → Q B ζ = Q B ζ' := by
    intro B hB ζ ζ' h
    have h1 := (leavingState_congr (k := k) σ r (η := (ep ζ).1) (η' := (ep ζ').1) _ rfl
      (hcl B hB) fun C hC hCB => by simp [ep, MeasurableEquiv.arrowProdEquivProdArrow,
        Equiv.arrowProdEquivProdArrow, h C hC hCB]).2
    have h2 := (leavingState_congr (k := k) σ r (η := (ep ζ).2) (η' := (ep ζ').2) _ rfl
      (hcl B hB) fun C hC hCB => by simp [ep, MeasurableEquiv.arrowProdEquivProdArrow,
        Equiv.arrowProdEquivProdArrow, h C hC hCB]).2
    simp only [Q, Prod.map, h1, h2]
  have eL : (fun η => (pairView a a' (enteringState (k := k) σ r η A),
      pairView b b' (enteringState (k := k) σ r η A))) =
      u ∘ fun η => l.foldr (fun B o => viewsUnion (P B η) o) e₀ := by
    funext η
    simp only [Function.comp_apply, P, e₀, foldr_viewsUnion, hent, u]
  have hL := pi_map_foldr (ν := fun _ : Finset X => popSourceLaw) σ measurable_viewsUnion e₀ P l
    hcl (hudson_pairwise_children σ) hP hPd
  have eR : ((hudsonLaw X).map fun η => pairView a a' (enteringState (k := k) σ r η A)).prod
      ((hudsonLaw X).map fun η => pairView b b' (enteringState (k := k) σ r η A)) =
      ((Measure.pi ν₂).map fun ζ => l.foldr (fun B o => viewsUnion (Q B ζ) o) e₀).map u := by
    rw [Measure.map_prod_map _ _ hEa hEb, hudsonLaw, ← hmp.map_eq,
      Measure.map_map (hEa.prodMap hEb) hep,
      Measure.map_map hu (hudson_measurable_foldr measurable_viewsUnion e₀ Q l hQ)]
    congr 1
    funext ζ
    simp only [Function.comp_apply, Q, Prod.map, e₀, foldr_viewsUnion, hent, u]
  have hR := pi_map_foldr (ν := ν₂) σ measurable_viewsUnion e₀ Q l hcl
    (hudson_pairwise_children σ) hQ hQd
  have hQlaw : ∀ B, (Measure.pi ν₂).map (Q B) =
      ((hudsonLaw X).map fun η => pairView a a' (leavingState (k := k) σ r η B)).prod
        ((hudsonLaw X).map fun η => pairView b b' (leavingState (k := k) σ r η B)) := by
    intro B
    rw [Measure.map_prod_map _ _ (hLa B) (hLb B), hudsonLaw, ← hmp.map_eq,
      Measure.map_map ((hLa B).prodMap (hLb B)) hep]
    rfl
  rw [eL, ← Measure.map_map hu (hudson_measurable_foldr measurable_viewsUnion e₀ P l hP), eR,
    hudsonLaw, hL, hR]
  refine TVClose.map ?_ hu
  have hprob : ∀ B, IsProbabilityMeasure ((hudsonLaw X).map (P B)) := fun B => inferInstance
  have hprob' : ∀ B, IsProbabilityMeasure ((Measure.pi ν₂).map (Q B)) := fun B => inferInstance
  refine TVClose.foldLaw measurable_viewsUnion e₀ (fun B => (hudsonLaw X).map (P B))
    (fun B => (Measure.pi ν₂).map (Q B)) ε l (fun B _ => hprob B)
        (fun B _ => hprob' B) fun B hB => ?_
  rw [hQlaw B]
  exact hIH B (Finset.mem_toList.1 hB)

/-! ### The bound of each population -/

/-- The cost `c(C) = 8 |X|² + 64 |X|⁴ + V(ℓ(C))` of the population of the cluster `C`, per unit of
the rate `R` between the pairs, with `ℓ(C)` the length of the branch above `C` and
`V(τ) = 32 |X|³ (e^τ - 1)` the cost of the time remaining. -/
def pairsCost (σ : SpeciesTree X) (C : Finset X) : ℝ :=
  8 * (Fintype.card X : ℝ) ^ 2 + 64 * (Fintype.card X : ℝ) ^ 4 +
    timePot (Fintype.card X) (σ.length C)

theorem pairsCost_nonneg (σ : SpeciesTree X) (C : Finset X) : 0 ≤ pairsCost σ C :=
  add_nonneg (by positivity) (timePot_nonneg _ _)

/-- The bound `∑ c(C) / R` of the clusters `C ⊆ A`. -/
def pairsErr (σ : SpeciesTree X) (R : ℝ) (A : Finset X) : ℝ≥0∞ :=
  ∑ C ∈ σ.clusters.filter (· ⊆ A), ENNReal.ofReal (pairsCost σ C / R)

/-- The clusters contained in the children of `A` are clusters properly contained in `A`, each in
one child: a sum of weights over them and `A` is at most the sum over the clusters in `A`. -/
private theorem sum_children_filter_le (σ : SpeciesTree X) {A : Finset X} (hA : A ∈ σ.clusters)
    (w : Finset X → ℝ≥0∞) :
    w A + ((childClusters σ.clusters A).toList.map fun B =>
        ∑ C ∈ σ.clusters.filter (· ⊆ B), w C).sum ≤
      ∑ C ∈ σ.clusters.filter (· ⊆ A), w C := by
  rw [Finset.sum_map_toList]
  have hdisj : ((childClusters σ.clusters A : Finset (Finset X)) : Set (Finset X)).PairwiseDisjoint
      fun B => σ.clusters.filter (· ⊆ B) := by
    intro B hB C hC hBC
    rw [Function.onFun, Finset.disjoint_left]
    intro D hDB hDC
    obtain ⟨y, hy⟩ := σ.nonempty_of_mem D (mem_filter.1 hDB).1
    exact Finset.disjoint_left.1 (σ.isHierarchy.disjoint_of_mem_childClusters hB hC hBC)
      ((mem_filter.1 hDB).2 hy) ((mem_filter.1 hDC).2 hy)
  rw [← Finset.sum_biUnion hdisj]
  have hsub : (childClusters σ.clusters A).biUnion (fun B => σ.clusters.filter (· ⊆ B)) ⊆
      (σ.clusters.filter (· ⊆ A)).erase A := by
    intro D hD
    obtain ⟨B, hB, hDB⟩ := mem_biUnion.1 hD
    have hBc := mem_childClusters.1 hB
    have hDA : D ⊂ A := lt_of_le_of_lt (mem_filter.1 hDB).2 hBc.2.1
    exact mem_erase.2 ⟨ne_of_lt hDA, mem_filter.2 ⟨(mem_filter.1 hDB).1, hDA.subset⟩⟩
  have hmem : A ∈ σ.clusters.filter (· ⊆ A) := mem_filter.2 ⟨hA, subset_rfl⟩
  rw [← Finset.add_sum_erase _ _ hmem]
  exact add_le_add le_rfl (Finset.sum_le_sum_of_subset hsub)

/-! ### The pairs leaving each population -/

section Tree

variable [Nonempty X] (σ : SpeciesTree X) {r : ℕ → ℝ}

/-- **The views of two pairs leaving each population other than the root**: when the rate `R`
between the pairs is at least `2 |X|`, their joint law is within `∑ c(C) / R` of the product of
their laws, over the clusters `C ⊆ A`. -/
theorem views_leaving_close (hr : ∀ b, 0 ≤ r b) {a a' b b' : Fin k} (h₁ : a < a') (h₂ : a' < b)
    (h₃ : b < b') (hRN : 2 * (Fintype.card X : ℝ) ≤ gapRate r a' b) :
    ∀ (n : ℕ) {A : Finset X}, A.card = n → A ∈ σ.clusters → A ≠ univ →
      TVClose ((hudsonLaw X).map fun η =>
          (pairView a a' (leavingState (k := k) σ r η A), pairView b b' (leavingState σ r η A)))
        (((hudsonLaw X).map fun η => pairView a a' (leavingState (k := k) σ r η A)).prod
          ((hudsonLaw X).map fun η => pairView b b' (leavingState (k := k) σ r η A)))
        (pairsErr σ (gapRate r a' b) A) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  set N := Fintype.card X
  set R := gapRate r a' b
  have hN : (0 : ℝ) < N := by exact_mod_cast Fintype.card_pos
  have hR : 0 < R := by linarith
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A hn hA hAu
  have hIH : ∀ B ∈ childClusters σ.clusters A,
      TVClose ((hudsonLaw X).map fun η =>
          (pairView a a' (leavingState (k := k) σ r η B), pairView b b' (leavingState σ r η B)))
        (((hudsonLaw X).map fun η => pairView a a' (leavingState (k := k) σ r η B)).prod
          ((hudsonLaw X).map fun η => pairView b b' (leavingState (k := k) σ r η B)))
        (pairsErr σ R B) := by
    intro B hB
    have hBc := mem_childClusters.1 hB
    refine ih B.card (by rw [← hn]; exact Finset.card_lt_card hBc.2.1) rfl hBc.1 ?_
    rintro rfl
    exact absurd hBc.2.1 (not_ssubset_of_subset (subset_univ A))
  have hE := views_entering_close σ r a a' b b' hA (pairsErr σ R) hIH
  set t := speciesHeight σ A
  set T := speciesHeight σ A + σ.length A
  have htop : populationTop σ A = (T : WithTop ℝ) := by rw [populationTop, ite_eq_right hAu]
  have hG : GoodState fun q : (ℕ → ℝ × ℝ) × (Finset X → ℕ → ℝ × ℝ) =>
      (enteringState (k := k) σ r q.2 A, t) :=
    ((goodState_enteringState_leavingState σ r x _ rfl).1.comp measurable_snd).withTime
      measurable_const
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : State X k × ℝ → (ℕ → ℝ × ℝ) → PairView X × PairView X,
      Φ = fun st ω => (pairView a a' (outPop r T st ω), pairView b b' (outPop r T st ω)) :=
    ⟨_, rfl⟩
  have hO := hG.outPop x r T measurable_fst (measurable_const (a := (0 : ℝ)))
  have hΦm : Measurable fun q : (ℕ → ℝ × ℝ) × (Finset X → ℕ → ℝ × ℝ) =>
      Φ (enteringState (k := k) σ r q.2 A, t) q.1 := by
    rw [hΦ]
    exact (hO.measurable_pairView a a').prodMk (hO.measurable_pairView b b')
  have hvs : ∀ η, (enteringState (k := k) σ r η A).Valid ∧
      (enteringState (k := k) σ r η A).Settled := fun η =>
    ⟨(valid_covers (k := k) σ r η _ rfl hA).1.1, by
      rw [enteringState_eq_settle]
      exact State.settled_settle _⟩
  have hδ : ∀ η, TVClose (popSourceLaw.map (Φ (enteringState (k := k) σ r η A, t)))
      ((leaveKernel (pairRate r a a') T t (pairView a a' (enteringState (k := k) σ r η A))).prod
        (leaveKernel (pairRate r b b') T t (pairView b b' (enteringState (k := k) σ r η A))))
      (ENNReal.ofReal (pairsCost σ A / R)) := by
    intro η S hS
    obtain ⟨hv, hset⟩ := hvs η
    have hm : Measurable (Φ (enteringState (k := k) σ r η A, t)) :=
      hΦm.comp (measurable_id.prodMk measurable_const)
    have e : popSourceLaw.map (Φ (enteringState (k := k) σ r η A, t)) S =
        pairsLeaveP r T a a' b b' S (enteringState σ r η A, t) := by
      rw [Measure.map_apply hm hS]
      refine measure_congr ((ae_outPopD_eq hr T
        (st := (enteringState (k := k) σ r η A, t)) hv).mono fun ω h => ?_)
      show (ω ∈ {ω | Φ (enteringState (k := k) σ r η A, t) ω ∈ S}) ↔
        (ω ∈ {ω | (pairView a a' (outPopD r T (enteringState (k := k) σ r η A, t) ω),
          pairView b b' (outPopD r T (enteringState (k := k) σ r η A, t) ω)) ∈ S})
      simp only [Set.mem_ofPred_eq, hΦ, h]
    have hpot : ENNReal.ofReal (pairsPot N R ((enteringState (k := k) σ r η A).nAB a a' b b')
        (T - t)) ≤ ENNReal.ofReal (pairsCost σ A / R) := by
      refine ENNReal.ofReal_le_ofReal ?_
      have hℓ : (((enteringState (k := k) σ r η A).nAB a a' b b' : ℕ) : ℝ) ≤ 2 * N := by
        exact_mod_cast State.nAB_le hv a a' b b'
      have hTt : T - t = σ.length A := by simp only [T, t]; ring
      rw [pairsPot, pairsCost, hTt]
      refine div_le_div_of_nonneg_right ?_ hR.le
      nlinarith [mul_le_mul_of_nonneg_left hℓ (by positivity : (0 : ℝ) ≤ 4 * N),
        pow_nonneg hN.le 4]
    obtain ⟨c1, c2⟩ := pairs_leave_close hr h₁ h₂ h₃ hRN T hS _ t hv hset
    rw [e]
    exact ⟨c1.trans (add_le_add le_rfl hpot), c2.trans (add_le_add le_rfl hpot)⟩
  have hP := pairs_population σ r A t Φ hΦm
    (fun η => pairView a a' (enteringState (k := k) σ r η A))
    (fun η => pairView b b' (enteringState (k := k) σ r η A))
    (measurable_pairView_entering σ r a a' A) (measurable_pairView_entering σ r b b' A)
    (measurable_leaveKernel (pairRate r a a') T t) (measurable_leaveKernel (pairRate r b b') T t)
    hδ (fun η => by simp only [hΦ]; exact map_outPop_pairView hr h₁ T (hvs η).1 (hvs η).2 t)
    (fun η => by simp only [hΦ]; exact map_outPop_pairView hr h₃ T (hvs η).1 (hvs η).2 t) hE
  have e : ∀ (c c' : Fin k) η, pairView c c' (leavingState (k := k) σ r η A) =
      pairView c c' (outPop r T (enteringState (k := k) σ r η A, t) (η A)) := by
    intro c c' η
    rw [leavingState_eq, htop]
  have e₁ : (fun η => (pairView a a' (leavingState (k := k) σ r η A),
      pairView b b' (leavingState (k := k) σ r η A))) =
      fun η => Φ (enteringState (k := k) σ r η A, t) (η A) := by
    funext η
    rw [e, e, hΦ]
  have e₂ : ∀ c c' : Fin k, (fun η => pairView c c' (leavingState (k := k) σ r η A)) =
      fun η => pairView c c' (outPop r T (enteringState (k := k) σ r η A, t) (η A)) :=
    fun c c' => funext (e c c')
  rw [e₁, e₂ a a', e₂ b b']
  simp only [hΦ] at hP ⊢
  exact hP.mono (sum_children_filter_le σ hA fun C => ENNReal.ofReal (pairsCost σ C / R))

/-- **The eventual forests of two pairs in the root population**: when the rate `R` between the
pairs is at least `2 |X|`, their joint law is within `∑ c(C) / R` of the product of their laws,
over all the clusters `C`. -/
theorem views_root_close (hr : ∀ b, 0 ≤ r b) {a a' b b' : Fin k} (h₁ : a < a') (h₂ : a' < b)
    (h₃ : b < b') (hRN : 2 * (Fintype.card X : ℝ) ≤ gapRate r a' b) :
    TVClose ((hudsonLaw X).map fun η =>
        ((rootObs σ r a η, rootObs σ r a' η), (rootObs σ r b η, rootObs σ r b' η)))
      (((hudsonLaw X).map fun η => (rootObs σ r a η, rootObs σ r a' η)).prod
        ((hudsonLaw X).map fun η => (rootObs σ r b η, rootObs σ r b' η)))
      (pairsErr σ (gapRate r a' b) univ) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  set N := Fintype.card X
  set R := gapRate r a' b
  have hN : (0 : ℝ) < N := by exact_mod_cast Fintype.card_pos
  have hR : 0 < R := by linarith
  have hIH : ∀ B ∈ childClusters σ.clusters univ,
      TVClose ((hudsonLaw X).map fun η =>
          (pairView a a' (leavingState (k := k) σ r η B), pairView b b' (leavingState σ r η B)))
        (((hudsonLaw X).map fun η => pairView a a' (leavingState (k := k) σ r η B)).prod
          ((hudsonLaw X).map fun η => pairView b b' (leavingState (k := k) σ r η B)))
        (pairsErr σ R B) := by
    intro B hB
    have hBc := mem_childClusters.1 hB
    refine views_leaving_close σ hr h₁ h₂ h₃ hRN _ rfl hBc.1 ?_
    rintro rfl
    exact absurd hBc.2.1 (lt_irrefl _)
  have hE := views_entering_close σ r a a' b b' σ.univ_mem (pairsErr σ R) hIH
  set t := speciesHeight σ univ
  set top := populationTop σ univ
  have hG : GoodState fun q : (ℕ → ℝ × ℝ) × (Finset X → ℕ → ℝ × ℝ) =>
      (enteringState (k := k) σ r q.2 univ, t) :=
    ((goodState_enteringState_leavingState σ r x _ rfl).1.comp measurable_snd).withTime
      measurable_const
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : State X k × ℝ → (ℕ → ℝ × ℝ) →
      (ForestObs X × ForestObs X) × (ForestObs X × ForestObs X),
      Φ = fun st ω => (evPair r top a a' st ω, evPair r top b b' st ω) := ⟨_, rfl⟩
  have hΦm : Measurable fun q : (ℕ → ℝ × ℝ) × (Finset X → ℕ → ℝ × ℝ) =>
      Φ (enteringState (k := k) σ r q.2 univ, t) q.1 := by
    rw [hΦ]
    exact (hG.measurable_evPair r top a a' measurable_fst).prodMk
      (hG.measurable_evPair r top b b' measurable_fst)
  have hvs : ∀ η, (enteringState (k := k) σ r η univ).Valid ∧
      (enteringState (k := k) σ r η univ).Settled := fun η =>
    ⟨(valid_covers (k := k) σ r η _ rfl σ.univ_mem).1.1, by
      rw [enteringState_eq_settle]
      exact State.settled_settle _⟩
  have hδ : ∀ η, TVClose (popSourceLaw.map (Φ (enteringState (k := k) σ r η univ, t)))
      ((evKernel (pairRate r a a') top t (pairView a a' (enteringState (k := k) σ r η univ))).prod
        (evKernel (pairRate r b b') top t (pairView b b' (enteringState (k := k) σ r η univ))))
      (ENNReal.ofReal (pairsCost σ univ / R)) := by
    intro η S hS
    obtain ⟨hv, hset⟩ := hvs η
    have hm : Measurable (Φ (enteringState (k := k) σ r η univ, t)) :=
      hΦm.comp (measurable_id.prodMk measurable_const)
    have e : popSourceLaw.map (Φ (enteringState (k := k) σ r η univ, t)) S =
        pairsEvP r top a a' b b' S (enteringState σ r η univ, t) := by
      rw [Measure.map_apply hm hS, hΦ]
      rfl
    have hpot : ENNReal.ofReal (rootPot N R ((enteringState (k := k) σ r η univ).nAB a a' b b')
        ((enteringState (k := k) σ r η univ).count4 a a' b b')) ≤
        ENNReal.ofReal (pairsCost σ univ / R) := by
      refine ENNReal.ofReal_le_ofReal ?_
      have hℓ : (((enteringState (k := k) σ r η univ).nAB a a' b b' : ℕ) : ℝ) ≤ 2 * N := by
        exact_mod_cast State.nAB_le hv a a' b b'
      have hm4 : (((enteringState (k := k) σ r η univ).count4 a a' b b' : ℕ) : ℝ) ≤ 4 * N := by
        have := (hv.forest a).length_le
        have := (hv.forest a').length_le
        have := (hv.forest b).length_le
        have := (hv.forest b').length_le
        have : (enteringState (k := k) σ r η univ).count4 a a' b b' ≤ 4 * N := by
          unfold State.count4
          omega
        exact_mod_cast this
      rw [rootPot, pairsCost]
      refine div_le_div_of_nonneg_right ?_ hR.le
      nlinarith [mul_le_mul_of_nonneg_left hℓ (by positivity : (0 : ℝ) ≤ 4 * N),
        mul_le_mul_of_nonneg_left hm4 (by positivity : (0 : ℝ) ≤ 16 * (N : ℝ) ^ 3),
        timePot_nonneg N (σ.length univ)]
    obtain ⟨c1, c2⟩ := pairs_ev_close hr h₁ h₂ h₃ hRN top hS _
        (enteringState σ r η univ, t) hv hset rfl
    rw [e]
    exact ⟨c1.trans (add_le_add le_rfl hpot), c2.trans (add_le_add le_rfl hpot)⟩
  have hP := pairs_population σ r univ t Φ hΦm
    (fun η => pairView a a' (enteringState (k := k) σ r η univ))
    (fun η => pairView b b' (enteringState (k := k) σ r η univ))
    (measurable_pairView_entering σ r a a' univ) (measurable_pairView_entering σ r b b' univ)
    (measurable_evKernel (pairRate r a a') top t) (measurable_evKernel (pairRate r b b') top t)
    hδ (fun η => by simp only [hΦ]; exact map_evPair hr h₁ top (hvs η).1 (hvs η).2 t)
    (fun η => by simp only [hΦ]; exact map_evPair hr h₃ top (hvs η).1 (hvs η).2 t) hE
  have hc := sum_children_filter_le σ σ.univ_mem fun C => ENNReal.ofReal (pairsCost σ C / R)
  simp only [hΦ] at hP
  exact hP.mono hc

end Tree

end Caster.Hudson
