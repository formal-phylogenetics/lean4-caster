module

public import Caster.Hudson.Marginal
public import Caster.Hudson.PairPopulation
public import Mathlib.Probability.Kernel.Composition.Prod

/-!
# The forests of two sites leaving each population of the species tree

Under the multispecies coalescent with recombination, when the total rate `R` between the sites
`i < j` is at least `|X|`, the forests of the two sites leaving the population of each cluster `A`
other than the root have a joint law within `δ n_A` of the product of their laws
(`pair_leaving_close`), where `n_A` is the number of clusters of `σ` contained in `A` and
`δ = (2|X|² + 4|X|⁴) / R` (`pairDelta`). In the root population, the eventual forests of the two
sites have a joint law within `δ n` of the product of their laws, with `n` the number of clusters
of `σ` (`pair_root_close`).

## Proof

By induction on the clusters, as `map_leaving_eq`. The sources of distinct populations are
independent, so the pair of forests entering the population of `A` is the union of independent
pairs, one for each child (`pi_map_foldr`). The product of the laws of the two forests is the same
union for two independent copies of the sources (`MeasurableEquiv.arrowProdEquivProdArrow`), and
the bound passes to products and images (`TVClose.foldLaw`): `pair_entering_close`. In the
population of `A`, given the state entering it, the pair leaving it is within `δ` of two
independent Kingman coalescents on the two forests entering it (`tvClose_outPair`,
`tvClose_evPair`), and each of these has the law of the forest of its site leaving the population
(`law_outPop`, `law_evObs`): `pair_population`.
-/

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

open Finset MeasureTheory ProbabilityTheory Phylogenetics Wastral
open scoped ENNReal

namespace Caster.Hudson

variable {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}

/-! ### Laws built from independent parts -/

theorem hudson_isProbabilityMeasure_bind {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {κ : α → Measure β} (hκ : Measurable κ)
    (h1 : ∀ a, IsProbabilityMeasure (κ a)) : IsProbabilityMeasure (μ.bind κ) :=
  ⟨by rw [Measure.bind_apply MeasurableSet.univ hκ.aemeasurable,
    lintegral_congr fun a => (h1 a).measure_univ, lintegral_one, measure_univ]⟩

private theorem hudson_isProbabilityMeasure_foldLaw {β : Type*} [MeasurableSpace β] {op : β → β → β}
    (hop : Measurable fun p : β × β => op p.1 p.2) (e : β) :
    ∀ μs : List (Measure β), (∀ μ ∈ μs, IsProbabilityMeasure μ) →
      IsProbabilityMeasure (foldLaw op e μs)
  | [], _ => by rw [foldLaw]; infer_instance
  | μ :: μs, h => by
    have := h μ List.mem_cons_self
    have := hudson_isProbabilityMeasure_foldLaw hop e μs fun ν hν =>
      h ν (List.mem_cons_of_mem _ hν)
    rw [foldLaw]
    infer_instance

/-- **Combinations of independent parts**: combinations by a measurable operation of independent
parts with laws within `ε a` of each other are within `∑ ε a` of each other. -/
theorem TVClose.foldLaw {β ι : Type*} [MeasurableSpace β] {op : β → β → β}
    (hop : Measurable fun p : β × β => op p.1 p.2) (e : β) (μ ν : ι → Measure β)
    (ε : ι → ℝ≥0∞) :
    ∀ l : List ι, (∀ a ∈ l, IsProbabilityMeasure (μ a)) → (∀ a ∈ l, IsProbabilityMeasure (ν a)) →
      (∀ a ∈ l, TVClose (μ a) (ν a) (ε a)) →
      TVClose (Caster.Hudson.foldLaw op e (l.map μ)) (Caster.Hudson.foldLaw op e (l.map ν))
        (l.map ε).sum
  | [], _, _, _ => by
    simp only [List.map_nil, List.sum_nil]
    exact TVClose.of_eq rfl 0
  | a :: l, hμ, hν, h => by
    have := hμ a List.mem_cons_self
    have := hν a List.mem_cons_self
    have := hudson_isProbabilityMeasure_foldLaw hop e (l.map μ) fun m hm => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hm
      exact hμ b (List.mem_cons_of_mem _ hb)
    have := hudson_isProbabilityMeasure_foldLaw hop e (l.map ν) fun m hm => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hm
      exact hν b (List.mem_cons_of_mem _ hb)
    simp only [List.map_cons, List.sum_cons, Caster.Hudson.foldLaw]
    exact ((h a List.mem_cons_self).prod (TVClose.foldLaw hop e μ ν ε l
      (fun b hb => hμ b (List.mem_cons_of_mem _ hb)) (fun b hb => hν b (List.mem_cons_of_mem _ hb))
      fun b hb => h b (List.mem_cons_of_mem _ hb))).map hop

/-! ### Two independent coalescents -/

/-- Two independent Kingman coalescents on a pair of forests. -/
def kLawPair (N : ℕ) (t : ℝ) (top : WithTop ℝ) (o : ForestObs X × ForestObs X) :
    Measure (ForestObs X × ForestObs X) :=
  (kLaw N t top o.1).prod (kLaw N t top o.2)

instance (N : ℕ) (t : ℝ) (top : WithTop ℝ) (o : ForestObs X × ForestObs X) :
    IsProbabilityMeasure (kLawPair N t top o) := by
  unfold kLawPair
  infer_instance

private theorem measurable_kLawPair [Nonempty X] (N : ℕ) (t : ℝ) (top : WithTop ℝ) :
    Measurable (kLawPair (X := X) N t top) := by
  let κ : Kernel (ForestObs X) (ForestObs X) := ⟨kLaw N t top, measurable_kLaw N t top⟩
  have : IsMarkovKernel κ := ⟨fun o => inferInstanceAs (IsProbabilityMeasure (kLaw N t top o))⟩
  have e : kLawPair (X := X) N t top =
      ⇑((κ.comap Prod.fst measurable_fst) ×ₖ (κ.comap Prod.snd measurable_snd)) := by
    funext o
    rw [Kernel.prod_apply]
    rfl
  rw [e]
  exact Kernel.measurable _

/-- The mixture of `kLawPair` by a product law is the product of the mixtures of `kLaw`. -/
private theorem bind_kLawPair [Nonempty X] (N : ℕ) (t : ℝ) (top : WithTop ℝ)
    (μ ν : Measure (ForestObs X)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (μ.prod ν).bind (kLawPair N t top) =
      (μ.bind (kLaw N t top)).prod (ν.bind (kLaw N t top)) := by
  have hk := measurable_kLaw (X := X) N t top
  have := hudson_isProbabilityMeasure_bind (μ := μ) hk fun _ => inferInstance
  have := hudson_isProbabilityMeasure_bind (μ := ν) hk fun _ => inferInstance
  refine (Measure.prod_eq fun s₁ s₂ hs₁ hs₂ => ?_).symm
  rw [Measure.bind_apply (hs₁.prod hs₂) (measurable_kLawPair N t top).aemeasurable,
    Measure.bind_apply hs₁ hk.aemeasurable, Measure.bind_apply hs₂ hk.aemeasurable]
  simp only [kLawPair, Measure.prod_prod]
  exact lintegral_prod_mul ((Measure.measurable_coe hs₁).comp hk).aemeasurable
    ((Measure.measurable_coe hs₂).comp hk).aemeasurable

/-! ### Pairs of forests -/

/-- The union of two pairs of forests, site by site. -/
def pairUnion (p q : ForestObs X × ForestObs X) : ForestObs X × ForestObs X :=
  (p.1.union q.1, p.2.union q.2)

private theorem measurable_pairUnion :
    Measurable fun p : (ForestObs X × ForestObs X) × (ForestObs X × ForestObs X) =>
      pairUnion p.1 p.2 :=
  (hudson_measurable_union.comp ((measurable_fst.comp measurable_fst).prodMk
    (measurable_fst.comp measurable_snd))).prodMk
    (hudson_measurable_union.comp ((measurable_snd.comp measurable_fst).prodMk
      (measurable_snd.comp measurable_snd)))

private theorem foldr_pairUnion {α : Type*} (l : List α) (F G : α → ForestObs X)
    (e₁ e₂ : ForestObs X) :
    l.foldr (fun B o => pairUnion (F B, G B) o) (e₁, e₂) =
      (l.foldr (fun B o => (F B).union o) e₁, l.foldr (fun B o => (G B).union o) e₂) := by
  induction l with
  | nil => rfl
  | cons B l ih => simp only [List.foldr_cons, ih]; rfl

/-- The forest of the site `i` entering the population of `A`. -/
def enterObs (σ : SpeciesTree X) (r : ℕ → ℝ) (i : Fin k) (A : Finset X)
    (η : Finset X → ℕ → ℝ × ℝ) : ForestObs X :=
  forestObs ((enteringState σ r η A).forest i)

/-- The forest of the site `i` leaving the population of `A`. -/
def leaveObs (σ : SpeciesTree X) (r : ℕ → ℝ) (i : Fin k) (A : Finset X)
    (η : Finset X → ℕ → ℝ × ℝ) : ForestObs X :=
  forestObs ((leavingState σ r η A).forest i)

/-- The bound `(2|X|² + 4|X|⁴) / R` of one population, with `R` the total rate between the sites
`i` and `j`. -/
def pairDelta (X : Type*) [Fintype X] (r : ℕ → ℝ) (i j : Fin k) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 * (Fintype.card X : ℝ) ^ 2 + 4 * (Fintype.card X : ℝ) ^ 4) / pairRate r i j)

section Tree

variable [Nonempty X] (σ : SpeciesTree X) {r : ℕ → ℝ}

private theorem measurable_enterObs (r : ℕ → ℝ) (i : Fin k) (A : Finset X) :
    Measurable (enterObs σ r i A) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  exact Phylogenetics.GoodForest.measurable_forestObs
    ((goodState_enteringState_leavingState σ r x _ rfl).1.forest x i)

private theorem measurable_leaveObs (r : ℕ → ℝ) (i : Fin k) (A : Finset X) :
    Measurable (leaveObs σ r i A) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  exact Phylogenetics.GoodForest.measurable_forestObs
    ((goodState_enteringState_leavingState σ r x _ rfl).2.forest x i)

/-- The clusters contained in the children of `A` are clusters properly contained in `A`, each in
one child. -/
private theorem hudson_sum_card_children_le {A : Finset X} (hA : A ∈ σ.clusters) :
    ((childClusters σ.clusters A).toList.map fun B => (σ.clusters.filter (· ⊆ B)).card).sum + 1 ≤
      (σ.clusters.filter (· ⊆ A)).card := by
  rw [Finset.sum_map_toList]
  have hdisj : ((childClusters σ.clusters A : Finset (Finset X)) : Set (Finset X)).PairwiseDisjoint
      fun B => σ.clusters.filter (· ⊆ B) := by
    intro B hB C hC hBC
    rw [Function.onFun, Finset.disjoint_left]
    intro D hDB hDC
    obtain ⟨y, hy⟩ := σ.nonempty_of_mem D (mem_filter.1 hDB).1
    exact Finset.disjoint_left.1 (σ.isHierarchy.disjoint_of_mem_childClusters hB hC hBC)
      ((mem_filter.1 hDB).2 hy) ((mem_filter.1 hDC).2 hy)
  rw [← Finset.card_biUnion hdisj]
  have hsub : (childClusters σ.clusters A).biUnion (fun B => σ.clusters.filter (· ⊆ B)) ⊆
      (σ.clusters.filter (· ⊆ A)).erase A := by
    intro D hD
    obtain ⟨B, hB, hDB⟩ := mem_biUnion.1 hD
    have hBc := mem_childClusters.1 hB
    have hDA : D ⊂ A := lt_of_le_of_lt (mem_filter.1 hDB).2 hBc.2.1
    exact mem_erase.2 ⟨ne_of_lt hDA, mem_filter.2 ⟨(mem_filter.1 hDB).1, hDA.subset⟩⟩
  have hmem : A ∈ σ.clusters.filter (· ⊆ A) := mem_filter.2 ⟨hA, subset_rfl⟩
  have h := card_le_card hsub
  have hlt := card_erase_lt_of_mem hmem
  omega

/-- **The pair entering a population**: when the pairs of forests leaving the children of `A` are
within `ε B` of the products of their laws, the pair entering `A` is within `∑ ε B` of the product
of its laws. -/
theorem pair_entering_close (r : ℕ → ℝ) (i j : Fin k) {A : Finset X} (hA : A ∈ σ.clusters)
    (ε : Finset X → ℝ≥0∞)
    (hIH : ∀ B ∈ childClusters σ.clusters A,
      TVClose ((hudsonLaw X).map fun η => (leaveObs σ r i B η, leaveObs σ r j B η))
        (((hudsonLaw X).map (leaveObs σ r i B)).prod ((hudsonLaw X).map (leaveObs σ r j B)))
        (ε B)) :
    TVClose ((hudsonLaw X).map fun η => (enterObs σ r i A η, enterObs σ r j A η))
      (((hudsonLaw X).map (enterObs σ r i A)).prod ((hudsonLaw X).map (enterObs σ r j A)))
      ((childClusters σ.clusters A).toList.map ε).sum := by
  set o₀ := forestObs (if A.card = 1 then A.toList.map fun x => TimedTree.leaf x (speciesHeight σ A)
    else [])
  set l := (childClusters σ.clusters A).toList with hl
  have hcl : ∀ B ∈ l, B ∈ σ.clusters := fun B hB => (mem_childClusters.1 (Finset.mem_toList.1 hB)).1
  have hU : Measurable fun o : ForestObs X => o₀.union o :=
    hudson_measurable_union.comp (measurable_const.prodMk measurable_id)
  set u : ForestObs X × ForestObs X → ForestObs X × ForestObs X := fun p =>
    (o₀.union p.1, o₀.union p.2) with hu_def
  have hu : Measurable u := (hU.comp measurable_fst).prodMk (hU.comp measurable_snd)
  set e₀ : ForestObs X × ForestObs X := (((∅, ∅), 0), ((∅, ∅), 0))
  have hent : ∀ (i' : Fin k) η, enterObs σ r i' A η =
      o₀.union (l.foldr (fun B o => (leaveObs σ r i' B η).union o) ((∅, ∅), 0)) := by
    intro i' η
    rw [enterObs, forest_enteringState σ r η hA i', forestObs_append, hudson_forestObs_flatMap]
    rfl
  -- the two sources: one copy, and two independent copies
  set ν₂ : Finset X → Measure ((ℕ → ℝ × ℝ) × (ℕ → ℝ × ℝ)) := fun _ =>
    popSourceLaw.prod popSourceLaw
  have hmp := measurePreserving_arrowProdEquivProdArrow (ℕ → ℝ × ℝ) (ℕ → ℝ × ℝ) (Finset X)
    (fun _ => popSourceLaw) (fun _ => popSourceLaw)
  set ep := MeasurableEquiv.arrowProdEquivProdArrow (ℕ → ℝ × ℝ) (ℕ → ℝ × ℝ) (Finset X)
  have hep : Measurable ep := ep.measurable
  let P : Finset X → (Finset X → ℕ → ℝ × ℝ) → ForestObs X × ForestObs X := fun B η =>
    (leaveObs σ r i B η, leaveObs σ r j B η)
  let Q : Finset X → (Finset X → (ℕ → ℝ × ℝ) × (ℕ → ℝ × ℝ)) → ForestObs X × ForestObs X :=
    fun B ζ => Prod.map (leaveObs σ r i B) (leaveObs σ r j B) (ep ζ)
  have hP : ∀ B ∈ l, Measurable (P B) := fun B _ =>
    (measurable_leaveObs σ r i B).prodMk (measurable_leaveObs σ r j B)
  have hQ : ∀ B ∈ l, Measurable (Q B) := fun B _ =>
    ((measurable_leaveObs σ r i B).prodMap (measurable_leaveObs σ r j B)).comp hep
  have hPd : ∀ B ∈ l, ∀ η η', (∀ C ∈ σ.clusters, C ⊆ B → η C = η' C) → P B η = P B η' := by
    intro B hB η η' h
    simp only [P, leaveObs, (leavingState_congr σ r _ rfl (hcl B hB) h).2]
  have hQd : ∀ B ∈ l, ∀ ζ ζ', (∀ C ∈ σ.clusters, C ⊆ B → ζ C = ζ' C) → Q B ζ = Q B ζ' := by
    intro B hB ζ ζ' h
    have h1 := (leavingState_congr (k := k) σ r (η := (ep ζ).1) (η' := (ep ζ').1) _ rfl
      (hcl B hB) fun C hC hCB => by simp [ep, MeasurableEquiv.arrowProdEquivProdArrow,
        Equiv.arrowProdEquivProdArrow, h C hC hCB]).2
    have h2 := (leavingState_congr (k := k) σ r (η := (ep ζ).2) (η' := (ep ζ').2) _ rfl
      (hcl B hB) fun C hC hCB => by simp [ep, MeasurableEquiv.arrowProdEquivProdArrow,
        Equiv.arrowProdEquivProdArrow, h C hC hCB]).2
    simp only [Q, Prod.map, leaveObs, h1, h2]
  -- the pair entering `A`
  have eL : (fun η => (enterObs σ r i A η, enterObs σ r j A η)) =
      u ∘ fun η => l.foldr (fun B o => pairUnion (P B η) o) e₀ := by
    funext η
    simp only [Function.comp_apply, P, e₀, foldr_pairUnion, hent, u]
  have hL := pi_map_foldr (ν := fun _ : Finset X => popSourceLaw) σ measurable_pairUnion e₀ P l
    hcl (hudson_pairwise_children σ) hP hPd
  -- the product of the laws of the two forests entering `A`
  have eR : ((hudsonLaw X).map (enterObs σ r i A)).prod ((hudsonLaw X).map (enterObs σ r j A)) =
      ((Measure.pi ν₂).map fun ζ => l.foldr (fun B o => pairUnion (Q B ζ) o) e₀).map u := by
    rw [Measure.map_prod_map _ _ (measurable_enterObs σ r i A) (measurable_enterObs σ r j A),
      hudsonLaw, ← hmp.map_eq, Measure.map_map ((measurable_enterObs σ r i A).prodMap
        (measurable_enterObs σ r j A)) hep,
      Measure.map_map hu (hudson_measurable_foldr measurable_pairUnion e₀ Q l hQ)]
    congr 1
    funext ζ
    simp only [Function.comp_apply, Q, Prod.map, e₀, foldr_pairUnion, hent, u]
  have hR := pi_map_foldr (ν := ν₂) σ measurable_pairUnion e₀ Q l hcl
    (hudson_pairwise_children σ) hQ hQd
  have hQlaw : ∀ B, (Measure.pi ν₂).map (Q B) =
      ((hudsonLaw X).map (leaveObs σ r i B)).prod ((hudsonLaw X).map (leaveObs σ r j B)) := by
    intro B
    rw [Measure.map_prod_map _ _ (measurable_leaveObs σ r i B) (measurable_leaveObs σ r j B),
      hudsonLaw, ← hmp.map_eq, Measure.map_map ((measurable_leaveObs σ r i B).prodMap
        (measurable_leaveObs σ r j B)) hep]
    rfl
  rw [eL, ← Measure.map_map hu (hudson_measurable_foldr measurable_pairUnion e₀ P l hP), eR,
    hudsonLaw, hL, hR]
  refine TVClose.map ?_ hu
  have hprob : ∀ B, IsProbabilityMeasure ((hudsonLaw X).map (P B)) := fun B => inferInstance
  have hprob' : ∀ B, IsProbabilityMeasure ((Measure.pi ν₂).map (Q B)) := fun B => inferInstance
  refine TVClose.foldLaw measurable_pairUnion e₀ (fun B => (hudsonLaw X).map (P B))
    (fun B => (Measure.pi ν₂).map (Q B)) ε l (fun B _ => hprob B) (fun B _ => hprob' B)
    fun B hB => ?_
  rw [hQlaw B]
  exact hIH B (Finset.mem_toList.1 hB)

/-- **The pair leaving a population**: when the pair of forests entering the population of `A` is
within `ε` of the product of its laws, and, from every entering state, the pair `Φ` leaving it is
within `δ` of two independent Kingman coalescents on the two forests entering it, each of which has
the law of its component of `Φ`, then the pair leaving `A` is within `δ + ε` of the product of its
laws. -/
theorem pair_population (r : ℕ → ℝ) (A : Finset X) (i j : Fin k) (t : ℝ) (top : WithTop ℝ)
    (Φ : State X k × ℝ → (ℕ → ℝ × ℝ) → ForestObs X × ForestObs X)
    (hΦm : Measurable fun q : (ℕ → ℝ × ℝ) × (Finset X → ℕ → ℝ × ℝ) =>
      Φ (enteringState (k := k) σ r q.2 A, t) q.1)
    {δ ε : ℝ≥0∞}
    (hclose : ∀ η, TVClose (popSourceLaw.map (Φ (enteringState (k := k) σ r η A, t)))
      (kLawPair (Fintype.card X) t top (enterObs σ r i A η, enterObs σ r j A η)) δ)
    (hlaw₁ : ∀ η B, MeasurableSet B →
      popSourceLaw {ω | (Φ (enteringState (k := k) σ r η A, t) ω).1 ∈ B} =
        kLaw (Fintype.card X) t top (enterObs σ r i A η) B)
    (hlaw₂ : ∀ η B, MeasurableSet B →
      popSourceLaw {ω | (Φ (enteringState (k := k) σ r η A, t) ω).2 ∈ B} =
        kLaw (Fintype.card X) t top (enterObs σ r j A η) B)
    (hE : TVClose ((hudsonLaw X).map fun η => (enterObs σ r i A η, enterObs σ r j A η))
      (((hudsonLaw X).map (enterObs σ r i A)).prod ((hudsonLaw X).map (enterObs σ r j A))) ε) :
    TVClose ((hudsonLaw X).map fun η => Φ (enteringState (k := k) σ r η A, t) (η A))
      (((hudsonLaw X).map fun η => (Φ (enteringState (k := k) σ r η A, t) (η A)).1).prod
        ((hudsonLaw X).map fun η => (Φ (enteringState (k := k) σ r η A, t) (η A)).2))
      (δ + ε) := by
  set N := Fintype.card X
  have hEi := measurable_enterObs σ r i A
  have hEj := measurable_enterObs σ r j A
  have hEp : Measurable fun η => (enterObs σ r i A η, enterObs σ r j A η) := hEi.prodMk hEj
  have hKm := measurable_kLawPair (X := X) N t top
  have hm : ∀ η, Measurable (Φ (enteringState (k := k) σ r η A, t)) := fun η =>
    hΦm.comp (measurable_id.prodMk measurable_const)
  -- the pair leaving `A` is within `δ` of the mixture of two independent coalescents
  have h1 : TVClose ((hudsonLaw X).map fun η => Φ (enteringState (k := k) σ r η A, t) (η A))
      (((hudsonLaw X).map fun η => (enterObs σ r i A η, enterObs σ r j A η)).bind
        (kLawPair N t top)) δ := by
    intro S hS
    have hK : Measurable fun o => kLawPair N t top o S := (Measure.measurable_coe hS).comp hKm
    rw [hudson_map_population_apply σ r A t Φ hΦm hS, Measure.bind_apply hS hKm.aemeasurable,
      lintegral_map hK hEp]
    have hc : ∀ η, popSourceLaw {ω | Φ (enteringState (k := k) σ r η A, t) ω ∈ S} ≤
          kLawPair N t top (enterObs σ r i A η, enterObs σ r j A η) S + δ ∧
        kLawPair N t top (enterObs σ r i A η, enterObs σ r j A η) S ≤
          popSourceLaw {ω | Φ (enteringState (k := k) σ r η A, t) ω ∈ S} + δ := by
      intro η
      have := hclose η S hS
      rwa [Measure.map_apply (hm η) hS] at this
    constructor
    · calc _ ≤ ∫⁻ η, (kLawPair N t top (enterObs σ r i A η, enterObs σ r j A η) S + δ)
            ∂hudsonLaw X := lintegral_mono fun η => (hc η).1
        _ = _ := by
          rw [lintegral_add_right' _ aemeasurable_const, lintegral_const, measure_univ, mul_one]
    · calc _ ≤ ∫⁻ η, (popSourceLaw {ω | Φ (enteringState (k := k) σ r η A, t) ω ∈ S} + δ)
            ∂hudsonLaw X := lintegral_mono fun η => (hc η).2
        _ = _ := by
          rw [lintegral_add_right' _ aemeasurable_const, lintegral_const, measure_univ, mul_one]
  -- the mixtures are within `ε`
  have h2 := hE.bind hKm fun _ => inferInstance
  -- the mixture by the product law is the product of the laws leaving `A`
  have h3 : (((hudsonLaw X).map (enterObs σ r i A)).prod
      ((hudsonLaw X).map (enterObs σ r j A))).bind (kLawPair N t top) =
      ((hudsonLaw X).map fun η => (Φ (enteringState (k := k) σ r η A, t) (η A)).1).prod
        ((hudsonLaw X).map fun η => (Φ (enteringState (k := k) σ r η A, t) (η A)).2) := by
    rw [bind_kLawPair]
    congr 1
    · exact (hudson_map_population σ r i t top (fun st ω => (Φ st ω).1)
        (measurable_fst.comp hΦm) hlaw₁).symm
    · exact (hudson_map_population σ r j t top (fun st ω => (Φ st ω).2)
        (measurable_snd.comp hΦm) hlaw₂).symm
  have h := h1.trans h2
  rwa [h3] at h

/-- **The forests of two sites leaving each population other than the root**: when `R ≥ |X|`,
their joint law is within `δ n_A` of the product of their laws, where `n_A` is the number of
clusters of `σ` contained in `A`. -/
theorem pair_leaving_close (hr : ∀ b, 0 ≤ r b) {i j : Fin k} (hij : i < j)
    (hR : (Fintype.card X : ℝ) ≤ pairRate r i j) :
    ∀ (n : ℕ) {A : Finset X}, A.card = n → A ∈ σ.clusters → A ≠ univ →
      TVClose ((hudsonLaw X).map fun η => (leaveObs σ r i A η, leaveObs σ r j A η))
        (((hudsonLaw X).map (leaveObs σ r i A)).prod ((hudsonLaw X).map (leaveObs σ r j A)))
        (pairDelta X r i j * (σ.clusters.filter (· ⊆ A)).card) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A hn hA hAu
  set ε : Finset X → ℝ≥0∞ := fun B => pairDelta X r i j * (σ.clusters.filter (· ⊆ B)).card
  have hIH : ∀ B ∈ childClusters σ.clusters A,
      TVClose ((hudsonLaw X).map fun η => (leaveObs σ r i B η, leaveObs σ r j B η))
        (((hudsonLaw X).map (leaveObs σ r i B)).prod ((hudsonLaw X).map (leaveObs σ r j B)))
        (ε B) := by
    intro B hB
    have hBc := mem_childClusters.1 hB
    refine ih B.card (by rw [← hn]; exact Finset.card_lt_card hBc.2.1) rfl hBc.1 ?_
    rintro rfl
    exact absurd hBc.2.1 (not_ssubset_of_subset (subset_univ A))
  have hE := pair_entering_close σ r i j hA ε hIH
  set T := speciesHeight σ A + σ.length A
  have htop : populationTop σ A = (T : WithTop ℝ) := by rw [populationTop, ite_eq_right hAu]
  have hG : GoodState fun q : (ℕ → ℝ × ℝ) × (Finset X → ℕ → ℝ × ℝ) =>
      (enteringState (k := k) σ r q.2 A, speciesHeight σ A) :=
    ((goodState_enteringState_leavingState σ r x _ rfl).1.comp measurable_snd).withTime
      measurable_const
  have hP := pair_population σ r A i j (speciesHeight σ A) T (outPair r T i j)
    (hG.measurable_outPair r T i j measurable_fst)
    (fun η => tvClose_outPair hr T hij hR (valid_covers (k := k) σ r η _ rfl hA).1.1)
    (fun η B hB => law_outPop hr T i hB (valid_covers (k := k) σ r η _ rfl hA).1.1)
    (fun η B hB => law_outPop hr T j hB (valid_covers (k := k) σ r η _ rfl hA).1.1) hE
  have e : ∀ i' η, leaveObs σ r i' A η =
      forestObs ((outPop r T (enteringState (k := k) σ r η A, speciesHeight σ A) (η A)).forest
        i') := by
    intro i' η
    rw [leaveObs, leavingState_eq, htop]
  have e₁ : (fun η => (leaveObs σ r i A η, leaveObs σ r j A η)) =
      fun η => outPair r T i j (enteringState (k := k) σ r η A, speciesHeight σ A) (η A) := by
    funext η
    rw [e, e]
    rfl
  have e₂ : ∀ i', leaveObs σ r i' A = fun η =>
      forestObs ((outPop r T (enteringState (k := k) σ r η A, speciesHeight σ A) (η A)).forest
        i') := fun i' => funext (e i')
  rw [e₁, e₂ i, e₂ j]
  refine hP.mono ?_
  have hc := hudson_sum_card_children_le σ hA
  calc pairDelta X r i j + ((childClusters σ.clusters A).toList.map ε).sum
      = pairDelta X r i j * ((((childClusters σ.clusters A).toList.map fun B =>
          (σ.clusters.filter (· ⊆ B)).card).sum + 1 : ℕ) : ℝ≥0∞) := by
        simp only [ε, List.sum_map_mul_left, Nat.cast_add, Nat.cast_one, Nat.cast_list_sum,
          List.map_map, Function.comp_def]
        ring
    _ ≤ _ := mul_le_mul' le_rfl (by exact_mod_cast hc)

/-- **The eventual forests of two sites in the root population**: when `R ≥ |X|`, their joint
law is within `δ n` of the product of their laws, where `n` is the number of clusters of `σ`. -/
theorem pair_root_close (hr : ∀ b, 0 ≤ r b) {i j : Fin k} (hij : i < j)
    (hR : (Fintype.card X : ℝ) ≤ pairRate r i j) :
    TVClose ((hudsonLaw X).map fun η => (rootObs σ r i η, rootObs σ r j η))
      (((hudsonLaw X).map (rootObs σ r i)).prod ((hudsonLaw X).map (rootObs σ r j)))
      (pairDelta X r i j * σ.clusters.card) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  set ε : Finset X → ℝ≥0∞ := fun B => pairDelta X r i j * (σ.clusters.filter (· ⊆ B)).card
  have hIH : ∀ B ∈ childClusters σ.clusters univ,
      TVClose ((hudsonLaw X).map fun η => (leaveObs σ r i B η, leaveObs σ r j B η))
        (((hudsonLaw X).map (leaveObs σ r i B)).prod ((hudsonLaw X).map (leaveObs σ r j B)))
        (ε B) := by
    intro B hB
    have hBc := mem_childClusters.1 hB
    refine pair_leaving_close σ hr hij hR _ rfl hBc.1 ?_
    rintro rfl
    exact absurd hBc.2.1 (lt_irrefl _)
  have hE := pair_entering_close σ r i j σ.univ_mem ε hIH
  have hG : GoodState fun q : (ℕ → ℝ × ℝ) × (Finset X → ℕ → ℝ × ℝ) =>
      (enteringState (k := k) σ r q.2 univ, speciesHeight σ univ) :=
    ((goodState_enteringState_leavingState σ r x _ rfl).1.comp measurable_snd).withTime
      measurable_const
  have hP := pair_population σ r univ i j (speciesHeight σ univ) (populationTop σ univ)
    (evPair r (populationTop σ univ) i j) (hG.measurable_evPair r _ i j measurable_fst)
    (fun η => tvClose_evPair hr _ hij hR (valid_covers (k := k) σ r η _ rfl σ.univ_mem).1.1)
    (fun η B hB => law_evObs hr _ i hB _ _
      (valid_covers (k := k) σ r η _ rfl σ.univ_mem).1.1 rfl)
    (fun η B hB => law_evObs hr _ j hB _ _
      (valid_covers (k := k) σ r η _ rfl σ.univ_mem).1.1 rfl) hE
  refine hP.mono ?_
  have hc := hudson_sum_card_children_le σ σ.univ_mem
  rw [Finset.filter_true_of_mem fun B _ => subset_univ B] at hc
  calc pairDelta X r i j + ((childClusters σ.clusters univ).toList.map ε).sum
      = pairDelta X r i j * ((((childClusters σ.clusters univ).toList.map fun B =>
          (σ.clusters.filter (· ⊆ B)).card).sum + 1 : ℕ) : ℝ≥0∞) := by
        simp only [ε, List.sum_map_mul_left, Nat.cast_add, Nat.cast_one, Nat.cast_list_sum,
          List.map_map, Function.comp_def]
        ring
    _ ≤ _ := mul_le_mul' le_rfl (by exact_mod_cast hc)

end Tree

end Caster.Hudson
