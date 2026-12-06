module

public import Caster.Hudson.Population
public import Wastral.Basic.Probability.IndepSplit

/-!
# The forest of one site leaving each population of the species tree

Under the multispecies coalescent with recombination, the forest of the site `j` leaving the
population of each cluster `A` other than the root has the law of the forest of lineages leaving
that population under the multispecies coalescent (`map_leaving_eq`); in the root population, the
eventual forest of `j` has the law of the lineages leaving the root population (`map_root_eq`).

## Proof

By induction on the clusters, as `Wastral.quartetForestLaw_eq`. The sources of distinct
populations are independent, so the forest entering the population of `A` is the union of
independent forests, one for each child (`pi_map_foldr_union`), whose laws agree by induction. In
the population of `A`, the forest of `j` then evolves as Kingman's coalescent on its trees
(`law_outPop`, `law_evObs`), as the forest of lineages does under the multispecies coalescent
(`kLaw_forestObs`).

The dependence on the sources (`leavingState_congr`), the independence of the children
(`pi_map_foldr_union`) and the populations fed by independent populations
(`hudson_map_population`, `msc_map_population`) are adapted from
`Wastral/Length/MSCTimes/Lineages.lean`, `Wastral/Length/MSCTimes/QuartetForests.lean` and
`Wastral/Length/MSCTimes/Kingman.lean` of lean4-wastral (commit f3f51d3, Apache-2.0).
-/

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

open Finset MeasureTheory ProbabilityTheory Phylogenetics Wastral
open scoped ENNReal

namespace Caster.Hudson

variable {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}

/-! ### Dependence on the sources -/

/-- A good state composed with a measurable map is good. -/
theorem GoodState.comp {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {S : Ω → State X k × ℝ} (hS : GoodState S) {f : Ω' → Ω} (hf : Measurable f) :
    GoodState (S ∘ f) :=
  ⟨fun ms => hf (hS.sites ms),
    fun i => ⟨fun ts => hf ((hS.trees i).tree ts), fun a C => ((hS.trees i).height a C).comp hf⟩,
    fun i => ⟨fun ts => hf ((hS.found i).tree ts), fun a C => ((hS.found i).height a C).comp hf⟩,
    hS.time.comp hf⟩

/-- **The state leaving the population of `A` depends only on the sources of the populations of
the clusters contained in `A`.** -/
theorem leavingState_congr (σ : SpeciesTree X) (r : ℕ → ℝ) {η η' : Finset X → ℕ → ℝ × ℝ} :
    ∀ (n : ℕ) {A : Finset X}, A.card = n → A ∈ σ.clusters →
      (∀ C ∈ σ.clusters, C ⊆ A → η C = η' C) →
      enteringState (k := k) σ r η A = enteringState σ r η' A ∧
        leavingState (k := k) σ r η A = leavingState σ r η' A := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A hn hA h
  have hent : enteringState (k := k) σ r η A = enteringState σ r η' A := by
    unfold enteringState
    congr 3
    refine List.map_congr_left fun B hB => ?_
    have hBc := mem_childClusters.1 (Finset.mem_toList.1 hB)
    exact (ih B.card (by rw [← hn]; exact Finset.card_lt_card hBc.2.1) rfl hBc.1
      fun C hC hCB => h C hC (hCB.trans hBc.2.1.subset)).2
  refine ⟨hent, ?_⟩
  rw [leavingState_eq, leavingState_eq, hent, h A hA subset_rfl]

/-- The state entering the population of `A` does not depend on its sources. -/
theorem enteringState_congr (σ : SpeciesTree X) (r : ℕ → ℝ) {η η' : Finset X → ℕ → ℝ × ℝ}
    {A : Finset X} (h : ∀ C ∈ σ.clusters, C ⊂ A → η C = η' C) :
    enteringState (k := k) σ r η A = enteringState σ r η' A := by
  unfold enteringState
  congr 3
  refine List.map_congr_left fun B hB => ?_
  have hBc := mem_childClusters.1 (Finset.mem_toList.1 hB)
  exact (leavingState_congr σ r _ rfl hBc.1 fun C hC hCB => h C hC
    (lt_of_le_of_lt hCB hBc.2.1)).2

/-! ### Unions of independent forests -/

/-- The union of two forests is measurable. -/
theorem hudson_measurable_union :
    Measurable fun p : ForestObs X × ForestObs X => p.1.union p.2 := by
  refine Measurable.prodMk ?_ ?_
  · exact (measurable_of_countable fun q : (Finset (Finset X) × Finset (Finset X)) ×
      (Finset (Finset X) × Finset (Finset X)) => (q.1.1 ∪ q.2.1, q.1.2 ∪ q.2.2)).comp
      ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
  · exact (measurable_snd.comp measurable_fst).add (measurable_snd.comp measurable_snd)

/-- The law of the union of independent forests with the laws `μs`. -/
def unionLaw : List (Measure (ForestObs X)) → Measure (ForestObs X)
  | [] => Measure.dirac ((∅, ∅), 0)
  | μ :: μs => (μ.prod (unionLaw μs)).map fun p => p.1.union p.2

/-- A union of forests over a list of clusters depends only on the coordinates of the clusters
contained in those of the list. -/
theorem hudson_foldr_congr {α : Finset X → Type*} (σ : SpeciesTree X)
    (F : Finset X → (∀ i, α i) → ForestObs X) :
    ∀ l : List (Finset X),
      (∀ B ∈ l, ∀ x y, (∀ C ∈ σ.clusters, C ⊆ B → x C = y C) → F B x = F B y) →
      ∀ x y, (∀ C ∈ l.toFinset.biUnion fun B => σ.clusters.filter (· ⊆ B), x C = y C) →
        l.foldr (fun B o => (F B x).union o) ((∅, ∅), 0) =
          l.foldr (fun B o => (F B y).union o) ((∅, ∅), 0)
  | [], _, _, _, _ => rfl
  | B :: l, hdep, x, y, h => by
    simp only [List.foldr_cons]
    congr 1
    · exact hdep B List.mem_cons_self x y fun C hC hCB =>
        h C (Finset.mem_biUnion.2 ⟨B, by simp, Finset.mem_filter.2 ⟨hC, hCB⟩⟩)
    · refine hudson_foldr_congr σ F l (fun B' hB' => hdep B' (List.mem_cons_of_mem _ hB')) x y
        fun C hC => h C ?_
      obtain ⟨B', hB', hC'⟩ := Finset.mem_biUnion.1 hC
      exact Finset.mem_biUnion.2 ⟨B', by simp [List.mem_toFinset.1 hB'], hC'⟩

/-- A union of measurable forests over a list is measurable. -/
theorem hudson_measurable_foldr {Ω : Type*} [MeasurableSpace Ω] (F : Finset X → Ω → ForestObs X) :
    ∀ l : List (Finset X), (∀ B ∈ l, Measurable (F B)) →
      Measurable fun x => l.foldr (fun B o => (F B x).union o) ((∅, ∅), 0)
  | [], _ => measurable_const
  | B :: l, hm => by
    simp only [List.foldr_cons]
    exact hudson_measurable_union.comp ((hm B List.mem_cons_self).prodMk
      (hudson_measurable_foldr F l fun B' h => hm B' (List.mem_cons_of_mem _ h)))

/-- **Independent forests**: under a product measure, the union of forests that depend on
disjoint sets of coordinates, one for each cluster of a list of disjoint clusters, has the law of
the union of independent forests. -/
theorem pi_map_foldr_union {α : Finset X → Type*} [∀ i, MeasurableSpace (α i)]
    {ν : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (ν i)] (σ : SpeciesTree X)
    (F : Finset X → (∀ i, α i) → ForestObs X) :
    ∀ l : List (Finset X), (∀ B ∈ l, B ∈ σ.clusters) → l.Pairwise (fun B C => Disjoint B C) →
      (∀ B ∈ l, Measurable (F B)) →
      (∀ B ∈ l, ∀ x y, (∀ C ∈ σ.clusters, C ⊆ B → x C = y C) → F B x = F B y) →
      (Measure.pi ν).map (fun x => l.foldr (fun B o => (F B x).union o) ((∅, ∅), 0)) =
        unionLaw (l.map fun B => (Measure.pi ν).map (F B))
  | [], _, _, _, _ => by
    simp only [List.foldr_nil, List.map_nil, unionLaw]
    rw [Measure.map_const, measure_univ, one_smul]
  | B :: l, hcl, hdisj, hm, hdep => by
    have hm' : ∀ B' ∈ l, Measurable (F B') := fun B' h => hm B' (List.mem_cons_of_mem _ h)
    have hdep' := fun B' h => hdep B' (List.mem_cons_of_mem _ h)
    have ih := pi_map_foldr_union (ν := ν) σ F l (fun B' h => hcl B' (List.mem_cons_of_mem _ h))
      (List.pairwise_cons.1 hdisj).2 hm' hdep'
    have hG := hudson_measurable_foldr F l hm'
    have hFB := hm B List.mem_cons_self
    have hST : Disjoint (σ.clusters.filter (· ⊆ B))
        (l.toFinset.biUnion fun B' => σ.clusters.filter (· ⊆ B')) := by
      rw [Finset.disjoint_left]
      intro C hCS hCT
      obtain ⟨B', hB', hCB'⟩ := Finset.mem_biUnion.1 hCT
      have hd := (List.pairwise_cons.1 hdisj).1 B' (List.mem_toFinset.1 hB')
      obtain ⟨y, hy⟩ := σ.nonempty_of_mem C (Finset.mem_filter.1 hCS).1
      exact Finset.disjoint_left.1 hd ((Finset.mem_filter.1 hCS).2 hy)
        ((Finset.mem_filter.1 hCB').2 hy)
    have hind := indepFun_of_dependsOn (ν := ν) hFB hG hST
      (fun x y h => hdep B List.mem_cons_self x y fun C hC hCB =>
        h C (Finset.mem_filter.2 ⟨hC, hCB⟩))
      (hudson_foldr_congr σ F l hdep')
    simp only [List.foldr_cons, List.map_cons, unionLaw]
    rw [← ih, ← (indepFun_iff_map_prod_eq_prod_map_map hFB.aemeasurable hG.aemeasurable).1 hind,
      Measure.map_map hudson_measurable_union (hFB.prodMk hG)]
    rfl

/-! ### One population -/

/-- The forest of a concatenation of forests. -/
theorem hudson_forestObs_flatMap {α : Type*} (l : List α) (f : α → List (TimedTree X)) :
    forestObs (l.flatMap f) = l.foldr (fun a o => (forestObs (f a)).union o) ((∅, ∅), 0) := by
  induction l with
  | nil => exact forestObs_nil
  | cons a l ih => rw [List.flatMap_cons, forestObs_append, ih, List.foldr_cons]

/-- **A population of the coalescent with recombination, fed by independent populations**: when
the forest `Φ` of the site `j` leaving the population of `A`, from a state entering it, has the law
`kLaw` of the forest of `j` entering it, the forest leaving it is the forest entering it followed by
`kLaw`. -/
theorem hudson_map_population [Nonempty X] (σ : SpeciesTree X) (r : ℕ → ℝ) {A : Finset X}
    (j : Fin k) (t : ℝ) (top : WithTop ℝ) (Φ : State X k × ℝ → (ℕ → ℝ × ℝ) → ForestObs X)
    (hΦm : Measurable fun q : (ℕ → ℝ × ℝ) × (Finset X → ℕ → ℝ × ℝ) =>
      Φ (enteringState (k := k) σ r q.2 A, t) q.1)
    (hlaw : ∀ η, ∀ B, MeasurableSet B →
      popSourceLaw {ω | Φ (enteringState (k := k) σ r η A, t) ω ∈ B} =
        kLaw (Fintype.card X) t top (forestObs ((enteringState (k := k) σ r η A).forest j)) B) :
    (hudsonLaw X).map (fun η => Φ (enteringState (k := k) σ r η A, t) (η A)) =
      ((hudsonLaw X).map fun η => forestObs ((enteringState (k := k) σ r η A).forest j)).bind
        (kLaw (Fintype.card X) t top) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have hEm : Measurable fun η : Finset X → ℕ → ℝ × ℝ =>
      forestObs ((enteringState (k := k) σ r η A).forest j) :=
    GoodForest.measurable_forestObs
      ((goodState_enteringState_leavingState σ r x _ rfl).1.forest x j)
  have hLm : Measurable fun η : Finset X → ℕ → ℝ × ℝ =>
      Φ (enteringState (k := k) σ r η A, t) (η A) :=
    have hf : Measurable fun η : Finset X → ℕ → ℝ × ℝ => (η A, η) :=
      (measurable_pi_apply A).prodMk measurable_id
    hΦm.comp hf
  ext B hB
  have hk : Measurable fun o : ForestObs X => kLaw (Fintype.card X) t top o B :=
    (Measure.measurable_coe hB).comp (measurable_kLaw _ _ _)
  rw [Measure.map_apply hLm hB, Measure.bind_apply hB (measurable_kLaw _ _ _).aemeasurable,
    lintegral_map hk hEm]
  have key := measure_setOf_eq_lintegral_of_indepFun' (μ := hudsonLaw X)
    (Z := fun η => η A) (W := fun η => Function.update η A (fun _ => (0, 0)))
    (measurable_pi_apply A) measurable_update_left
    (by unfold hudsonLaw; exact indepFun_eval_update A _)
    (Ψ := fun q => Φ (enteringState (k := k) σ r q.2 A, t) q.1) hΦm
    (fun z η => by
      simp only
      rw [enteringState_congr σ r fun C _ hCA =>
        Function.update_of_ne (ne_of_lt hCA) _ _]) hB
  simp only at key
  rw [show (fun η : Finset X → ℕ → ℝ × ℝ => Φ (enteringState (k := k) σ r η A, t) (η A)) ⁻¹' B =
    {η | Φ (enteringState (k := k) σ r η A, t) (η A) ∈ B} from rfl, key]
  have hmap : (hudsonLaw X).map (fun η => η A) = popSourceLaw := by
    unfold hudsonLaw
    exact (measurePreserving_eval (fun _ : Finset X => popSourceLaw) A).map_eq
  rw [hmap]
  exact lintegral_congr fun η => hlaw η B hB

/-- **A population of the multispecies coalescent, fed by independent populations**: the forest
leaving the population of `A` is the forest entering it followed by `kLaw`. -/
theorem msc_map_population [Nonempty X] (σ : SpeciesTree X) {A : Finset X}
    (hA : A ∈ σ.clusters) :
    (Measure.pi fun _ : Finset X => popLaw (Fintype.card X)).map
        (fun η => forestObs (mscLineages σ (ofPopSources η) A)) =
      ((Measure.pi fun _ : Finset X => popLaw (Fintype.card X)).map
          fun η => forestObs (enteringLineages σ (ofPopSources η) A)).bind
        (kLaw (Fintype.card X) (speciesHeight σ A) (populationTop σ A)) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  set N := Fintype.card X
  have hL := (goodForest_mscLineages σ _ rfl hA).1
  have hEm : Measurable fun η : Finset X → PopSources N =>
      forestObs (enteringLineages σ (ofPopSources η) A) := GoodForest.measurable_forestObs hL
  have hΨ0 := hudson_measurable_forestObs_popRun (Ω := Finset X → PopSources N) (N := N) hL
    (t := fun _ => speciesHeight σ A) measurable_const (populationTop σ A) x
  have hΨm : Measurable fun q : PopSources N × (Finset X → PopSources N) =>
      forestObs (popRun (populationTop σ A) (speciesHeight σ A)
        (enteringLineages σ (ofPopSources q.2) A) q.1) :=
    hΨ0.comp measurable_swap
  have e : ∀ η : Finset X → PopSources N, mscLineages σ (ofPopSources η) A =
      popRun (populationTop σ A) (speciesHeight σ A) (enteringLineages σ (ofPopSources η) A)
        (η A) := by
    intro η
    rw [mscLineages_eq_popRun, popSources_ofPopSources]
  have e' : (fun η : Finset X → PopSources N => forestObs (mscLineages σ (ofPopSources η) A)) =
      fun η => forestObs (popRun (populationTop σ A) (speciesHeight σ A)
        (enteringLineages σ (ofPopSources η) A) (η A)) := funext fun η => by rw [e]
  rw [e']
  have hLm : Measurable fun η : Finset X → PopSources N =>
      forestObs (popRun (populationTop σ A) (speciesHeight σ A)
        (enteringLineages σ (ofPopSources η) A) (η A)) :=
    have hf : Measurable fun η : Finset X → PopSources N => (η A, η) :=
      (measurable_pi_apply A).prodMk measurable_id
    hΨm.comp hf
  ext B hB
  have hk : Measurable fun o : ForestObs X =>
      kLaw N (speciesHeight σ A) (populationTop σ A) o B :=
    (Measure.measurable_coe hB).comp (measurable_kLaw _ _ _)
  rw [Measure.map_apply hLm hB, Measure.bind_apply hB (measurable_kLaw _ _ _).aemeasurable,
    lintegral_map hk hEm]
  have key := measure_setOf_eq_lintegral_of_indepFun'
    (μ := Measure.pi fun _ : Finset X => popLaw N)
    (Z := fun η => η A) (W := fun η => Function.update η A (fun _ => (0, 0)))
    (measurable_pi_apply A) measurable_update_left (indepFun_eval_update A _)
    (Ψ := fun q => forestObs (popRun (populationTop σ A) (speciesHeight σ A)
      (enteringLineages σ (ofPopSources q.2) A) q.1)) hΨm
    (fun z η => by
      simp only
      rw [enteringLineages_congr σ (ω := ofPopSources (Function.update η A fun _ => (0, 0)))
        (ω' := ofPopSources η) fun C _ hCA => by
          simp only [popSources_ofPopSources]
          exact Function.update_of_ne (ne_of_lt hCA) _ _]) hB
  simp only at key
  rw [show (fun η : Finset X → PopSources N => forestObs (popRun (populationTop σ A)
    (speciesHeight σ A) (enteringLineages σ (ofPopSources η) A) (η A))) ⁻¹' B =
    {η | forestObs (popRun (populationTop σ A) (speciesHeight σ A)
      (enteringLineages σ (ofPopSources η) A) (η A)) ∈ B} from rfl, key,
    (measurePreserving_eval (fun _ : Finset X => popLaw N) A).map_eq]
  refine lintegral_congr fun η => ?_
  have hv := validForest_enteringLineages σ (ofPopSources η) hA
  have hmη : Measurable fun z : PopSources N => forestObs (popRun (populationTop σ A)
      (speciesHeight σ A) (enteringLineages σ (ofPopSources η) A) z) :=
    have hf : Measurable fun z : PopSources N => (z, η) := measurable_id.prodMk measurable_const
    hΨm.comp hf
  rw [kLaw_forestObs hv (hv.length_le.trans (Nat.le_succ _)), Measure.map_apply hmη hB]
  rfl

/-! ### The species tree -/

section Tree

variable [Nonempty X] (σ : SpeciesTree X) {r : ℕ → ℝ}

/-- The children of a cluster, listed, are disjoint. -/
theorem hudson_pairwise_children {A : Finset X} :
    (childClusters σ.clusters A).toList.Pairwise fun B C => Disjoint B C :=
  (Finset.nodup_toList _).pairwise_of_forall_ne fun _ hB _ hC hBC =>
    σ.isHierarchy.disjoint_of_mem_childClusters (Finset.mem_toList.1 hB)
      (Finset.mem_toList.1 hC) hBC

/-- **The forests entering a population agree in law** when the forests leaving its children
do. -/
theorem map_entering_eq (r : ℕ → ℝ) (j : Fin k) {A : Finset X} (hA : A ∈ σ.clusters)
    (hIH : ∀ B ∈ childClusters σ.clusters A,
      (hudsonLaw X).map (fun η => forestObs ((leavingState (k := k) σ r η B).forest j)) =
        (Measure.pi fun _ : Finset X => popLaw (Fintype.card X)).map
          (fun η => forestObs (mscLineages σ (ofPopSources η) B))) :
    (hudsonLaw X).map (fun η => forestObs ((enteringState (k := k) σ r η A).forest j)) =
      (Measure.pi fun _ : Finset X => popLaw (Fintype.card X)).map
        (fun η => forestObs (enteringLineages σ (ofPopSources η) A)) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  set N := Fintype.card X
  set o₀ := forestObs (if A.card = 1 then A.toList.map fun x => TimedTree.leaf x (speciesHeight σ A)
    else [])
  set l := (childClusters σ.clusters A).toList with hl
  have hcl : ∀ B ∈ l, B ∈ σ.clusters := fun B hB => (mem_childClusters.1 (Finset.mem_toList.1 hB)).1
  have hU : Measurable fun o : ForestObs X => o₀.union o :=
    hudson_measurable_union.comp (measurable_const.prodMk measurable_id)
  let FH : Finset X → (Finset X → ℕ → ℝ × ℝ) → ForestObs X := fun B η =>
    forestObs ((leavingState (k := k) σ r η B).forest j)
  let FM : Finset X → (Finset X → PopSources N) → ForestObs X := fun B η =>
    forestObs (mscLineages σ (ofPopSources η) B)
  have hFH : ∀ B ∈ l, Measurable (FH B) := fun B hB =>
    GoodForest.measurable_forestObs ((goodState_enteringState_leavingState σ r x _ rfl).2.forest
      x j)
  have hFM : ∀ B ∈ l, Measurable (FM B) := fun B hB =>
    GoodForest.measurable_forestObs (goodForest_mscLineages σ _ rfl (hcl B hB)).2
  have eH : (fun η => forestObs ((enteringState (k := k) σ r η A).forest j)) =
      (fun o => o₀.union o) ∘ fun η => l.foldr (fun B o => (FH B η).union o) ((∅, ∅), 0) := by
    funext η
    rw [forest_enteringState σ r η hA j, forestObs_append, hudson_forestObs_flatMap]
    rfl
  have eM : (fun η : Finset X → PopSources N => forestObs (enteringLineages σ (ofPopSources η) A)) =
      (fun o => o₀.union o) ∘ fun η => l.foldr (fun B o => (FM B η).union o) ((∅, ∅), 0) := by
    funext η
    rw [enteringLineages, forestObs_append, hudson_forestObs_flatMap]
    rfl
  rw [eH, eM, ← Measure.map_map hU (hudson_measurable_foldr FH l hFH),
    ← Measure.map_map hU (hudson_measurable_foldr FM l hFM)]
  congr 1
  have h1 := pi_map_foldr_union (ν := fun _ : Finset X => popSourceLaw) σ FH l hcl
    (hudson_pairwise_children σ) hFH fun B hB η η' h => by
      simp only [FH]
      rw [(leavingState_congr σ r _ rfl (hcl B hB) h).2]
  have h2 := pi_map_foldr_union (ν := fun _ : Finset X => popLaw N) σ FM l hcl
    (hudson_pairwise_children σ) hFM fun B hB η η' h => by
      simp only [FM]
      rw [(mscLineages_congr σ (ω := ofPopSources η) (ω' := ofPopSources η') _ rfl (hcl B hB)
        fun C hC hCB => by simp only [popSources_ofPopSources]; exact h C hC hCB).2]
  rw [hudsonLaw, h1, h2]
  congr 1
  refine List.map_congr_left fun B hB => ?_
  exact hIH B (Finset.mem_toList.1 hB)

/-- **The forest of one site leaving each population other than the root** has, under the
multispecies coalescent with recombination, the law of the forest of lineages leaving that
population under the multispecies coalescent. -/
theorem map_leaving_eq (hr : ∀ b, 0 ≤ r b) (j : Fin k) :
    ∀ (n : ℕ) {A : Finset X}, A.card = n → A ∈ σ.clusters → A ≠ univ →
      (hudsonLaw X).map (fun η => forestObs ((leavingState (k := k) σ r η A).forest j)) =
        (Measure.pi fun _ : Finset X => popLaw (Fintype.card X)).map
          (fun η => forestObs (mscLineages σ (ofPopSources η) A)) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A hn hA hAu
  have hIH : ∀ B ∈ childClusters σ.clusters A,
      (hudsonLaw X).map (fun η => forestObs ((leavingState (k := k) σ r η B).forest j)) =
        (Measure.pi fun _ : Finset X => popLaw (Fintype.card X)).map
          (fun η => forestObs (mscLineages σ (ofPopSources η) B)) := by
    intro B hB
    have hBc := mem_childClusters.1 hB
    refine ih B.card (by rw [← hn]; exact Finset.card_lt_card hBc.2.1) rfl hBc.1 ?_
    rintro rfl
    exact absurd hBc.2.1 (not_ssubset_of_subset (subset_univ A))
  set T := speciesHeight σ A + σ.length A
  have htop : populationTop σ A = (T : WithTop ℝ) := by rw [populationTop, ite_eq_right hAu]
  have e : (fun η => forestObs ((leavingState (k := k) σ r η A).forest j)) =
      fun η => forestObs ((outPop r T (enteringState (k := k) σ r η A, speciesHeight σ A)
        (η A)).forest j) := by
    funext η
    rw [leavingState_eq, htop]
  have hG : GoodState fun q : (ℕ → ℝ × ℝ) × (Finset X → ℕ → ℝ × ℝ) =>
      (enteringState (k := k) σ r q.2 A, speciesHeight σ A) :=
    ((goodState_enteringState_leavingState σ r x _ rfl).1.comp measurable_snd).withTime
      measurable_const
  have hm : Measurable fun q : (ℕ → ℝ × ℝ) × (Finset X → ℕ → ℝ × ℝ) =>
      forestObs ((outPop r T (enteringState (k := k) σ r q.2 A, speciesHeight σ A) q.1).forest
        j) :=
    GoodForest.measurable_forestObs ((hG.outPop x r T measurable_fst
      (measurable_const (a := (0 : ℝ)))).forest x j)
  have hlaw : ∀ η B, MeasurableSet B →
      popSourceLaw {ω | forestObs ((outPop r T (enteringState (k := k) σ r η A,
        speciesHeight σ A) ω).forest j) ∈ B} =
        kLaw (Fintype.card X) (speciesHeight σ A) T
          (forestObs ((enteringState (k := k) σ r η A).forest j)) B :=
    fun η B hB => law_outPop hr T j hB (valid_covers (k := k) σ r η _ rfl hA).1.1
  have hmain := hudson_map_population σ r j (speciesHeight σ A) T
    (fun st ω => forestObs ((outPop r T st ω).forest j)) hm hlaw
  rw [e, hmain, msc_map_population σ hA, htop, map_entering_eq σ r j hA hIH]

/-- **The eventual forest of one site in the root population** has, under the multispecies
coalescent with recombination, the law of the forest of lineages leaving the root population
under the multispecies coalescent. -/
theorem map_root_eq (hr : ∀ b, 0 ≤ r b) (j : Fin k) :
    (hudsonLaw X).map (fun η => evObs r (populationTop σ univ) j
        (enteringState (k := k) σ r η univ, speciesHeight σ univ) (η univ)) =
      (Measure.pi fun _ : Finset X => popLaw (Fintype.card X)).map
        (fun η => forestObs (mscLineages σ (ofPopSources η) univ)) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have hIH : ∀ B ∈ childClusters σ.clusters univ,
      (hudsonLaw X).map (fun η => forestObs ((leavingState (k := k) σ r η B).forest j)) =
        (Measure.pi fun _ : Finset X => popLaw (Fintype.card X)).map
          (fun η => forestObs (mscLineages σ (ofPopSources η) B)) := by
    intro B hB
    have hBc := mem_childClusters.1 hB
    refine map_leaving_eq σ hr j _ rfl hBc.1 ?_
    rintro rfl
    exact absurd hBc.2.1 (lt_irrefl _)
  have hG : GoodState fun q : (ℕ → ℝ × ℝ) × (Finset X → ℕ → ℝ × ℝ) =>
      (enteringState (k := k) σ r q.2 univ, speciesHeight σ univ) :=
    ((goodState_enteringState_leavingState σ r x _ rfl).1.comp measurable_snd).withTime
      measurable_const
  have hlaw : ∀ η B, MeasurableSet B →
      popSourceLaw {ω | evObs r (populationTop σ univ) j (enteringState (k := k) σ r η univ,
        speciesHeight σ univ) ω ∈ B} =
        kLaw (Fintype.card X) (speciesHeight σ univ) (populationTop σ univ)
          (forestObs ((enteringState (k := k) σ r η univ).forest j)) B :=
    fun η B hB => law_evObs hr _ j hB _ _ (valid_covers (k := k) σ r η _ rfl σ.univ_mem).1.1 rfl
  have hmain := hudson_map_population σ r j (speciesHeight σ univ) (populationTop σ univ)
    (evObs r (populationTop σ univ) j) (hG.measurable_evObs r _ j measurable_fst) hlaw
  rw [hmain, msc_map_population σ σ.univ_mem, map_entering_eq σ r j σ.univ_mem hIH]

end Tree

end Caster.Hudson
