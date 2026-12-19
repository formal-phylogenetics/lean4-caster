module

public import Caster.Consistency

/-!
# The lengths of the gene trees of the multispecies coalescent under extreme rates

Bounds on the substitution-unit (SU) lengths of the true gene tree `mscGeneTree σ ω` with a rate
field `r`, for every draw of the sources with nonnegative waiting times:

* `mscGeneTree_leafHeights`: the leaf of each taxon is at the height of its leaf in the species
  tree (the lineages are sampled there, and coalescences only add nodes above them).
* `mscSuLength_singleton_ge`: the pendant edge of a taxon `b` is at least the integral of the
  rate over the lower half of the pendant branch of `b` in the species tree, where the lineage of
  `b` is alone.
* `pairLength_le_of_rate`: when the rate along the lineages of `a` and `d` is
  `ε / (1 + h²)` at every height `h`, the path between `a` and `d` has SU length at most `2 π ε`.
-/

@[expose] public noncomputable section

open Finset MeasureTheory Phylogenetics Phylogenetics.TimedTree Wastral

namespace Caster

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### The heights of the leaves -/

/-- Every leaf of `T` is at the height of the leaf of its taxon in the species tree. -/
def LeafHeights (σ : SpeciesTree X) (T : TimedTree X) : Prop :=
  ∀ x ∈ T.tree.leafSet, T.height {x} = speciesHeight σ {x}

/-- Joining two lineages keeps the heights of their leaves. -/
theorem LeafHeights.join {σ : SpeciesTree X} {u v : TimedTree X} (hu : LeafHeights σ u)
    (hv : LeafHeights σ v) (hd : Disjoint u.tree.leafSet v.tree.leafSet) (s : ℝ) :
    LeafHeights σ (u.join v s) := by
  intro x hx
  rw [leafSet_join, mem_union] at hx
  rcases hx with hx | hx
  · rw [height_join_of_mem_left s hd (GeneTree.singleton_mem_clusters hx)]
    exact hu x hx
  · rw [height_join_of_mem_right s hd (GeneTree.singleton_mem_clusters hx)]
    exact hv x hx

/-- **The lineages leaving a population keep their leaves at the heights of the species tree.** -/
theorem mscLineages_leafHeights (σ : SpeciesTree X) {ω : MSCSources X}
    (hw : ∀ A n, 0 ≤ ω.wait A n) (A : Finset X) (hA : A ∈ σ.clusters) :
    ∀ T ∈ mscLineages σ ω A, LeafHeights σ T := by
  induction hn : A.card using Nat.strong_induction_on generalizing A with
  | _ n ih =>
  set ent := (if A.card = 1 then A.toList.map fun x => TimedTree.leaf x (speciesHeight σ A)
    else []) ++ (childClusters σ.clusters A).toList.attach.flatMap fun B => mscLineages σ ω B.1
    with hent_def
  have hent : BuiltLineagesAt (LeafHeights σ) ent (speciesHeight σ A) := by
    by_cases hA1 : A.card = 1
    · obtain ⟨x, rfl⟩ := card_eq_one.1 hA1
      have hnil : ((childClusters σ.clusters {x}).toList.attach.flatMap
          fun B => mscLineages σ ω B.1) = [] := by
        refine List.flatMap_eq_nil_iff.2 fun B _ => absurd B.2 fun h => ?_
        have key : ∀ C, C ∉ childClusters σ.clusters {x} := by
          rw [σ.isHierarchy.childClusters_singleton x]
          exact fun C => notMem_empty C
        exact key _ (mem_toList.1 h)
      rw [hent_def, ite_eq_left hA1, hnil, List.append_nil, toList_singleton, List.map_singleton]
      refine ⟨fun T hT => ?_, by simp [lineageTaxa, GeneTree.leaves]⟩
      rw [List.mem_singleton] at hT
      subst hT
      refine ⟨.leaf x _, le_rfl, fun y hy => ?_⟩
      simp only [tree_leaf, GeneTree.leafSet_leaf, mem_singleton] at hy
      subst hy
      rfl
    · have hA2 : 2 ≤ A.card := by
        have := card_pos.2 (σ.nonempty_of_mem A hA)
        omega
      rw [hent_def, ite_eq_right hA1, List.nil_append]
      have hch : ∀ B : {B // B ∈ (childClusters σ.clusters A).toList},
          B.1 ∈ childClusters σ.clusters A := fun B => mem_toList.1 B.2
      have hperm : (lineageTaxa ((childClusters σ.clusters A).toList.attach.flatMap
          fun B => mscLineages σ ω B.1)).Perm
          ((childClusters σ.clusters A).toList.attach.flatMap fun B => B.1.toList) := by
        rw [lineageTaxa, List.flatMap_assoc]
        exact List.Perm.flatMap_left _ fun B _ =>
          (lineageTaxa_mscLineages_perm σ ω _ rfl (mem_childClusters.1 (hch B)).1).2
      refine ⟨fun T hT => ?_,
        (hperm.trans (perm_flatMap_childClusters σ hA2)).nodup_iff.2 (nodup_toList A)⟩
      obtain ⟨B, -, hTB⟩ := List.mem_flatMap.1 hT
      have hBc := mem_childClusters.1 (hch B)
      obtain ⟨t', ht', hB, -⟩ := mscLineages_spec σ hw B.1 hBc.1
      obtain ⟨hTb, hTt, -⟩ := hB.1 T hTB
      rw [populationTop_of_mem_childClusters σ hA (hch B), WithTop.coe_le_coe] at ht'
      exact ⟨hTb, hTt.trans ht', ih _ (hn ▸ card_lt_card hBc.2.1) B.1 hBc.1 rfl T hTB⟩
  intro T hT
  rw [mscLineages_eq, ← hent_def] at hT
  obtain ⟨t', -, h', -⟩ := coalesceIn_builtLineagesAt (hw A) (ω.pick A) (populationTop σ A)
    (P := LeafHeights σ) (t₀ := speciesHeight σ A)
    (fun u v s hu hv hd _ _ _ => hu.join hv hd s) ent.length hent le_rfl
    (speciesHeight_le_populationTop σ hA)
  exact (h'.1 T hT).2.2

/-- **The leaves of the true gene tree are at the heights of the leaves of the species tree.** -/
theorem mscGeneTree_leafHeights (σ : SpeciesTree X) {ω : MSCSources X}
    (hw : ∀ A n, 0 ≤ ω.wait A n) (x : X) :
    (mscGeneTree σ ω).height {x} = speciesHeight σ {x} := by
  have hX := σ.nonempty_of_mem univ σ.univ_mem
  have hperm := (lineageTaxa_mscLineages_perm σ ω _ rfl σ.univ_mem).2
  have hne : mscLineages σ ω univ ≠ [] := by
    intro h
    rw [h] at hperm
    have := hperm.length_eq
    simp only [lineageTaxa, List.flatMap_nil, List.length_nil, length_toList] at this
    exact absurd this.symm (card_pos.2 hX).ne'
  obtain ⟨T, hT⟩ := List.exists_mem_of_ne_nil _ hne
  have hmem : mscGeneTree σ ω ∈ mscLineages σ ω univ := by
    unfold mscGeneTree
    cases h : mscLineages σ ω univ with
    | nil => exact absurd h hne
    | cons T' l => simp
  exact mscLineages_leafHeights σ hw univ σ.univ_mem _ hmem x
    (by rw [(mscGeneTree_spec σ hw).2.1]; exact mem_univ x)

/-! ### Pendant edges -/

/-- A cluster strictly containing the taxon `b` has its most recent common ancestor at least the
length of the pendant branch of `b` above the leaf of `b`. -/
theorem speciesHeight_ge_singleton (σ : SpeciesTree X) {b : X} (hbu : ({b} : Finset X) ≠ univ)
    {D : Finset X} (hbD : b ∈ D) (hD : D ≠ {b}) :
    speciesHeight σ {b} + σ.length {b} ≤ speciesHeight σ D := by
  unfold speciesHeight
  have hsub : σ.clusters.filter (fun B => D ⊆ B ∧ B ≠ univ) ⊆
      (σ.clusters.filter fun B => {b} ⊆ B ∧ B ≠ univ).erase {b} := by
    intro B hB
    rw [mem_filter] at hB
    refine mem_erase.2 ⟨fun h => ?_, mem_filter.2 ⟨hB.1, singleton_subset_iff.2 (hB.2.1 hbD),
      hB.2.2⟩⟩
    subst h
    exact hD (Subset.antisymm hB.2.1 (singleton_subset_iff.2 hbD))
  have hb : ({b} : Finset X) ∈ σ.clusters.filter fun B => {b} ⊆ B ∧ B ≠ univ :=
    mem_filter.2 ⟨σ.singleton_mem b, Subset.rfl, hbu⟩
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := σ.length) fun B hB _ =>
    (σ.length_pos B (mem_filter.1 (mem_of_mem_erase hB)).1
      (mem_filter.1 (mem_of_mem_erase hB)).2.2).le
  have h2 := Finset.add_sum_erase _ σ.length hb
  linarith

/-- Below the parent of the leaf `b`, the lineage of `b` runs along the pendant branch of `b`. -/
theorem mscBranchAt_singleton (σ : SpeciesTree X) {b : X} (hbu : ({b} : Finset X) ≠ univ)
    {h : ℝ} (h1 : speciesHeight σ {b} ≤ h) (h2 : h < speciesHeight σ {b} + σ.length {b}) :
    mscBranchAt σ {b} h = {b} := by
  have hfil : (σ.clusters.filter fun D => {b} ⊆ D ∧ speciesHeight σ D ≤ h) = {{b}} := by
    ext D
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨-, hbD, hDh⟩
      by_contra hne
      have := speciesHeight_ge_singleton σ hbu (singleton_subset_iff.1 hbD) hne
      linarith
    · rintro rfl
      exact ⟨σ.singleton_mem b, Subset.rfl, h1⟩
  rw [mscBranchAt, hfil, sup_singleton, id]

/-- **A pendant edge of the gene tree** is at least the integral of the rate along the lower half
of the pendant branch of its taxon in the species tree. -/
theorem mscSuLength_singleton_ge (σ : SpeciesTree X) {ω : MSCSources X}
    (hw : ∀ A n, 0 ≤ ω.wait A n) {r : MSCRateField X} (hr0 : ∀ D h, 0 ≤ r D h)
    (hrm : ∀ D, Measurable (r D)) (hri : ∀ D a b, IntervalIntegrable (r D) volume a b)
    {b : X} (hbu : ({b} : Finset X) ≠ univ) {R : ℝ} (hR : ∀ h, r {b} h = R) :
    R * (σ.length {b} / 2) ≤ mscSuLength σ r (mscGeneTree σ ω) {b} := by
  obtain ⟨hB, hl, hfit⟩ := mscGeneTree_spec σ hw
  set T := mscGeneTree σ ω
  set hb := speciesHeight σ {b}
  set lb := σ.length {b}
  have hlb : 0 < lb := σ.length_pos _ (σ.singleton_mem b) hbu
  have hleaf : T.height {b} = hb := mscGeneTree_leafHeights σ hw b
  -- the parent of `{b}` in the gene tree is no lower than the parent of `b` in the species tree
  have hpar : hb + lb ≤ T.parentHeight {b} := by
    have hss : ({b} : Finset X) ⊂ T.tree.leafSet := by
      rw [hl]
      exact ssubset_of_subset_of_ne (subset_univ _) hbu
    obtain ⟨⟨D, hD, hbD, hDeq⟩, -⟩ := T.parentHeight_spec hss
    rw [← hDeq]
    exact (speciesHeight_ge_singleton σ hbu (singleton_subset_iff.1 hbD.subset)
      (Ne.symm hbD.ne)).trans (hfit D hD)
  have hint := intervalIntegrable_lineage σ hrm hri b
  unfold mscSuLength
  rw [hleaf, ← intervalIntegral.integral_add_adjacent_intervals (hint hb (hb + lb / 2))
    (hint (hb + lb / 2) (T.parentHeight {b}))]
  have h1 : ∫ h in hb..hb + lb / 2, r (mscBranchAt σ {b} h) h = R * (lb / 2) := by
    rw [intervalIntegral.integral_congr (g := fun _ => R) fun h hh => ?_]
    · simp only [intervalIntegral.integral_const, smul_eq_mul]
      ring
    · rw [Set.uIcc_of_le (by linarith)] at hh
      simp only
      rw [mscBranchAt_singleton σ hbu hh.1 (by linarith [hh.2]), hR]
  have h2 : 0 ≤ ∫ h in hb + lb / 2..T.parentHeight {b}, r (mscBranchAt σ {b} h) h :=
    intervalIntegral.integral_nonneg (by linarith) fun h _ => hr0 _ _
  linarith

/-! ### The path between two taxa -/

/-- `∫ ε / (1 + h²) ≤ π ε` over any interval. -/
theorem integral_rate_le {ε : ℝ} (hε : 0 ≤ ε) (s t : ℝ) :
    ∫ h in s..t, ε * (1 + h ^ 2)⁻¹ ≤ Real.pi * ε := by
  rw [intervalIntegral.integral_const_mul, integral_inv_one_add_sq]
  have h1 := Real.arctan_lt_pi_div_two t
  have h2 := Real.neg_pi_div_two_lt_arctan s
  nlinarith

/-- **The path between `a` and `d`** in the gene tree is at most `2 π ε` when the rate along the
lineages of `a` and `d` is `ε / (1 + h²)` at every height. -/
theorem pairLength_le_of_rate (σ : SpeciesTree X) {ω : MSCSources X}
    (hw : ∀ A n, 0 ≤ ω.wait A n) {r : MSCRateField X}
    (hrm : ∀ D, Measurable (r D)) (hri : ∀ D a b, IntervalIntegrable (r D) volume a b)
    {a d : X} (had : a ≠ d) {ε : ℝ} (hε : 0 ≤ ε)
    (hra : ∀ h, r (mscBranchAt σ {a} h) h = ε * (1 + h ^ 2)⁻¹)
    (hrd : ∀ h, r (mscBranchAt σ {d} h) h = ε * (1 + h ^ 2)⁻¹) :
    (mscSuGeneTree σ r (mscGeneTree σ ω)).pairLength {a, d} ≤ 2 * Real.pi * ε := by
  obtain ⟨hB, hl, hfit⟩ := mscGeneTree_spec σ hw
  have hloc := intervalIntegrable_lineage σ hrm hri
  rw [Wastral.TimedTree.Built.pairLength_eq hB had (by simp [hl]) (by simp [hl])
    (mscSuGeneTree σ r (mscGeneTree σ ω)) rfl (lineageRateIntegral σ r a)
    (lineageRateIntegral σ r d)
    (fun C hC hCr hxC _ => mscSuLength_eq σ hB hfit r (hloc a) hC hCr hxC)
    (fun C hC hCr hyC _ => mscSuLength_eq σ hB hfit r (hloc d) hC hCr hyC)]
  unfold lineageRateIntegral
  rw [intervalIntegral.integral_interval_sub_left (hloc a _ _) (hloc a _ _),
    intervalIntegral.integral_interval_sub_left (hloc d _ _) (hloc d _ _)]
  simp only [hra, hrd]
  have := integral_rate_le hε ((mscGeneTree σ ω).height {a}) ((mscGeneTree σ ω).mrcaHeight {a, d})
  have := integral_rate_le hε ((mscGeneTree σ ω).height {d}) ((mscGeneTree σ ω).mrcaHeight {a, d})
  linarith

end Caster
