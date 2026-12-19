module

public import Caster.Hudson.AtomTiling

/-!
# The SU distance of a genealogy along the lineages of its taxa

On a built gene tree fitting the species tree, the SU distance between two taxa (`profileDist`) is
the sum of the integrals of the rate along the lineages of the two taxa, from their leaves up to
their most recent common ancestor (`profileDist_built`, from `Wastral.TimedTree.Built.
pairLength_eq`). Read from the profile of the tree (`profilePath`), this holds almost surely for
the gene tree of the multispecies coalescent, so for the genealogy of every site under the
coalescent with recombination, which has the same law (`ae_profileDist_genealogy`).
-/

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

open Finset MeasureTheory ProbabilityTheory Phylogenetics Wastral

namespace Caster.Hudson

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The smallest cluster of a shape holding `S` (`Phylogenetics.lca`). -/
abbrev shapeMrca (s : Finset X × Finset (Finset X)) (S : Finset X) : Finset X :=
  lca s.2 S

/-- In a built tree, the smallest cluster holding a nonempty set of taxa is a cluster, at the
height of their most recent common ancestor. -/
private theorem shapeMrca_spec {T : TimedTree X} (hT : T.Built) {S : Finset X}
    (hS : S ⊆ T.tree.leafSet) (hSne : S.Nonempty) :
    shapeMrca T.shape S ∈ T.tree.clusters ∧ T.mrcaHeight S = T.height (shapeMrca T.shape S) := by
  have hne : (T.tree.clusters.filter (S ⊆ ·)).Nonempty :=
    ⟨T.tree.leafSet, mem_filter.2 ⟨T.tree.leafSet_mem_clusters, hS⟩⟩
  obtain ⟨K, hK, hmin⟩ := (T.tree.clusters.filter (S ⊆ ·)).exists_min_image card hne
  rw [mem_filter] at hK
  have hsub : ∀ C ∈ T.tree.clusters.filter (S ⊆ ·), K ⊆ C := by
    intro C hC
    have hC' := mem_filter.1 hC
    obtain ⟨z, hz⟩ := hSne
    rcases GeneTree.laminar_clusters hT.nodup _ hK.1 _ hC'.1 with h | h | h
    · exact h
    · exact (eq_of_subset_of_card_le h (hmin C hC)).symm ▸ subset_rfl
    · exact absurd (hC'.2 hz) (disjoint_left.1 h (hK.2 hz))
  have hinf : shapeMrca T.shape S = K := by
    refine le_antisymm (Finset.inf_le (f := id) (mem_filter.2 hK)) ?_
    exact Finset.le_inf fun C hC => hsub C hC
  rw [hinf]
  exact ⟨hK.1, Phylogenetics.TimedTree.mrcaHeight_eq_of ⟨K, hK.1, hK.2, rfl⟩ fun C hC hSC =>
    hT.height_mono hK.1 hC (hsub C (mem_filter.2 ⟨hC, hSC⟩))⟩

/-- **The path length between `x` and `y` read from a profile**: the increments of the integrals of
the rate along the lineages of `x` and `y`, from their leaves to their most recent common
ancestor. -/
def profilePath (σ : SpeciesTree X) (ρ : MSCRateField X) (P : TreeProfile X) (x y : X) : ℝ :=
  (lineageRateIntegral σ ρ x (P.2 (shapeMrca P.1 {x, y})) -
      lineageRateIntegral σ ρ x (P.2 (shapeMrca P.1 {x}))) +
    (lineageRateIntegral σ ρ y (P.2 (shapeMrca P.1 {x, y})) -
      lineageRateIntegral σ ρ y (P.2 (shapeMrca P.1 {y})))

private theorem profile_height {T : TimedTree X} {C : Finset X} (hC : C ∈ T.tree.clusters) :
    T.profile.2 C = T.height C := by
  simp [TimedTree.profile, hC]

/-- **The SU distance on a built tree** fitting the species tree is its path length along the
lineages of the two taxa. -/
theorem profileDist_built (σ : SpeciesTree X) {ρ : MSCRateField X} (hρ0 : ∀ D h, 0 ≤ ρ D h)
    (hloc : ∀ x a b, IntervalIntegrable (fun h => ρ (mscBranchAt σ {x} h) h) volume a b)
    {T : TimedTree X} (hT : T.Built) (hl : T.tree.leafSet = univ)
    (hfit : ∀ C ∈ T.tree.clusters, speciesHeight σ C ≤ T.height C) {x y : X} (hxy : x ≠ y) :
    profileDist σ ρ T.profile x y = profilePath σ ρ T.profile x y := by
  have hx : x ∈ T.tree.leafSet := hl ▸ mem_univ x
  have hy : y ∈ T.tree.leafSet := hl ▸ mem_univ y
  have hmem : ∀ C ∈ T.tree.clusters, profileSuLength σ ρ T.profile C = mscSuLength σ ρ T C := by
    intro C hC
    unfold profileSuLength mscSuLength
    have h2 : TimedTree.parentHeightOf T.profile.1 T.profile.2 C = T.parentHeight C := by
      rw [TimedTree.parentHeight_eq]
      unfold TimedTree.parentHeightOf
      congr 1
      refine Set.image_congr fun D hD => ?_
      exact profile_height hD.1
    rw [profile_height hC, h2]
  have hnn : ∀ C ∈ T.tree.clusters, C ≠ T.tree.leafSet → 0 ≤ mscSuLength σ ρ T C := by
    intro C hC hCr
    have hle := Wastral.TimedTree.Built.len_nonneg hT C (mem_erase.2 ⟨hCr, hC⟩)
    simp only [TimedTree.toGeneTreeData, sub_nonneg] at hle
    exact intervalIntegral.integral_nonneg hle fun h _ => hρ0 _ _
  have hsplit : T.profile.1.2.filter (fun C => (x ∈ C ∧ y ∉ C) ∨ (y ∈ C ∧ x ∉ C)) =
      (T.tree.clusters.erase T.tree.leafSet).filter (fun C => x ∈ C ∧ y ∉ C) ∪
        (T.tree.clusters.erase T.tree.leafSet).filter (fun C => y ∈ C ∧ x ∉ C) := by
    ext C
    simp only [mem_filter, mem_union, mem_erase]
    constructor
    · rintro ⟨hC, h | h⟩
      · exact Or.inl ⟨⟨fun e => h.2 (e ▸ hy), hC⟩, h⟩
      · exact Or.inr ⟨⟨fun e => h.2 (e ▸ hx), hC⟩, h⟩
    · rintro (⟨⟨-, hC⟩, h⟩ | ⟨⟨-, hC⟩, h⟩)
      · exact ⟨hC, Or.inl h⟩
      · exact ⟨hC, Or.inr h⟩
  have hdisj : Disjoint ((T.tree.clusters.erase T.tree.leafSet).filter (fun C => x ∈ C ∧ y ∉ C))
      ((T.tree.clusters.erase T.tree.leafSet).filter (fun C => y ∈ C ∧ x ∉ C)) :=
    disjoint_filter.2 fun C _ h1 h2 => h2.2 h1.1
  have hxy2 : ({x, y} : Finset X) ⊆ T.tree.leafSet := insert_subset hx (singleton_subset_iff.2 hy)
  obtain ⟨hK, hKh⟩ := shapeMrca_spec hT hxy2 (insert_nonempty _ _)
  obtain ⟨hKx, hKxh⟩ := shapeMrca_spec hT (singleton_subset_iff.2 hx) (singleton_nonempty x)
  obtain ⟨hKy, hKyh⟩ := shapeMrca_spec hT (singleton_subset_iff.2 hy) (singleton_nonempty y)
  have hpath : profilePath σ ρ T.profile x y =
      (lineageRateIntegral σ ρ x (T.mrcaHeight {x, y}) -
          lineageRateIntegral σ ρ x (T.height {x})) +
        (lineageRateIntegral σ ρ y (T.mrcaHeight {y, x}) -
          lineageRateIntegral σ ρ y (T.height {y})) := by
    unfold profilePath
    rw [pair_comm y x, hKh, ← Wastral.TimedTree.Built.mrcaHeight_singleton hT hx,
      ← Wastral.TimedTree.Built.mrcaHeight_singleton hT hy, hKxh, hKyh]
    simp only [show T.profile.1 = T.shape from rfl, profile_height hK, profile_height hKx,
      profile_height hKy]
  unfold profileDist
  rw [hpath, hsplit, sum_union hdisj, ← hT.sum_side_fun (lineageRateIntegral σ ρ x) hxy hx hy,
    ← hT.sum_side_fun (lineageRateIntegral σ ρ y) hxy.symm hy hx]
  congr 1
  · refine sum_congr rfl fun C hC => ?_
    rw [mem_filter, mem_erase] at hC
    rw [hmem C hC.1.2, max_eq_right (hnn C hC.1.2 hC.1.1),
      mscSuLength_eq σ hT hfit ρ (hloc x) hC.1.2 hC.1.1 hC.2.1]
  · refine sum_congr rfl fun C hC => ?_
    rw [mem_filter, mem_erase] at hC
    rw [hmem C hC.1.2, max_eq_right (hnn C hC.1.2 hC.1.1),
      mscSuLength_eq σ hT hfit ρ (hloc y) hC.1.2 hC.1.1 hC.2.1]

private theorem measurable_profile_shapeMrca (S : Finset X) :
    Measurable fun P : TreeProfile X => P.2 (shapeMrca P.1 S) :=
  measurable_of_countable_fibers (N := fun P : TreeProfile X => P.1)
    (g := fun s (P : TreeProfile X) => P.2 (shapeMrca s S))
    (fun s => measurable_fst (measurableSet_singleton s))
    fun s => (measurable_pi_apply (shapeMrca s S)).comp measurable_snd

private theorem measurable_profilePath (σ : SpeciesTree X) {ρ : MSCRateField X}
    (hloc : ∀ x a b, IntervalIntegrable (fun h => ρ (mscBranchAt σ {x} h) h) volume a b)
    (x y : X) : Measurable fun P : TreeProfile X => profilePath σ ρ P x y := by
  have hc : ∀ z, Continuous (lineageRateIntegral σ ρ z) := fun z =>
    intervalIntegral.continuous_primitive (hloc z) 0
  unfold profilePath
  exact (((hc x).measurable.comp (measurable_profile_shapeMrca _)).sub
    ((hc x).measurable.comp (measurable_profile_shapeMrca _))).add
    (((hc y).measurable.comp (measurable_profile_shapeMrca _)).sub
    ((hc y).measurable.comp (measurable_profile_shapeMrca _)))

/-- **The SU distance in the genealogy of a site** is almost surely its path length along the
lineages of the two taxa. -/
theorem ae_profileDist_genealogy [Nonempty X] (σ : SpeciesTree X) {ρ : MSCRateField X}
    (hρ0 : ∀ D h, 0 ≤ ρ D h) (hρm : ∀ D, Measurable (ρ D))
    (hρi : ∀ D a b, IntervalIntegrable (ρ D) volume a b) {k : ℕ} {r : ℕ → ℝ}
    (hr : ∀ b, 0 ≤ r b) (j : Fin k) {x y : X} (hxy : x ≠ y) :
    ∀ᵐ η ∂hudsonLaw X, profileDist σ ρ (genealogy σ r η j).profile x y =
      profilePath σ ρ (genealogy σ r η j).profile x y := by
  have hloc := fun z => intervalIntegrable_branch σ hρm hρi {z}
  have hE : MeasurableSet {P : TreeProfile X | profileDist σ ρ P x y = profilePath σ ρ P x y} :=
    measurableSet_eq_fun (measurable_profileDist σ hρm x y) (measurable_profilePath σ hloc x y)
  have hmsc : ∀ᵐ ω ∂mscSourcesLaw X, (mscGeneTree σ ω).profile ∈
      {P : TreeProfile X | profileDist σ ρ P x y = profilePath σ ρ P x y} := by
    filter_upwards [ae_mscGeneTree_spec σ] with ω hω
    exact profileDist_built σ hρ0 hloc hω.1 hω.2.1 hω.2.2 hxy
  exact (hudson_marginal σ hr j).symm.ae_mem_snd hE hmsc

end Caster.Hudson
