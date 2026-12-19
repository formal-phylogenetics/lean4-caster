module

public import Caster.Hudson.Tree
public import Wastral.Length.MSCTimes.InducedForests
public import Mathlib.Probability.IdentDistrib

/-!
# The genealogy of one site under the coalescent with recombination

Under the multispecies coalescent with recombination (`Caster.Hudson.Model`), the genealogy of each
site has the law of the gene tree of the multispecies coalescent (`hudson_marginal`, `supp:hudson`):
the clusters and the heights of the clusters of the genealogy of the site `j` have the law of those
of `Phylogenetics.mscGeneTree σ` under `Phylogenetics.mscSourcesLaw`. In particular the site `j`
finds its most recent common ancestor almost surely (`ae_found`).

## Proof

In each population, the forest of the site `j` evolves as Kingman's coalescent on its trees
(`Caster.Hudson.law_evObs`), and the populations are independent, so the eventual forest of `j` in
the root population has the law of the lineages leaving the root population under the multispecies
coalescent (`Caster.Hudson.map_root_eq`): almost surely a single tree. When the forest of `j` is a
single tree, that tree holds all the species, so in a settled state it is the recorded tree of `j`,
its genealogy (`profile_genealogy_of_card`).
-/

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

open Finset MeasureTheory ProbabilityTheory Phylogenetics Wastral

namespace Caster.Hudson

variable {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}

/-! ### The recorded tree of a site -/

/-- No lineage carries a site whose tree holds all the species. -/
def State.Settled (s : State X k) : Prop := ∀ l ∈ s.lins, ∀ i ∈ l.sites, ¬ l.Complete i

theorem State.settled_settle (s : State X k) : s.settle.Settled := by
  intro l hl i hi
  simp only [State.settle, List.mem_filter, List.mem_map] at hl
  obtain ⟨⟨l₀, -, rfl⟩, -⟩ := hl
  exact (Finset.mem_filter.1 hi).2

/-- **A single tree holding all the species is recorded**: in a valid settled state whose forests
carry all the species, a site whose forest is a single tree has found its most recent common
ancestor, and that tree is recorded. -/
private theorem State.found_of_length_eq_one {s : State X k} (hset : s.Settled)
    (hcov : s.Covers univ) {j : Fin k} (h1 : (s.forest j).length = 1) :
    ∃ T, s.found j = some T ∧ s.forest j = [T] := by
  obtain ⟨T, hT⟩ := List.length_eq_one_iff.1 h1
  have hall : T.tree.leafSet = univ := by
    refine Finset.eq_univ_of_forall fun x => GeneTree.mem_leafSet.2 ?_
    have := (hcov j).mem_iff.2 (Finset.mem_toList.2 (mem_univ x))
    rw [hT] at this
    simpa [lineageTaxa] using this
  refine ⟨T, ?_, hT⟩
  rw [State.forest_eq] at hT
  rcases hf : s.found j with _ | T'
  · rw [hf, Option.toList_none, List.append_nil] at hT
    have hmem : T ∈ s.lins.filterMap (fun l => l.siteTree j) := by rw [hT]; simp
    obtain ⟨l, hl, hlT⟩ := List.mem_filterMap.1 hmem
    unfold Lineage.siteTree at hlT
    split_ifs at hlT with hj
    rw [Option.some_inj] at hlT
    exact absurd (by unfold Lineage.Complete; rw [hlT]; exact hall) (hset l hl j hj)
  · rw [hf, Option.toList_some] at hT
    obtain ⟨-, h⟩ := List.append_eq_singleton_iff.1 hT |>.resolve_right (by
      rintro ⟨-, h⟩
      exact absurd h (List.cons_ne_nil _ _))
    rw [List.singleton_inj.1 h]

variable [Nonempty X] (σ : SpeciesTree X) {r : ℕ → ℝ}

/-- The steps of the root population are valid, settled, and their forests carry all the
species. -/
private theorem rootRun_spec (r : ℕ → ℝ) (η : Finset X → ℕ → ℝ × ℝ) (n : ℕ) :
    (rootRun (k := k) σ r η n).1.Valid ∧ (rootRun (k := k) σ r η n).1.Settled ∧
      (rootRun (k := k) σ r η n).1.Covers univ := by
  have h := valid_covers (k := k) σ r η _ rfl σ.univ_mem
  refine runPop_spec r _ (fun s => s.Valid ∧ s.Settled ∧ s.Covers univ)
    (fun s e t hs he => ⟨hs.1.apply_settle he t, State.settled_settle _,
      hs.2.2.apply_settle he t⟩) n _ _ ⟨h.1.1, ?_, h.1.2⟩
  rw [enteringState_eq_settle]
  exact State.settled_settle _

/-- The eventual forest of the site `j` in the root population. -/
def rootObs (r : ℕ → ℝ) (j : Fin k) (η : Finset X → ℕ → ℝ × ℝ) : ForestObs X :=
  evObs r (populationTop σ univ) j (enteringState σ r η univ, speciesHeight σ univ) (η univ)

/-- **The genealogy is the eventual forest**: when the eventual forest of `j` in the root
population is a single tree, `j` finds its most recent common ancestor, and its genealogy is that
tree. -/
theorem profile_genealogy_of_card (r : ℕ → ℝ) (j : Fin k) (η : Finset X → ℕ → ℝ × ℝ)
    (h1 : (rootObs (k := k) σ r j η).1.1.card = 1) :
    (∃ n, ((rootRun (k := k) σ r η n).1.found j).isSome) ∧
      (genealogy σ r η j).profile = profileOfObs (rootObs σ r j η) := by
  classical
  set st := (enteringState (k := k) σ r η univ, speciesHeight σ univ) with hst
  have hvalid : st.1.Valid := (valid_covers (k := k) σ r η _ rfl σ.univ_mem).1.1
  have hrun : ∀ n, rootRun (k := k) σ r η n = runPop r (populationTop σ univ) n st (η univ) :=
    fun n => rfl
  -- the run at `evIdx` has a single tree of `j`, recorded
  set N := evIdx r (populationTop σ univ) j st (η univ)
  have hN : ((rootRun (k := k) σ r η N).1.forest j).length = 1 := by
    have hspec := (rootRun_spec (k := k) σ r η N).1
    rw [← card_forestObs_roots (hspec.forest j)]
    exact h1
  have hex : ∃ n, ((rootRun (k := k) σ r η n).1.found j).isSome := by
    obtain ⟨T, hT, -⟩ := State.found_of_length_eq_one
      (rootRun_spec (k := k) σ r η N).2.1 (rootRun_spec (k := k) σ r η N).2.2 hN
    exact ⟨N, by rw [hT]; rfl⟩
  refine ⟨hex, ?_⟩
  -- the first step at which `j` is recorded
  set n₀ := Nat.find hex
  obtain ⟨T₀, hT₀⟩ := Option.isSome_iff_exists.1 (Nat.find_spec hex)
  have hgen : genealogy σ r η j = T₀ := by
    rw [genealogy, dite_eq_left hex, hT₀, Option.getD_some]
  have hsing : ((rootRun (k := k) σ r η n₀).1.forest j) = [T₀] :=
    State.length_forest_of_found (rootRun_spec (k := k) σ r η n₀).1 hT₀
  -- from `n₀` on, the forest of `j` is that single tree
  have hall : ∀ d, ((runPop r (populationTop σ univ) (n₀ + d) st (η univ)).1.forest j).length =
      1 ∧ forestObs ((runPop r (populationTop σ univ) (n₀ + d) st (η univ)).1.forest j) =
        forestObs [T₀] := by
    intro d
    induction d with
    | zero =>
      rw [add_zero, ← hrun, hsing]
      exact ⟨rfl, rfl⟩
    | succ d ih =>
      rcases runPop_forest_step r (populationTop σ univ) j (n₀ + d) st (η univ) hvalid with h | h
      · rw [← add_assoc]
        exact ⟨h.1.trans ih.1, h.2.trans ih.2⟩
      · omega
  rw [hgen, ← profileOfObs_forestObs, rootObs, ← (hall N).2,
    evObs_eq r (populationTop σ univ) j hvalid (η univ) (by omega)]

/-- **The eventual root forest is a single tree** almost surely. -/
theorem ae_card_rootObs (hr : ∀ b, 0 ≤ r b) (j : Fin k) :
    ∀ᵐ η ∂hudsonLaw X, (rootObs (k := k) σ r j η).1.1.card = 1 := by
  obtain ⟨x⟩ := ‹Nonempty X›
  set E : Set (ForestObs X) := Prod.fst ⁻¹' (Prod.fst ⁻¹' {R | R.card = 1})
  have hE : MeasurableSet E :=
    measurable_fst (measurable_fst (Set.to_countable _).measurableSet)
  have hG : GoodState fun η : Finset X → ℕ → ℝ × ℝ =>
      (enteringState (k := k) σ r η univ, speciesHeight σ univ) :=
    (goodState_enteringState_leavingState σ r x _ rfl).1.withTime measurable_const
  have hm : Measurable (rootObs (k := k) σ r j) :=
    hG.measurable_evObs r _ j (measurable_pi_apply univ)
  have hmsc : Measurable fun η : Finset X → PopSources (Fintype.card X) =>
      forestObs (mscLineages σ (ofPopSources η) univ) :=
    Phylogenetics.GoodForest.measurable_forestObs (goodForest_mscLineages σ _ rfl σ.univ_mem).2
  have hlaw := map_root_eq (k := k) σ hr j
  have h1 : (hudsonLaw X) (rootObs (k := k) σ r j ⁻¹' Eᶜ) = 0 := by
    rw [← Measure.map_apply hm hE.compl]
    unfold rootObs
    rw [hlaw, Measure.map_apply hmsc hE.compl]
    have hempty : (fun η : Finset X → PopSources (Fintype.card X) =>
        forestObs (mscLineages σ (ofPopSources η) univ)) ⁻¹' Eᶜ = ∅ := by
      ext η
      obtain ⟨T, hT⟩ := mscLineages_univ_eq_singleton σ (ofPopSources η)
      simp [E, hT, forestObs]
    rw [hempty, measure_empty]
  rw [ae_iff]
  convert h1 using 2
  ext η
  simp [E]

/-! ### The law of the genealogy -/

/-- **Each site finds its most recent common ancestor** almost surely. -/
theorem ae_found (σ : SpeciesTree X) {r : ℕ → ℝ} (hr : ∀ b, 0 ≤ r b) (j : Fin k) :
    ∀ᵐ η ∂hudsonLaw X, ∃ n, ((rootRun σ r η n).1.found j).isSome :=
  (ae_card_rootObs σ hr j).mono fun η h => (profile_genealogy_of_card σ r j η h).1

/-- The clusters and heights of the gene tree of the multispecies coalescent, from the forest
leaving the root population. -/
private theorem profile_mscGeneTree (ω : MSCSources X) :
    (mscGeneTree σ ω).profile = profileOfObs (forestObs (mscLineages σ ω univ)) := by
  obtain ⟨T, hT⟩ := mscLineages_univ_eq_singleton σ ω
  rw [mscGeneTree, hT, List.headD_cons, profileOfObs_forestObs]

/-- **The genealogy of a site under the coalescent with recombination** (`supp:hudson`): under the
multispecies coalescent with recombination on the species tree `σ`, with recombination rates
`r b ≥ 0`, the genealogy of each site `j` has the law of the gene tree of the multispecies
coalescent on `σ`. Their clusters and the heights of their clusters
(`Phylogenetics.TimedTree.profile`) are identically distributed. -/
theorem hudson_marginal (σ : SpeciesTree X) {r : ℕ → ℝ} (hr : ∀ b, 0 ≤ r b) (j : Fin k) :
    IdentDistrib (fun η => (genealogy σ r η j).profile) (fun ω => (mscGeneTree σ ω).profile)
      (hudsonLaw X) (mscSourcesLaw X) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  set N := Fintype.card X
  have hG : GoodState fun η : Finset X → ℕ → ℝ × ℝ =>
      (enteringState (k := k) σ r η univ, speciesHeight σ univ) :=
    (goodState_enteringState_leavingState σ r x _ rfl).1.withTime measurable_const
  have hm : Measurable (rootObs (k := k) σ r j) :=
    hG.measurable_evObs r _ j (measurable_pi_apply univ)
  have hmsc : Measurable fun η : Finset X → PopSources N =>
      forestObs (mscLineages σ (ofPopSources η) univ) :=
    Phylogenetics.GoodForest.measurable_forestObs (goodForest_mscLineages σ _ rfl σ.univ_mem).2
  have hgen : Measurable fun η => (genealogy (k := k) σ r η j).profile :=
    (measurable_pi_apply j).comp (measurable_genealogy σ r)
  have hpop := measurePreserving_popSources (X := X)
  have hgt : (fun ω : MSCSources X => (mscGeneTree σ ω).profile) =
      (profileOfObs ∘ fun η => forestObs (mscLineages σ (ofPopSources η) univ)) ∘
        fun ω A => popSources ω A := by
    funext ω
    rw [Function.comp_apply, Function.comp_apply, ofPopSources_popSources, profile_mscGeneTree]
  have hgtm : Measurable fun ω : MSCSources X => (mscGeneTree σ ω).profile := by
    rw [hgt]
    exact (measurable_profileOfObs.comp hmsc).comp hpop.measurable
  refine ⟨hgen.aemeasurable, hgtm.aemeasurable, ?_⟩
  have hae : (fun η => (genealogy (k := k) σ r η j).profile) =ᵐ[hudsonLaw X]
      profileOfObs ∘ rootObs σ r j :=
    (ae_card_rootObs σ hr j).mono fun η h => (profile_genealogy_of_card σ r j η h).2
  rw [Measure.map_congr hae, ← Measure.map_map measurable_profileOfObs hm]
  unfold rootObs
  rw [map_root_eq σ hr j, hgt, ← Measure.map_map (measurable_profileOfObs.comp hmsc)
    hpop.measurable, hpop.map_eq, Measure.map_map measurable_profileOfObs hmsc]

end Caster.Hudson
