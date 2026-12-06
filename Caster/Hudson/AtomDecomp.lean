module

public import Caster.Hudson.AtomQuartet
public import Caster.Hudson.AtomProfile

/-!
# The SU distances of a pair unit as killed lengths

For an arrangement `x, y, z, w` of the quartet `e`, the atoms are the first site of `e x`, `e y`
and the second site of `e z`, `e w` (`arrSp`). Almost surely, the SU distance between `e x` and
`e y` in the genealogy of the first site plus that between `e z` and `e w` in the genealogy of the
second is the SU length of the pendant branches of the quartet plus the killed lengths of the
populations of the species tree holding two species of the quartet or more (`ae_dist_decomp`):
each distance is the sum of the integrals of the rate along the lineages of its two atoms up to
their merge (`ae_profileDist_genealogy`), which the populations along the lineages tile
(`tiling`), and the populations holding one species of the quartet make up its pendant branches.
-/

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

open Finset MeasureTheory ProbabilityTheory Phylogenetics Wastral
open Caster.Hudson.PairUnit

namespace Caster.Hudson

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### The arrangement -/

/-- The species index of each atom: `x, y` (first site), `z, w` (second site). -/
def arrIdx (x y z w : Fin 4) : Fin 4 → Fin 4 := ![x, y, z, w]

/-- The species of each atom. -/
def arrSp (e : Fin 4 ↪ X) (x y z w : Fin 4) (a : Fin 4) : X := e (arrIdx x y z w a)

theorem arrIdx_bijective {x y z w : Fin 4} (harr : IsArrangement x y z w) :
    Function.Bijective (arrIdx x y z w) := by
  have hsurj : Function.Surjective (arrIdx x y z w) := by
    intro s
    have hs : s ∈ ({x, y, z, w} : Finset (Fin 4)) := harr ▸ mem_univ s
    simp only [mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
  exact ⟨Finite.injective_iff_surjective.2 hsurj, hsurj⟩

private theorem arrSp_partner_ne {e : Fin 4 ↪ X} {x y z w : Fin 4} (harr : IsArrangement x y z w)
    (a : Fin 4) : arrSp e x y z w (partner a) ≠ arrSp e x y z w a := fun h =>
  partner_ne a ((arrIdx_bijective harr).1 (e.injective h))

theorem arrSp_mem_iff {e : Fin 4 ↪ X} {x y z w : Fin 4} {C : Finset X} {a : Fin 4} :
    arrSp e x y z w a ∈ C ↔ arrIdx x y z w a ∈ quartetIn e C :=
  mem_quartetIn.symm

/-! ### The first node above a leaf -/

/-- The species of the quartet below the first node above the leaf `s`. -/
def firstSet (bal : Bool) (s : Fin 4) : Finset (Fin 4) :=
  if (s : ℕ) < 2 then {0, 1} else if s = 2 ∨ bal then secondSet bal else univ

private theorem firstSet_spec : ∀ (bal : Bool) (S : Finset (Fin 4)), AllowedQ bal S → ∀ s ∈ S,
    (2 ≤ S.card ↔ firstSet bal s ⊆ S) ∧ s ∈ firstSet bal s := by
  decide

private theorem pendantTop_eq (σ : SpeciesTree X) (e : Fin 4 ↪ X) (T : PairTree) (s : Fin 4) :
    pendantTop σ e T s = speciesHeight σ ((firstSet T.balanced s).map e) := by
  have h01 : (({0, 1} : Finset (Fin 4)).map e) = {e 0, e 1} := by simp
  have h23 : (({2, 3} : Finset (Fin 4)).map e) = {e 2, e 3} := by simp
  have h012 : (({0, 1, 2} : Finset (Fin 4)).map e) = {e 0, e 1, e 2} := by simp
  have huniv : ((univ : Finset (Fin 4)).map e) = {e 0, e 1, e 2, e 3} := by
    ext v
    simp only [mem_map, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨s, rfl⟩
      fin_cases s <;> simp
    · rintro (rfl | rfl | rfl | rfl) <;> exact ⟨_, rfl⟩
  unfold pendantTop firstSet cherryHeight secondHeight quartetRootHeight secondSet
  split_ifs <;> simp_all

variable {σ : SpeciesTree X} {ρ : MSCRateField X} {e : Fin 4 ↪ X} {T : PairTree}

/-- **A population of a species of the quartet** holding two of them or more lies above its first
node; holding one, below it. -/
private theorem QuartetFit.pendant_heights (hfit : QuartetFit σ ρ e T) {s : Fin 4} {C : Finset X}
    (hC : C ∈ σ.clusters) (hsC : e s ∈ C) :
    (2 ≤ (quartetIn e C).card → pendantTop σ e T s ≤ speciesHeight σ C) ∧
    (¬ 2 ≤ (quartetIn e C).card → C ≠ univ ∧
      speciesHeight σ C + σ.length C ≤ pendantTop σ e T s ∧ quartetIn e C = {s}) := by
  have hs : s ∈ quartetIn e C := mem_quartetIn.2 hsC
  obtain ⟨hiff, hsf⟩ := firstSet_spec _ _ (hfit.allowed hC) s hs
  rw [pendantTop_eq]
  refine ⟨fun h => speciesHeight_mono σ (map_subset_iff.2 (hiff.1 h)), fun h => ?_⟩
  have hb := heights_between (σ := σ) (e := e) (Q := {s}) (singleton_nonempty s)
    (singleton_subset_iff.2 hsf) hC (singleton_subset_iff.2 hs) (fun h' => h (hiff.2 h'))
  refine ⟨hb.1, hb.2.2, ?_⟩
  have hle : (quartetIn e C).card ≤ 1 := by omega
  obtain ⟨t, ht⟩ := card_le_one_iff_subset_singleton.1 hle
  have hts : s = t := mem_singleton.1 (ht hs)
  subst hts
  exact Subset.antisymm ht (singleton_subset_iff.2 hs)

private theorem speciesHeight_le_pendantTop (σ : SpeciesTree X) (e : Fin 4 ↪ X) (T : PairTree)
    (s : Fin 4) : speciesHeight σ {e s} ≤ pendantTop σ e T s := by
  rw [pendantTop_eq]
  refine speciesHeight_mono σ (singleton_subset_iff.2 (mem_map_of_mem e ?_))
  unfold firstSet secondSet
  fin_cases s <;> cases T.balanced <;> decide

/-! ### The killed lengths of the populations -/

variable (sp : Fin 4 → X)

/-- **The killed length of a population**: `killSum` away from the root, `rootKill` at the
root. -/
def clusterKill (σ : SpeciesTree X) (ρ : MSCRateField X) (R : ℝ) (C : Finset X)
    (η : Finset X → ℕ → ℝ × ℝ) : ℝ :=
  if C = univ then
    rootKill sp (atomsIn sp C) (ρ C) ((enteringState (k := 2) σ (fun _ => R) η C).cfg sp)
      (speciesHeight σ C) (evPair (fun _ => R) ⊤ 0 1
        (enteringState (k := 2) σ (fun _ => R) η C, speciesHeight σ C) (η C))
  else killSum sp (atomsIn sp C) (ρ C) ((enteringState (k := 2) σ (fun _ => R) η C).cfg sp)
    (speciesHeight σ C) (speciesHeight σ C + σ.length C)
    (pairView 0 1 (leavingState (k := 2) σ (fun _ => R) η C))

variable [Nonempty X]

/-- All the species are together in the eventual root forest when it is a single tree. -/
private theorem togetherF_rootObs (σ : SpeciesTree X) {k : ℕ} (r : ℕ → ℝ) (j : Fin k)
    (η : Finset X → ℕ → ℝ × ℝ) (h1 : (rootObs (k := k) σ r j η).1.1.card = 1) (u v : X) :
    TogetherF (rootObs (k := k) σ r j η) u v := by
  set st := (enteringState (k := k) σ r η univ, speciesHeight σ univ)
  have hcov := runPop_spec r (populationTop σ univ) (fun s => s.Valid ∧ s.Covers univ)
    (fun s e t hs he => ⟨hs.1.apply_settle he t, hs.2.apply_settle he t⟩)
    (evIdx r (populationTop σ univ) j st (η univ)) st (η univ)
    (valid_covers (k := k) σ r η _ rfl σ.univ_mem).1
  set L := (runPop r (populationTop σ univ) (evIdx r (populationTop σ univ) j st (η univ)) st
    (η univ)).1.forest j
  have hroot : rootObs (k := k) σ r j η = forestObs L := rfl
  obtain ⟨c, hc⟩ := card_eq_one.1 h1
  have hin : ∀ v : X, v ∈ c := by
    intro v
    have hv : v ∈ lineageTaxa L := (hcov.2 j).mem_iff.2 (mem_toList.2 (mem_univ v))
    obtain ⟨T', hT', hvT⟩ := List.mem_flatMap.1 hv
    have hmem : T'.tree.leafSet ∈ (rootObs (k := k) σ r j η).1.1 := by
      rw [hroot]
      simp only [forestObs, List.mem_toFinset, List.mem_map]
      exact ⟨T', hT', rfl⟩
    rw [hc, mem_singleton] at hmem
    exact hmem ▸ GeneTree.mem_leafSet.2 hvT
  exact ⟨c, by rw [hc]; exact mem_singleton_self c, hin u, hin v⟩

/-- **The leaves in the eventual root forest** are at the heights of their species. -/
private theorem rootObs_leaf (σ : SpeciesTree X) {k : ℕ} (r : ℕ → ℝ) {η : Finset X → ℕ → ℝ × ℝ}
    (hη : AllGood η) (j : Fin k) (u : X) :
    TogetherF (rootObs (k := k) σ r j η) u u ∧
      (rootObs (k := k) σ r j η).2 (mrcaClus (rootObs (k := k) σ r j η) {u}) =
        speciesHeight σ {u} := by
  have hpe := persist_entering (k := k) σ r hη _ rfl (σ.singleton_mem u) j u u
    (mem_singleton_self u)
  rw [forest_enteringState_singleton] at hpe
  have hT : TogetherF (forestObs [TimedTree.leaf u (speciesHeight σ {u})]) u u :=
    ⟨{u}, by simp [forestObs_singleton, GeneTree.leafSet_leaf], mem_singleton_self u,
      mem_singleton_self u⟩
  have h := hpe.1 hT
  rw [(togetherF_leaf hT).2.2] at h
  have hTr : TogetherF (rootObs (k := k) σ r j η) u u := by
    by_contra hn
    rw [(mergeHt_eq_top_iff _ _ _).2 hn] at h
    exact WithTop.top_ne_coe h
  refine ⟨hTr, ?_⟩
  unfold mergeHt at h
  rw [ite_eq_left hTr, show ({u, u} : Finset X) = {u} from insert_eq_of_mem (mem_singleton_self u)]
    at h
  exact WithTop.coe_inj.1 h

private theorem profilePath_profileOfObs (σ : SpeciesTree X) (ρ : MSCRateField X) (F : ForestObs X)
    (u v : X) : profilePath σ ρ (profileOfObs F) u v =
      (lineageRateIntegral σ ρ u (F.2 (mrcaClus F {u, v})) -
          lineageRateIntegral σ ρ u (F.2 (mrcaClus F {u}))) +
        (lineageRateIntegral σ ρ v (F.2 (mrcaClus F {u, v})) -
          lineageRateIntegral σ ρ v (F.2 (mrcaClus F {v}))) := rfl

/-- **The SU distances of a pair unit as killed lengths**: almost surely, the distance between the
atoms `0, 1` in the genealogy of the first site plus that between the atoms `2, 3` in the genealogy
of the second is the SU length of the pendant branches of the quartet plus the killed lengths of
the populations holding two species of the quartet or more. -/
theorem ae_dist_decomp (hfit : QuartetFit σ ρ e T) (hρ0 : ∀ D h, 0 ≤ ρ D h)
    (hρm : ∀ D, Measurable (ρ D)) (hρi : ∀ D a b, IntervalIntegrable (ρ D) volume a b) {R : ℝ}
    (hR : 0 ≤ R) {x y z w : Fin 4} (harr : IsArrangement x y z w) :
    ∀ᵐ η ∂hudsonLaw X,
      profileDist σ ρ (genealogy σ (fun _ => R) η (0 : Fin 2)).profile (arrSp e x y z w 0)
          (arrSp e x y z w 1) +
        profileDist σ ρ (genealogy σ (fun _ => R) η (1 : Fin 2)).profile (arrSp e x y z w 2)
          (arrSp e x y z w 3) =
      ∑ s, T.pend s + ∑ C ∈ σ.clusters.filter (fun C => 2 ≤ (quartetIn e C).card),
        clusterKill (arrSp e x y z w) σ ρ R C η := by
  set sp := arrSp e x y z w
  have hr : ∀ b : ℕ, 0 ≤ (fun _ => R) b := fun _ => hR
  have hloc := fun u => intervalIntegrable_branch σ hρm hρi {u}
  filter_upwards [ae_allGood, ae_card_rootObs σ hr (0 : Fin 2), ae_card_rootObs σ hr (1 : Fin 2),
    ae_profileDist_genealogy σ hρ0 hρm hρi hr (0 : Fin 2) (arrSp_partner_ne (e := e) harr 0).symm,
    ae_profileDist_genealogy σ hρ0 hρm hρi hr (1 : Fin 2) (arrSp_partner_ne (e := e) harr 2).symm]
    with η hη h0 h1 hd0 hd1
  have hcard : ∀ j : Fin 2, (rootObs (k := 2) σ (fun _ => R) j η).1.1.card = 1 := by
    intro j
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · exact h0
    · exact h1
  -- the merge heights of the atoms in the root forest
  obtain ⟨m, hmdef⟩ : ∃ m : Fin 4 → ℝ, m = fun a =>
      (rootObs (k := 2) σ (fun _ => R) (atomSite a) η).2
        (mrcaClus (rootObs (k := 2) σ (fun _ => R) (atomSite a) η) {sp a, sp (partner a)}) :=
    ⟨_, rfl⟩
  have hm : ∀ a, mergeHt (rootObs (k := 2) σ (fun _ => R) (atomSite a) η) (sp a)
      (sp (partner a)) = m a := by
    intro a
    unfold mergeHt
    rw [ite_eq_left (togetherF_rootObs σ _ _ η (hcard _) _ _), hmdef]
  -- each atom merges above its leaf
  have hmleaf : ∀ a, speciesHeight σ {sp a} ≤ m a := by
    intro a
    have hpe := persist_entering (k := 2) σ (fun _ => R) hη _ rfl (σ.singleton_mem (sp a))
      (atomSite a) (sp a) (sp (partner a)) (mem_singleton_self _)
    rw [forest_enteringState_singleton, hm a] at hpe
    have hT : ¬ TogetherF (forestObs [TimedTree.leaf (sp a) (speciesHeight σ {sp a})]) (sp a)
        (sp (partner a)) := fun h => arrSp_partner_ne harr a (togetherF_leaf h).2.1
    rcases hpe.2 hT with h | ⟨h, hh, hle⟩
    · exact absurd h WithTop.coe_ne_top
    · rw [WithTop.coe_inj.1 hh]; exact hle
  -- each distance is the sum of the integrals along the lineages of its atoms
  have hsite : ∀ a : Fin 4,
      profileDist σ ρ (genealogy σ (fun _ => R) η (atomSite a)).profile (sp a) (sp (partner a)) =
        profilePath σ ρ (genealogy σ (fun _ => R) η (atomSite a)).profile (sp a)
          (sp (partner a)) →
      profileDist σ ρ (genealogy σ (fun _ => R) η (atomSite a)).profile (sp a) (sp (partner a)) =
        (∫ h in speciesHeight σ {sp a}..m a, ρ (mscBranchAt σ {sp a} h) h) +
          ∫ h in speciesHeight σ {sp (partner a)}..m (partner a),
            ρ (mscBranchAt σ {sp (partner a)} h) h := by
    intro a hd
    rw [hd, (profile_genealogy_of_card σ _ (atomSite a) η (hcard _)).2,
      profilePath_profileOfObs, (rootObs_leaf σ (fun _ => R) hη (atomSite a) (sp a)).2,
      (rootObs_leaf σ (fun _ => R) hη (atomSite a) (sp (partner a))).2]
    have hma : m a = (rootObs (k := 2) σ (fun _ => R) (atomSite a) η).2
        (mrcaClus (rootObs (k := 2) σ (fun _ => R) (atomSite a) η) {sp a, sp (partner a)}) := by
      rw [hmdef]
    have hmb : m (partner a) = (rootObs (k := 2) σ (fun _ => R) (atomSite a) η).2
        (mrcaClus (rootObs (k := 2) σ (fun _ => R) (atomSite a) η) {sp a, sp (partner a)}) := by
      rw [hmdef]
      simp only [partner_partner, atomSite_partner]
      rw [pair_comm]
    rw [← hma, hmb.trans hma.symm]
    unfold lineageRateIntegral
    rw [intervalIntegral.integral_interval_sub_left (hloc _ _ _) (hloc _ _ _),
      intervalIntegral.integral_interval_sub_left (hloc _ _ _) (hloc _ _ _)]
  have hd0' := hsite 0 hd0
  have hd1' := hsite 2 hd1
  simp only [show atomSite 0 = 0 from rfl, show atomSite 2 = 1 from rfl,
    show partner 0 = 1 from rfl, show partner 2 = 3 from rfl] at hd0' hd1'
  rw [hd0', hd1']
  -- the tiling of each lineage
  set multi := σ.clusters.filter fun C => 2 ≤ (quartetIn e C).card
  set I : Finset X → Fin 4 → ℝ := fun C a => ∫ h in speciesHeight σ C..clampPop σ C (m a), ρ C h
  have hatom : ∀ a, ∫ h in speciesHeight σ {sp a}..m a, ρ (mscBranchAt σ {sp a} h) h =
      T.pend (arrIdx x y z w a) + ∑ C ∈ multi, if sp a ∈ C then I C a else 0 := by
    intro a
    set s := arrIdx x y z w a
    rw [← tiling σ hρm hρi (sp a) (hmleaf a), ← sum_filter_add_sum_filter_not _
      (fun C => 2 ≤ (quartetIn e C).card), hfit.pend s,
      ← tiling σ hρm hρi (e s) (speciesHeight_le_pendantTop σ e T s),
      ← sum_filter_add_sum_filter_not (σ.clusters.filter (e s ∈ ·))
      (fun C => 2 ≤ (quartetIn e C).card)]
    have hpend0 : ∑ C ∈ (σ.clusters.filter (e s ∈ ·)).filter (fun C => 2 ≤ (quartetIn e C).card),
        ∫ h in speciesHeight σ C..clampPop σ C (pendantTop σ e T s), ρ C h = 0 := by
      refine sum_eq_zero fun C hC => ?_
      simp only [mem_filter] at hC
      have hle := (hfit.pendant_heights hC.1.1 hC.1.2).1 hC.2
      unfold clampPop
      split_ifs
      · rw [max_eq_left hle, intervalIntegral.integral_same]
      · rw [max_eq_left ((min_le_left _ _).trans hle), intervalIntegral.integral_same]
    have hpend1 : ∑ C ∈ (σ.clusters.filter (e s ∈ ·)).filter
        (fun C => ¬ 2 ≤ (quartetIn e C).card),
        ∫ h in speciesHeight σ C..clampPop σ C (pendantTop σ e T s), ρ C h =
        ∑ C ∈ (σ.clusters.filter (sp a ∈ ·)).filter (fun C => ¬ 2 ≤ (quartetIn e C).card),
          I C a := by
      refine sum_congr rfl fun C hC => ?_
      simp only [mem_filter] at hC
      obtain ⟨hCu, htop, hQ⟩ := (hfit.pendant_heights hC.1.1 hC.1.2).2 hC.2
      have hlen := σ.length_pos C hC.1.1 hCu
      have hpa : sp (partner a) ∉ C := by
        rw [arrSp_mem_iff, hQ, mem_singleton]
        exact fun h => partner_ne a ((arrIdx_bijective harr).1 h)
      have hmC : speciesHeight σ C + σ.length C ≤ m a := by
        have hpl := persist_leaving (k := 2) σ (fun _ => R) hη hC.1.1 hCu (atomSite a) hC.1.2
          (sp (partner a))
        rw [hm a] at hpl
        have hTL : ¬ TogetherF (forestObs ((leavingState (k := 2) σ (fun _ => R) η C).forest
            (atomSite a))) (sp a) (sp (partner a)) := by
          rintro ⟨c, hc, -, hy⟩
          simp only [forestObs, List.mem_toFinset, List.mem_map] at hc
          obtain ⟨T', hT', rfl⟩ := hc
          exact hpa (State.Covers.leafSet_subset (valid_covers (k := 2) σ (fun _ => R) η _ rfl
            hC.1.1).2.2 hT' hy)
        rcases hpl.2 hTL with h | ⟨h, hh, hle⟩
        · exact absurd h WithTop.coe_ne_top
        · rw [WithTop.coe_inj.1 hh]; exact hle
      simp only [I]
      unfold clampPop
      rw [ite_eq_right hCu, ite_eq_right hCu, min_eq_right htop, min_eq_right hmC]
    rw [hpend0, zero_add, hpend1, add_comm]
    congr 1
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext C
    simp only [multi, mem_filter]
    tauto
  have hsum4 : ((∫ h in speciesHeight σ {sp 0}..m 0, ρ (mscBranchAt σ {sp 0} h) h) +
      ∫ h in speciesHeight σ {sp 1}..m 1, ρ (mscBranchAt σ {sp 1} h) h) +
      ((∫ h in speciesHeight σ {sp 2}..m 2, ρ (mscBranchAt σ {sp 2} h) h) +
      ∫ h in speciesHeight σ {sp 3}..m 3, ρ (mscBranchAt σ {sp 3} h) h) =
      ∑ a : Fin 4, ∫ h in speciesHeight σ {sp a}..m a, ρ (mscBranchAt σ {sp a} h) h := by
    rw [Fin.sum_univ_four]
    ring
  rw [hsum4]
  simp_rw [hatom]
  rw [sum_add_distrib, Fintype.sum_bijective (arrIdx x y z w) (arrIdx_bijective harr)
    (fun a => T.pend (arrIdx x y z w a)) T.pend (fun _ => rfl), sum_comm]
  congr 1
  refine sum_congr rfl fun C hC => ?_
  rw [← sum_filter]
  have hCc := (mem_filter.1 hC).1
  unfold clusterKill
  split_ifs with hCu
  · subst hCu
    rw [rootKill_eq_clamp sp σ hη (atomsIn sp univ) (ρ univ) (fun a _ => hm a)]
    rfl
  · rw [killSum_eq_clamp sp σ hη hCc hCu (A := atomsIn sp C) (fun a ha => (mem_filter.1 ha).2)
      (ρ C) (fun a _ => hm a)]
    rfl

end Caster.Hudson
