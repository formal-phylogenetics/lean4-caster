module

public import Caster.Hudson.PairUnitHudson
public import Caster.Hudson.PairUnit.StepApprox
public import Caster.Hudson.PairUnit.Limit

/-!
# Premise 3 for pair units with any rate field

For a pair unit (`supp:hudson`) on a quartet `e` of the species tree `σ`, with any rate field `ρ`
whose rates are nonnegative, measurable and locally integrable on each branch:

* `QuartetShape σ e bal`: the rooted shape of the quartet, the caterpillar with the cherry
  `e 0, e 1` then `e 2` (`bal = false`) or the balanced tree with the cherries `e 0, e 1` and
  `e 2, e 3` (`bal = true`).
* `quartetRates σ ρ e bal`: the `RateTree` read off `ρ`: the SU lengths of the pendant branches, the
  CU lengths of `pop1` and `pop2`, and the rates along the lineage of `e 0` above the cherry, of
  `e 2` above the second node, and of `e 0` above the root of the quartet.
* `stepField σ ρ e bal n`: `ρ` with the rates along these three lineages replaced by their means
  over the cells of `stepTree`; `quartetFit_stepField`: the quartet fits
  `stepTree (quartetRates σ ρ e bal) n` under it.
* `tendsto_profileDist_stepField`: for every profile, the SU distances under the step fields
  converge to those under `ρ`.
* `premise3_hudson`: premise 3 for the pair unit, with the margin
  `8 p² genBound (quartetRates σ ρ e bal) λ` (`premise3_limit`), which is positive when the rates
  are (`genBound_quartetRates_pos`).

## The argument

Along a lineage of a gene tree, the branch of `σ` is that of the lineage of `e 0` exactly above the
height of the most recent common ancestor of the lineage and `e 0` (`mscBranchAt_eq_iff`), and
likewise for `e 2`. So the rate of the step field along a lineage differs from that of `ρ` on at
most three intervals, on each of which its integral is the integrated rate of a `cellSegs`; these
converge to the integrated rates of `ρ` (`tendsto_segKap_stepPop`, `tendsto_segKap_stepRoot`).
-/

@[expose] public noncomputable section

open Finset MeasureTheory Set Filter Topology Phylogenetics Wastral
open Caster.Hudson.PairUnit

namespace Caster.Hudson.PairUnit

/-! ### Integrals over intervals -/

theorem integral_indicator_Ioc {G : ℝ → ℝ} (hG : ∀ a b, IntervalIntegrable G volume a b)
    {q d : ℝ} (hqd : q ≤ d) (a b : ℝ) :
    ∫ h in a..b, (Ioc q d).indicator G h = ∫ h in max q (min a d)..max q (min b d), G h := by
  have hI : ∀ a b, IntervalIntegrable ((Ioc q d).indicator G) volume a b := fun a b =>
    intervalIntegrable_iff.2 ((intervalIntegrable_iff.1 (hG a b)).indicator measurableSet_Ioc)
  have key : ∀ x, ∫ h in q..x, (Ioc q d).indicator G h = ∫ h in q..max q (min x d), G h := by
    intro x
    rcases le_total x q with hxq | hqx
    · rw [max_eq_left ((min_le_left x d).trans hxq), intervalIntegral.integral_same,
        intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun h hh => ?_)]
      · simp
      · rw [uIcc_of_ge hxq] at hh
        exact indicator_of_notMem (show h ∉ Ioc q d from fun hm => absurd hm.1 (not_lt.2 hh.2)) _
    · rcases le_total x d with hxd | hdx
      · rw [min_eq_left hxd, max_eq_right hqx]
        refine intervalIntegral.integral_congr_ae (ae_of_all _ fun h hh => ?_)
        rw [uIoc_of_le hqx] at hh
        exact indicator_of_mem (show h ∈ Ioc q d from ⟨hh.1, hh.2.trans hxd⟩) _
      · rw [min_eq_right hdx, max_eq_right hqd,
          ← intervalIntegral.integral_add_adjacent_intervals (hI q d) (hI d x)]
        have h1 : ∫ h in q..d, (Ioc q d).indicator G h = ∫ h in q..d, G h :=
          intervalIntegral.integral_congr_ae (ae_of_all _ fun h hh => by
            rw [uIoc_of_le hqd] at hh
            exact indicator_of_mem hh _)
        have h2 : ∫ h in d..x, (Ioc q d).indicator G h = 0 := by
          rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ))
            (ae_of_all _ fun h hh => ?_)]
          · simp
          · rw [uIoc_of_le hdx] at hh
            exact indicator_of_notMem (show h ∉ Ioc q d from fun hm => absurd hm.2 (not_le.2 hh.1)) _
        rw [h1, h2, add_zero]
  rw [← intervalIntegral.integral_interval_sub_left (hI q b) (hI q a), key, key,
    intervalIntegral.integral_interval_sub_left (hG _ _) (hG _ _)]

theorem integral_indicator_Ico {G : ℝ → ℝ} (hG : ∀ a b, IntervalIntegrable G volume a b)
    {q d : ℝ} (hqd : q ≤ d) (a b : ℝ) :
    ∫ h in a..b, (Ico q d).indicator G h = ∫ h in max q (min a d)..max q (min b d), G h := by
  rw [← integral_indicator_Ioc hG hqd]
  exact intervalIntegral.integral_congr_ae
    ((indicator_ae_eq_of_ae_eq_set Ico_ae_eq_Ioc).mono fun h hh _ => hh)

/-- **Integrals over an interval converge** when the integrals from its bottom do. -/
theorem tendsto_integral_indicator_Ico {g : ℕ → ℝ → ℝ}
    (hg : ∀ n a b, IntervalIntegrable (g n) volume a b) {q d : ℝ}
    (hc : ∀ x, q ≤ x → x ≤ d → Tendsto (fun n => ∫ h in q..x, g n h) atTop (𝓝 0)) (a b : ℝ) :
    Tendsto (fun n => ∫ h in a..b, (Ico q d).indicator (g n) h) atTop (𝓝 0) := by
  rcases le_or_gt q d with hqd | hdq
  · have hcl : ∀ x, q ≤ max q (min x d) ∧ max q (min x d) ≤ d := fun x =>
      ⟨le_max_left _ _, max_le hqd (min_le_right _ _)⟩
    have e : ∀ n, ∫ h in a..b, (Ico q d).indicator (g n) h =
        (∫ h in q..max q (min b d), g n h) - ∫ h in q..max q (min a d), g n h := fun n => by
      rw [integral_indicator_Ico (hg n) hqd,
        intervalIntegral.integral_interval_sub_left (hg n _ _) (hg n _ _)]
    rw [tendsto_congr e]
    simpa using (hc _ (hcl b).1 (hcl b).2).sub (hc _ (hcl a).1 (hcl a).2)
  · simp only [Ico_eq_empty_of_le hdq.le, indicator_empty, intervalIntegral.integral_zero]
    exact tendsto_const_nhds

/-- **Integrals over a half-line converge** when the integrals from its bottom do. -/
theorem tendsto_integral_indicator_Ici {g : ℕ → ℝ → ℝ}
    (hg : ∀ n a b, IntervalIntegrable (g n) volume a b) {q : ℝ}
    (hc : ∀ x, q ≤ x → Tendsto (fun n => ∫ h in q..x, g n h) atTop (𝓝 0)) (a b : ℝ) :
    Tendsto (fun n => ∫ h in a..b, (Ici q).indicator (g n) h) atTop (𝓝 0) := by
  have e : ∀ n, ∫ h in a..b, (Ici q).indicator (g n) h =
      ∫ h in a..b, (Ico q (a ⊔ b + 1)).indicator (g n) h := fun n =>
    intervalIntegral.integral_congr fun h hh => by
      have hh' : h ≤ a ⊔ b := hh.2
      by_cases hq : q ≤ h
      · rw [indicator_of_mem (show h ∈ Ici q from hq),
          indicator_of_mem (show h ∈ Ico q (a ⊔ b + 1) from ⟨hq, by linarith⟩)]
      · rw [indicator_of_notMem (show h ∉ Ici q from hq),
          indicator_of_notMem (show h ∉ Ico q (a ⊔ b + 1) from fun hm => hq hm.1)]
  rw [tendsto_congr e]
  exact tendsto_integral_indicator_Ico hg (fun x hx _ => hc x hx) a b

end Caster.Hudson.PairUnit

namespace Caster.Hudson

variable {X : Type} [Fintype X] [DecidableEq X]

/-! ### Branches of lineages -/

/-- If every cluster containing `S` contains `S'`, the node of `S'` is no higher than that of
`S`. -/
theorem speciesHeight_le_of_forall (σ : SpeciesTree X) {S S' : Finset X}
    (h : ∀ C ∈ σ.clusters, S ⊆ C → S' ⊆ C) : speciesHeight σ S' ≤ speciesHeight σ S := by
  unfold speciesHeight
  refine neg_le_neg (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_)
  · intro B hB
    rw [Finset.mem_filter] at hB ⊢
    exact ⟨hB.1, h B hB.1 hB.2.1, hB.2.2⟩
  · intro B hB _
    rw [Finset.mem_filter] at hB
    exact (σ.length_pos B hB.1 hB.2.2).le

theorem mem_of_laminar (σ : SpeciesTree X) {A C : Finset X} (hA : A ∈ σ.clusters)
    (hC : C ∈ σ.clusters) {u v w : X} (huA : u ∈ A) (hwA : w ∈ A) (hvA : v ∉ A) (huC : u ∈ C)
    (hvC : v ∈ C) : w ∈ C := by
  rcases σ.laminar C hC A hA with h | h | h
  · exact absurd (h hvC) hvA
  · exact h hwA
  · exact absurd huA (Finset.disjoint_left.1 h huC)

/-- A branch holding a taxon holds the lineage. -/
theorem mscBranchAt_of_mem (σ : SpeciesTree X) {C : Finset X} (hC : C.Nonempty) {h : ℝ} {y : X}
    (hy : y ∈ mscBranchAt σ C h) :
    mscBranchAt σ C h ∈ σ.clusters ∧ C ⊆ mscBranchAt σ C h ∧
      speciesHeight σ (mscBranchAt σ C h) ≤ h := by
  have hne : (σ.clusters.filter fun D => C ⊆ D ∧ speciesHeight σ D ≤ h).Nonempty := by
    by_contra hE
    rw [Finset.not_nonempty_iff_eq_empty] at hE
    simp [mscBranchAt, hE] at hy
  obtain ⟨B, hB⟩ := hne
  rw [Finset.mem_filter] at hB
  obtain ⟨h1, h2, h3, -⟩ := mscBranchAt_spec σ hC hB.1 hB.2.1 hB.2.2
  exact ⟨h1, h2, h3⟩

theorem mem_mscBranchAt_self (σ : SpeciesTree X) (x : X) {h : ℝ}
    (hh : speciesHeight σ {x} ≤ h) : x ∈ mscBranchAt σ {x} h :=
  (mscBranchAt_spec σ (Finset.singleton_nonempty x) (σ.singleton_mem x) Finset.Subset.rfl hh).2.1
    (Finset.mem_singleton_self x)

/-- **A lineage runs along that of `x`** exactly above the most recent common ancestor of both. -/
theorem mscBranchAt_eq_iff (σ : SpeciesTree X) {C : Finset X} (hC : C.Nonempty) (x : X)
    {h : ℝ} (hh : speciesHeight σ {x} ≤ h) :
    mscBranchAt σ C h = mscBranchAt σ {x} h ↔ speciesHeight σ (insert x C) ≤ h := by
  constructor
  · intro he
    have hx : x ∈ mscBranchAt σ C h := he ▸ mem_mscBranchAt_self σ x hh
    obtain ⟨-, hCD, hDh⟩ := mscBranchAt_of_mem σ hC hx
    exact (speciesHeight_mono σ (Finset.insert_subset hx hCD)).trans hDh
  · intro hle
    have hL := σ.isHierarchy.lca_mem (Finset.insert_nonempty x C)
    have hLh : speciesHeight σ (lca σ.clusters (insert x C)) ≤ h := by
      rwa [speciesHeight_lca]
    rw [← mscBranchAt_eq_of_subset σ hC (Finset.subset_insert x C) hL (subset_lca _ _) hLh,
      mscBranchAt_eq_of_subset σ (Finset.singleton_nonempty x)
        (Finset.singleton_subset_iff.2 (Finset.mem_insert_self x C)) hL (subset_lca _ _) hLh]

theorem speciesHeight_pair_le (σ : SpeciesTree X) {x y : X} {h : ℝ}
    (hx : speciesHeight σ {x} ≤ h) (he : mscBranchAt σ {y} h = mscBranchAt σ {x} h) :
    speciesHeight σ {x, y} ≤ h :=
  (mscBranchAt_eq_iff σ (Finset.singleton_nonempty y) x hx).1 he

/-! ### The shape of the quartet -/

/-- **The rooted shape of the quartet `e` in `σ`**: the cherry `e 0, e 1`, then `e 2`
(`bal = false`) or the cherry `e 2, e 3` (`bal = true`). -/
structure QuartetShape (σ : SpeciesTree X) (e : Fin 4 ↪ X) (bal : Bool) : Prop where
  cherry : ∃ C ∈ σ.clusters, e 0 ∈ C ∧ e 1 ∈ C ∧ e 2 ∉ C ∧ e 3 ∉ C
  second : if bal then ∃ C ∈ σ.clusters, e 2 ∈ C ∧ e 3 ∈ C ∧ e 0 ∉ C ∧ e 1 ∉ C
    else ∃ C ∈ σ.clusters, e 0 ∈ C ∧ e 1 ∈ C ∧ e 2 ∈ C ∧ e 3 ∉ C

theorem QuartetFit.shape {σ : SpeciesTree X} {ρ : MSCRateField X} {e : Fin 4 ↪ X}
    {T : PairTree} (hfit : QuartetFit σ ρ e T) : QuartetShape σ e T.balanced :=
  ⟨hfit.cherry, hfit.second⟩

/-- The quartet of shape `bal` with no rates, to read the heights of its nodes. -/
def shapeTree (bal : Bool) : PairTree := ⟨bal, 0, [], [], [], 0⟩

theorem leaf0_le_cherry (σ : SpeciesTree X) (e : Fin 4 ↪ X) :
    speciesHeight σ {e 0} ≤ cherryHeight σ e :=
  speciesHeight_mono σ (by simp)

theorem leaf1_le_cherry (σ : SpeciesTree X) (e : Fin 4 ↪ X) :
    speciesHeight σ {e 1} ≤ cherryHeight σ e :=
  speciesHeight_mono σ (by simp)

theorem leaf2_le_second (σ : SpeciesTree X) (e : Fin 4 ↪ X) (bal : Bool) :
    speciesHeight σ {e 2} ≤ secondHeight σ e (shapeTree bal) := by
  cases bal <;> exact speciesHeight_mono σ (by simp)

theorem leaf3_le_pend (σ : SpeciesTree X) (e : Fin 4 ↪ X) (bal : Bool) :
    speciesHeight σ {e 3} ≤ pendantTop σ e (shapeTree bal) 3 := by
  cases bal <;> exact speciesHeight_mono σ (by simp)

theorem second_le_root (σ : SpeciesTree X) (e : Fin 4 ↪ X) (bal : Bool) :
    secondHeight σ e (shapeTree bal) ≤ quartetRootHeight σ e := by
  cases bal <;> exact speciesHeight_mono σ
    (by intro x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)

theorem cherryTop_le_root (σ : SpeciesTree X) (e : Fin 4 ↪ X) (bal : Bool) :
    cherryTop σ e (shapeTree bal) ≤ quartetRootHeight σ e := by
  cases bal
  · exact speciesHeight_mono σ
      (by intro x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
  · exact le_rfl

section Shape

variable {σ : SpeciesTree X} {e : Fin 4 ↪ X} {bal : Bool} (hs : QuartetShape σ e bal)
include hs

theorem QuartetShape.c1_lt_top1 : cherryHeight σ e < cherryTop σ e (shapeTree bal) := by
  obtain ⟨A, hA, h0, h1, h2, -⟩ := hs.cherry
  cases bal
  · exact speciesHeight_lt σ (by intro x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto) hA
      (by simp [Finset.insert_subset_iff, h0, h1]) (fun h => h2 (h (by simp)))
  · exact speciesHeight_lt σ (by intro x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto) hA
      (by simp [Finset.insert_subset_iff, h0, h1]) (fun h => h2 (h (by simp)))

theorem QuartetShape.pend_le_root (s : Fin 4) :
    pendantTop σ e (shapeTree bal) s ≤ quartetRootHeight σ e := by
  have h1 := hs.c1_lt_top1.le.trans (cherryTop_le_root σ e bal)
  have h2 := second_le_root σ e bal
  unfold pendantTop
  split_ifs
  · exact h1
  · exact h2
  · exact le_rfl

theorem QuartetShape.top1_le_02 : cherryTop σ e (shapeTree bal) ≤ speciesHeight σ {e 0, e 2} := by
  obtain ⟨A, hA, h0, h1, h2, -⟩ := hs.cherry
  have hs2 := hs.second
  cases bal
  · refine speciesHeight_le_of_forall σ fun C hC hS => ?_
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hS ⊢
    exact ⟨hS.1, mem_of_laminar σ hA hC h0 h1 h2 hS.1 hS.2, hS.2⟩
  · obtain ⟨A2, hA2, g2, g3, g0, -⟩ := hs2
    refine speciesHeight_le_of_forall σ fun C hC hS => ?_
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hS ⊢
    exact ⟨hS.1, mem_of_laminar σ hA hC h0 h1 h2 hS.1 hS.2, hS.2,
      mem_of_laminar σ hA2 hC g2 g3 g0 hS.2 hS.1⟩

theorem QuartetShape.top1_le_12 : cherryTop σ e (shapeTree bal) ≤ speciesHeight σ {e 1, e 2} := by
  obtain ⟨A, hA, h0, h1, h2, -⟩ := hs.cherry
  have hs2 := hs.second
  cases bal
  · refine speciesHeight_le_of_forall σ fun C hC hS => ?_
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hS ⊢
    exact ⟨mem_of_laminar σ hA hC h1 h0 h2 hS.1 hS.2, hS.1, hS.2⟩
  · obtain ⟨A2, hA2, g2, g3, -, g1⟩ := hs2
    refine speciesHeight_le_of_forall σ fun C hC hS => ?_
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hS ⊢
    exact ⟨mem_of_laminar σ hA hC h1 h0 h2 hS.1 hS.2, hS.1, hS.2,
      mem_of_laminar σ hA2 hC g2 g3 g1 hS.2 hS.1⟩

theorem QuartetShape.root_le_30 : quartetRootHeight σ e ≤ speciesHeight σ {e 3, e 0} := by
  obtain ⟨A, hA, h0, h1, -, h3⟩ := hs.cherry
  have hs2 := hs.second
  cases bal
  · obtain ⟨A2, hA2, g0, -, g2, g3⟩ := hs2
    refine speciesHeight_le_of_forall σ fun C hC hS => ?_
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hS ⊢
    exact ⟨hS.2, mem_of_laminar σ hA hC h0 h1 h3 hS.2 hS.1,
      mem_of_laminar σ hA2 hC g0 g2 g3 hS.2 hS.1, hS.1⟩
  · obtain ⟨A2, hA2, g2, g3, g0, -⟩ := hs2
    refine speciesHeight_le_of_forall σ fun C hC hS => ?_
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hS ⊢
    exact ⟨hS.2, mem_of_laminar σ hA hC h0 h1 h3 hS.2 hS.1,
      mem_of_laminar σ hA2 hC g3 g2 g0 hS.1 hS.2, hS.1⟩

theorem QuartetShape.root_le_32 (hb : bal = false) :
    quartetRootHeight σ e ≤ speciesHeight σ {e 3, e 2} := by
  have hs2 := hs.second
  subst hb
  obtain ⟨A2, hA2, g0, g1, g2, g3⟩ := hs2
  refine speciesHeight_le_of_forall σ fun C hC hS => ?_
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hS ⊢
  exact ⟨mem_of_laminar σ hA2 hC g2 g0 g3 hS.2 hS.1, mem_of_laminar σ hA2 hC g2 g1 g3 hS.2 hS.1,
    hS.2, hS.1⟩

end Shape

/-! ### The rates of the quartet and the step fields -/

/-- The rate along the lineage of `x` at the height `h`. -/
def lineRate (σ : SpeciesTree X) (ρ : MSCRateField X) (x : X) (h : ℝ) : ℝ :=
  ρ (mscBranchAt σ {x} h) h

/-- **The quartet with any rates that `ρ` induces on `e`.** -/
def quartetRates (σ : SpeciesTree X) (ρ : MSCRateField X) (e : Fin 4 ↪ X) (bal : Bool) :
    RateTree where
  balanced := bal
  pend s := ∫ h in speciesHeight σ {e s}..pendantTop σ e (shapeTree bal) s, lineRate σ ρ (e s) h
  x1 := cherryTop σ e (shapeTree bal) - cherryHeight σ e
  x2 := quartetRootHeight σ e - secondHeight σ e (shapeTree bal)
  mu1 t := lineRate σ ρ (e 0) (cherryHeight σ e + t)
  mu2 t := lineRate σ ρ (e 2) (secondHeight σ e (shapeTree bal) + t)
  muR t := lineRate σ ρ (e 0) (quartetRootHeight σ e + t)

/-- **The step fields**: `ρ`, with the rates along the lineage of `e 0` from the cherry to the top
of `pop1`, along that of `e 2` in `pop2` and along that of `e 0` above the root of the quartet
replaced by the rates of `stepTree (quartetRates σ ρ e bal) n`. -/
def stepField (σ : SpeciesTree X) (ρ : MSCRateField X) (e : Fin 4 ↪ X) (bal : Bool) (n : ℕ) :
    MSCRateField X := fun D h =>
  if D = mscBranchAt σ {e 0} h ∧ cherryHeight σ e ≤ h ∧ h < cherryTop σ e (shapeTree bal) then
    segRateD 0 (stepTree (quartetRates σ ρ e bal) n).pop1 (h - cherryHeight σ e)
  else if D = mscBranchAt σ {e 2} h ∧ secondHeight σ e (shapeTree bal) ≤ h ∧
      h < quartetRootHeight σ e then
    segRateD 0 (stepTree (quartetRates σ ρ e bal) n).pop2 (h - secondHeight σ e (shapeTree bal))
  else if D = mscBranchAt σ {e 0} h ∧ quartetRootHeight σ e ≤ h then
    segRateD 0 (stepTree (quartetRates σ ρ e bal) n).rootSegs (h - quartetRootHeight σ e)
  else ρ D h

section Field

variable {σ : SpeciesTree X} {ρ : MSCRateField X} (hρ0 : ∀ D h, 0 ≤ ρ D h)
  (hρm : ∀ D, Measurable (ρ D)) (hρi : ∀ D a b, IntervalIntegrable (ρ D) volume a b)
  {e : Fin 4 ↪ X} {bal : Bool} (hs : QuartetShape σ e bal)

include hρm hρi in
theorem intervalIntegrable_lineRate (x : X) (a b : ℝ) :
    IntervalIntegrable (lineRate σ ρ x) volume a b :=
  intervalIntegrable_lineage σ hρm hρi x a b

include hρm hρi in
theorem intervalIntegrable_lineRate_add (x : X) (c a b : ℝ) :
    IntervalIntegrable (fun t => lineRate σ ρ x (c + t)) volume a b := by
  have := (intervalIntegrable_lineRate hρm hρi x (a + c) (b + c)).comp_add_left c
  simpa using this

include hρ0 hρm hρi hs in
theorem quartetRates_valid : (quartetRates σ ρ e bal).Valid where
  x1_nonneg := sub_nonneg.2 hs.c1_lt_top1.le
  x2_nonneg := sub_nonneg.2 (second_le_root σ e bal)
  nonneg1 _ := hρ0 _ _
  nonneg2 _ := hρ0 _ _
  nonnegR _ := hρ0 _ _
  int1 := intervalIntegrable_lineRate_add hρm hρi _ _
  int2 := intervalIntegrable_lineRate_add hρm hρi _ _
  intR := intervalIntegrable_lineRate_add hρm hρi _ _

theorem stepField_of_not {n : ℕ} {D : Finset X} {h : ℝ}
    (h1 : ¬ (D = mscBranchAt σ {e 0} h ∧ cherryHeight σ e ≤ h ∧
      h < cherryTop σ e (shapeTree bal)))
    (h2 : ¬ (D = mscBranchAt σ {e 2} h ∧ secondHeight σ e (shapeTree bal) ≤ h ∧
      h < quartetRootHeight σ e))
    (h3 : ¬ (D = mscBranchAt σ {e 0} h ∧ quartetRootHeight σ e ≤ h)) :
    stepField σ ρ e bal n D h = ρ D h := by
  simp only [stepField]
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]

include hρ0 hρm hρi hs in
theorem stepField_nonneg (n : ℕ) (D : Finset X) (h : ℝ) : 0 ≤ stepField σ ρ e bal n D h := by
  have hv := stepTree_valid (quartetRates_valid hρ0 hρm hρi hs) n
  simp only [stepField]
  split_ifs
  · exact segRateD_nonneg le_rfl hv.segs1 _
  · exact segRateD_nonneg le_rfl hv.segs2 _
  · exact segRateD_nonneg le_rfl hv.segsR _
  · exact hρ0 _ _

theorem measurableSet_branch_and (σ : SpeciesTree X) (x : X) (D : Finset X) {p : ℝ → Prop}
    (hp : MeasurableSet {h | p h}) :
    MeasurableSet {h : ℝ | D = mscBranchAt σ {x} h ∧ p h} := by
  have := (measurableSet_mscBranchAt_eq σ {x} D).inter hp
  convert this using 1
  ext h
  simp only [Set.mem_ofPred_eq, mem_inter_iff]
  exact ⟨fun h' => ⟨h'.1.symm, h'.2⟩, fun h' => ⟨h'.1.symm, h'.2⟩⟩

include hρm in
theorem measurable_stepField (n : ℕ) (D : Finset X) : Measurable (stepField σ ρ e bal n D) := by
  have hseg : ∀ (ss : List Seg) (c : ℝ), Measurable fun h => segRateD 0 ss (h - c) :=
    fun ss c => by
      exact (measurable_segRateD 0 ss).comp (measurable_id.sub_const c)
  refine Measurable.ite (measurableSet_branch_and σ _ D
    (measurableSet_Ici.inter measurableSet_Iio)) (hseg _ _) ?_
  refine Measurable.ite (measurableSet_branch_and σ _ D
    (measurableSet_Ici.inter measurableSet_Iio)) (hseg _ _) ?_
  exact Measurable.ite (measurableSet_branch_and σ _ D measurableSet_Ici) (hseg _ _) (hρm D)

include hρm hρi in
theorem intervalIntegrable_stepField (n : ℕ) (D : Finset X) (a b : ℝ) :
    IntervalIntegrable (stepField σ ρ e bal n D) volume a b := by
  set T := stepTree (quartetRates σ ρ e bal) n
  set M := (|(0 : ℝ)| + (T.pop1.map fun s => |s.2|).sum) +
    (|(0 : ℝ)| + (T.pop2.map fun s => |s.2|).sum) +
    (|(0 : ℝ)| + (T.rootSegs.map fun s => |s.2|).sum)
  have hb : ∀ ss : List Seg, 0 ≤ |(0 : ℝ)| + (ss.map fun s => |s.2|).sum := fun ss =>
    add_nonneg (abs_nonneg _) (List.sum_nonneg fun x hx => by
      obtain ⟨s, -, rfl⟩ := List.mem_map.1 hx
      exact abs_nonneg _)
  refine ((hρi D a b).norm.add (intervalIntegrable_const (c := M))).mono_fun'
    (measurable_stepField hρm n D).aestronglyMeasurable (ae_of_all _ fun h => ?_)
  have h1 := hb T.pop1
  have h2 := hb T.pop2
  have h3 := hb T.rootSegs
  show ‖stepField σ ρ e bal n D h‖ ≤ ‖ρ D h‖ + M
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  simp only [stepField]
  split_ifs
  · have := abs_segRateD_le 0 T.pop1 (h - cherryHeight σ e)
    linarith [abs_nonneg (ρ D h)]
  · have := abs_segRateD_le 0 T.pop2 (h - secondHeight σ e (shapeTree bal))
    linarith [abs_nonneg (ρ D h)]
  · have := abs_segRateD_le 0 T.rootSegs (h - quartetRootHeight σ e)
    linarith [abs_nonneg (ρ D h)]
  · linarith

include hs in
/-- Below the first node of the quartet above a leaf, the step fields are `ρ` along its lineage. -/
theorem stepField_pend (n : ℕ) (s : Fin 4) {h : ℝ} (h0 : speciesHeight σ {e s} ≤ h)
    (h1 : h < pendantTop σ e (shapeTree bal) s) :
    stepField σ ρ e bal n (mscBranchAt σ {e s} h) h = lineRate σ ρ (e s) h := by
  have hc := hs.c1_lt_top1
  have hroot := cherryTop_le_root σ e bal
  have hr := h1.trans_le (hs.pend_le_root s)
  have key : ∀ x : X,
      ¬ (mscBranchAt σ {x} h = mscBranchAt σ {e 0} h ∧ cherryHeight σ e ≤ h ∧
        h < cherryTop σ e (shapeTree bal)) →
      ¬ (mscBranchAt σ {x} h = mscBranchAt σ {e 2} h ∧ secondHeight σ e (shapeTree bal) ≤ h ∧
        h < quartetRootHeight σ e) →
      stepField σ ρ e bal n (mscBranchAt σ {x} h) h = lineRate σ ρ x h := fun x a b =>
    stepField_of_not a b (fun hh => absurd hh.2 (not_le.2 hr))
  fin_cases s
  · have h1' : h < cherryHeight σ e := by simpa [pendantTop] using h1
    refine key (e 0) (fun hh => absurd hh.2.1 (not_le.2 h1')) fun hh => ?_
    have := speciesHeight_pair_le σ (x := e 0) (y := e 2) h0 hh.1.symm
    linarith [hs.top1_le_02]
  · have h1' : h < cherryHeight σ e := by simpa [pendantTop] using h1
    refine key (e 1) (fun hh => absurd hh.2.1 (not_le.2 h1')) fun hh => ?_
    have := speciesHeight_pair_le σ (x := e 1) (y := e 2) h0 hh.1.symm
    linarith [hs.top1_le_12]
  · have h1' : h < secondHeight σ e (shapeTree bal) := by simpa [pendantTop] using h1
    refine key (e 2) (fun hh => ?_) (fun hh => absurd hh.2.1 (not_le.2 h1'))
    have := speciesHeight_pair_le σ (x := e 2) (y := e 0) h0 hh.1.symm
    rw [Finset.pair_comm] at this
    linarith [hs.top1_le_02, hh.2.2]
  · refine key (e 3) (fun hh => ?_) (fun hh => ?_)
    · have := speciesHeight_pair_le σ (x := e 3) (y := e 0) h0 hh.1.symm
      linarith [hs.root_le_30, hh.2.2]
    · cases bal
      · have := speciesHeight_pair_le σ (x := e 3) (y := e 2) h0 hh.1.symm
        linarith [hs.root_le_32 rfl, hh.2.2]
      · have h1' : h < secondHeight σ e (shapeTree true) := by
          simpa [pendantTop, shapeTree] using h1
        linarith [hh.2.1]

include hρ0 hρm hρi hs in
/-- **The quartet fits the approximating quartet under the step fields.** -/
theorem quartetFit_stepField (n : ℕ) :
    QuartetFit σ (stepField σ ρ e bal n) e (stepTree (quartetRates σ ρ e bal) n) where
  valid := stepTree_valid (quartetRates_valid hρ0 hρm hρi hs) n
  cherry := hs.cherry
  second := hs.second
  length1 := segLength_stepPop _ _ _
  rate1 h hh1 hh2 := by
    unfold stepField
    exact ite_eq_left ⟨rfl, hh1, hh2⟩
  length2 := segLength_stepPop _ _ _
  rate2 h hh1 hh2 := by
    have hn : ¬ (mscBranchAt σ {e 2} h = mscBranchAt σ {e 0} h ∧ cherryHeight σ e ≤ h ∧
        h < cherryTop σ e (shapeTree bal)) := by
      rintro ⟨he, -, ht⟩
      have := speciesHeight_pair_le σ ((leaf2_le_second σ e bal).trans hh1) he.symm
      rw [Finset.pair_comm] at this
      exact absurd (hs.top1_le_02.trans this) (not_le.2 ht)
    unfold stepField
    rw [ite_eq_right hn]
    exact ite_eq_left ⟨rfl, hh1, hh2⟩
  rateRoot h hh := by
    have hroot := cherryTop_le_root σ e bal
    have hn1 : ¬ (mscBranchAt σ {e 0} h = mscBranchAt σ {e 0} h ∧ cherryHeight σ e ≤ h ∧
        h < cherryTop σ e (shapeTree bal)) := fun h' => by
      linarith [h'.2.2]
    have hn2 : ¬ (mscBranchAt σ {e 0} h = mscBranchAt σ {e 2} h ∧
        secondHeight σ e (shapeTree bal) ≤ h ∧ h < quartetRootHeight σ e) := fun h' => by
      linarith [h'.2.2]
    unfold stepField
    rw [ite_eq_right hn1, ite_eq_right hn2]
    exact ite_eq_left ⟨rfl, hh⟩
  pend s := by
    have hle : speciesHeight σ {e s} ≤ pendantTop σ e (shapeTree bal) s := by
      fin_cases s
      · simpa [pendantTop, shapeTree] using leaf0_le_cherry σ e
      · simpa [pendantTop, shapeTree] using leaf1_le_cherry σ e
      · simpa [pendantTop, shapeTree] using leaf2_le_second σ e bal
      · exact leaf3_le_pend σ e bal
    show (∫ h in speciesHeight σ {e s}..pendantTop σ e (shapeTree bal) s, lineRate σ ρ (e s) h) =
      ∫ h in speciesHeight σ {e s}..pendantTop σ e (shapeTree bal) s,
        stepField σ ρ e bal n (mscBranchAt σ {e s} h) h
    rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun h hh =>
      (stepField_pend hs n s hh.1.le hh.2).symm

end Field

end Caster.Hudson
