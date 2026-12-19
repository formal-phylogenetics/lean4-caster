module

public import Caster.Hudson.Sources

/-!
# The forest of one site along the steps of a population

Along the steps of a population, the forest of the site `j` changes only when two lineages carrying
`j` coalesce: then two of its trees join. Every other event keeps it up to order
(`State.forest_step`). So the number of its trees does not increase, and the forest is eventually
constant: `evObs r top j st ω` is the forest of `j` from the step at which it stops changing
(`evObs_eq`), and after a first step it is the eventual forest of the rest of the run
(`evObs_of_stepPop`).

`sum_events_forest`: over the events of a state, weighted by their rates, the forests of `j`
after them are the forest of `j` after the coalescence of each pair of its trees, once each, and
the unchanged forest with the rest of the total rate.

The sums over the pairs of lineages are adapted from `Wastral/Length/MSCTimes/Forest.lean` of
lean4-wastral (commit f3f51d3, Apache-2.0).
-/

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

open Finset MeasureTheory ProbabilityTheory Phylogenetics Wastral
open scoped ENNReal

namespace Caster.Hudson

variable {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}

/-! ### One step -/

/-- In a valid state, a recorded tree of `j` is the only tree of `j`. -/
theorem State.length_forest_of_found {s : State X k} (hs : s.Valid) {j : Fin k} {T : TimedTree X}
    (h : s.found j = some T) : s.forest j = [T] :=
  hudson_eq_singleton_of_complete (hs.forest j) (by rw [State.forest_eq, h]; simp)
    (hs.found j T h)

/-- **A step and the forest of `j`**: a settled event keeps the forest of `j` up to order, or it
joins two of its trees. -/
theorem State.forest_step {s : State X k} (hs : s.Valid) {e : Event} (he : s.IsEvent e) (t : ℝ)
    (j : Fin k) :
    (((s.apply e t).settle.forest j).length = (s.forest j).length ∧
        forestObs ((s.apply e t).settle.forest j) = forestObs (s.forest j)) ∨
      (((s.apply e t).settle.forest j).length + 1 = (s.forest j).length ∧
        2 ≤ (s.forest j).length) := by
  have hv : ValidForest ((s.apply e t).forest j) :=
    ((lineageTaxa_forest_apply he t j).nodup_iff).2 (hs.forest j)
  rw [forest_settle hv]
  have hperm : ((s.apply e t).forest j).Perm (s.forest j) →
      (((s.apply e t).forest j).length = (s.forest j).length ∧
        forestObs ((s.apply e t).forest j) = forestObs (s.forest j)) :=
    fun h => ⟨h.length_eq, forestObs_perm h⟩
  rcases e with ⟨a, b⟩ | ⟨a, b⟩
  · obtain ⟨hab, hb⟩ := he
    show (((s.coalesce a b t).forest j).length = _ ∧ _) ∨
      (((s.coalesce a b t).forest j).length + 1 = _ ∧ _)
    by_cases hn : s.lins[a].siteTree j = none ∨ s.lins[b].siteTree j = none
    · exact Or.inl (hperm (perm_forest_coalesce_of_none hab hb t hn))
    · right
      push Not at hn
      obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 hn.1
      obtain ⟨v, hv'⟩ := Option.ne_none_iff_exists'.1 hn.2
      have h1 := (perm_forest_coalesce hab hb t j).length_eq
      have h2 := (perm_forest_lins hab hb j).length_eq
      rw [hu, hv'] at h1 h2
      simp only [TimedTree.joinOpt, Option.toList_some, List.length_append, List.length_cons,
        List.length_nil] at h1 h2
      constructor <;> omega
  · exact Or.inl (hperm (perm_forest_recombine he b j))

/-! ### The eventual forest -/

/-- A sequence of naturals attains its least value. -/
theorem hudson_exists_min (f : ℕ → ℕ) : ∃ n, ∀ m, f n ≤ f m := by
  classical
  have h : ∃ v, ∃ n, f n = v := ⟨f 0, 0, rfl⟩
  obtain ⟨n, hn⟩ := Nat.find_spec h
  exact ⟨n, fun m => hn ▸ Nat.find_min' h ⟨m, rfl⟩⟩

open Classical in
/-- The step at which the number of trees of `j` is least. -/
def evIdx (r : ℕ → ℝ) (top : WithTop ℝ) (j : Fin k) (st : State X k × ℝ) (ω : ℕ → ℝ × ℝ) : ℕ :=
  Nat.find (hudson_exists_min fun n => ((runPop r top n st ω).1.forest j).length)

/-- **The eventual forest of the site `j`** in a population: its forest from the step at which it
stops changing. -/
def evObs (r : ℕ → ℝ) (top : WithTop ℝ) (j : Fin k) (st : State X k × ℝ) (ω : ℕ → ℝ × ℝ) :
    ForestObs X :=
  forestObs ((runPop r top (evIdx r top j st ω) st ω).1.forest j)

/-- At `evIdx` the number of trees of `j` is least. -/
private theorem evIdx_spec (r : ℕ → ℝ) (top : WithTop ℝ) (j : Fin k) (st : State X k × ℝ)
    (ω : ℕ → ℝ × ℝ) (m : ℕ) :
    ((runPop r top (evIdx r top j st ω) st ω).1.forest j).length ≤
      ((runPop r top m st ω).1.forest j).length := by
  classical
  exact Nat.find_spec (hudson_exists_min fun n => ((runPop r top n st ω).1.forest j).length) m

/-- Along a run from a valid state, each step keeps the forest of `j` or joins two of its trees. -/
theorem runPop_forest_step (r : ℕ → ℝ) (top : WithTop ℝ) (j : Fin k) :
    ∀ (n : ℕ) (st : State X k × ℝ) (ω : ℕ → ℝ × ℝ), st.1.Valid →
      ((((runPop r top (n + 1) st ω).1.forest j).length =
          ((runPop r top n st ω).1.forest j).length ∧
        forestObs ((runPop r top (n + 1) st ω).1.forest j) =
          forestObs ((runPop r top n st ω).1.forest j)) ∨
      (((runPop r top (n + 1) st ω).1.forest j).length + 1 =
          ((runPop r top n st ω).1.forest j).length ∧
        2 ≤ ((runPop r top n st ω).1.forest j).length))
  | 0, st, ω, hst => by
    simp only [runPop]
    split
    · rename_i st' hst'
      obtain ⟨e, he, he'⟩ := exists_of_stepPop_eq_some hst'
      rw [he']
      exact State.forest_step hst he _ j
    · exact Or.inl ⟨rfl, rfl⟩
  | n + 1, st, ω, hst => by
    rw [runPop, runPop]
    split
    · rename_i st' hst'
      obtain ⟨e, he, he'⟩ := exists_of_stepPop_eq_some hst'
      exact runPop_forest_step r top j n st' _ (he' ▸ hst.apply_settle he _)
    · exact Or.inl ⟨rfl, rfl⟩

/-- Along a run from a valid state, the number of trees of `j` does not increase, and while it
does not change neither does the forest. -/
private theorem runPop_forest_mono (r : ℕ → ℝ) (top : WithTop ℝ) (j : Fin k) {st : State X k × ℝ}
    (hst : st.1.Valid) (ω : ℕ → ℝ × ℝ) (n : ℕ) :
    ∀ d, ((runPop r top (n + d) st ω).1.forest j).length ≤
        ((runPop r top n st ω).1.forest j).length ∧
      (((runPop r top (n + d) st ω).1.forest j).length =
          ((runPop r top n st ω).1.forest j).length →
        forestObs ((runPop r top (n + d) st ω).1.forest j) =
          forestObs ((runPop r top n st ω).1.forest j))
  | 0 => ⟨le_rfl, fun _ => rfl⟩
  | d + 1 => by
    obtain ⟨ih1, ih2⟩ := runPop_forest_mono r top j hst ω n d
    rcases runPop_forest_step r top j (n + d) st ω hst with h | h
    · rw [← add_assoc] at *
      refine ⟨h.1 ▸ ih1, fun he => ?_⟩
      rw [h.2]
      exact ih2 (h.1 ▸ he)
    · rw [← add_assoc]
      refine ⟨by omega, fun he => by omega⟩

/-- **The eventual forest** is the forest of `j` at every step from `evIdx` on. -/
theorem evObs_eq (r : ℕ → ℝ) (top : WithTop ℝ) (j : Fin k) {st : State X k × ℝ}
    (hst : st.1.Valid) (ω : ℕ → ℝ × ℝ) {n : ℕ} (hn : evIdx r top j st ω ≤ n) :
    forestObs ((runPop r top n st ω).1.forest j) = evObs r top j st ω := by
  set N := evIdx r top j st ω with hN
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h := runPop_forest_mono r top j hst ω N d
  exact h.2 (le_antisymm h.1 (evIdx_spec r top j st ω _))

/-- After a first step, the eventual forest is the eventual forest of the rest of the run. -/
theorem evObs_of_stepPop (r : ℕ → ℝ) (top : WithTop ℝ) (j : Fin k) {st st' : State X k × ℝ}
    (hst : st.1.Valid) {ω : ℕ → ℝ × ℝ} (h : stepPop r top (ω 0) st = some st') :
    evObs r top j st ω = evObs r top j st' (fun m => ω (m + 1)) := by
  obtain ⟨e, he, he'⟩ := exists_of_stepPop_eq_some h
  have hst' : st'.1.Valid := he' ▸ hst.apply_settle he _
  have hrun : ∀ n, runPop r top (n + 1) st ω = runPop r top n st' fun m => ω (m + 1) := by
    intro n
    rw [runPop, h]
  set n := evIdx r top j st ω + evIdx r top j st' (fun m => ω (m + 1))
  rw [← evObs_eq r top j hst ω (n := n + 1) (by omega), hrun,
    evObs_eq r top j hst' _ (by omega)]

/-- When the lineages leave the population at once, the eventual forest is the forest of the
state. -/
theorem evObs_of_stepPop_none (r : ℕ → ℝ) (top : WithTop ℝ) (j : Fin k) {st : State X k × ℝ}
    {ω : ℕ → ℝ × ℝ} (h : stepPop r top (ω 0) st = none) :
    evObs r top j st ω = forestObs (st.1.forest j) := by
  have hrun : ∀ n, runPop r top n st ω = st := by
    intro n
    cases n with
    | zero => rfl
    | succ n => rw [runPop, h]
  rw [evObs, hrun]

/-- With at most one tree of `j`, the eventual forest is the forest of the state. -/
theorem evObs_of_length_le_one (r : ℕ → ℝ) (top : WithTop ℝ) (j : Fin k)
    {st : State X k × ℝ} (hst : st.1.Valid) (h1 : (st.1.forest j).length ≤ 1)
    (ω : ℕ → ℝ × ℝ) : evObs r top j st ω = forestObs (st.1.forest j) := by
  have hall : ∀ d, ((runPop r top d st ω).1.forest j).length = (st.1.forest j).length ∧
      forestObs ((runPop r top d st ω).1.forest j) = forestObs (st.1.forest j) := by
    intro d
    induction d with
    | zero => exact ⟨rfl, rfl⟩
    | succ d ih =>
      rcases runPop_forest_step r top j d st ω hst with h | h
      · exact ⟨h.1.trans ih.1, h.2.trans ih.2⟩
      · omega
  rw [← evObs_eq r top j hst ω le_rfl]
  exact (hall _).2

/-! ### Sums over the events -/

/-- A sum over a list is a sum over its positions. -/
theorem hudson_sum_map_eq {α M : Type*} [AddCommMonoid M] (l : List α) (f : α → M) (d : α) :
    (l.map f).sum = ∑ q ∈ range l.length, f (l.getD q d) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons, Finset.sum_range_succ', add_comm]
    simp

/-- **The coalescing pair, seen on the site `j`**: a sum over the pairs of lineages of a function of
the forest of `j` after their coalescence is the sum over the pairs of trees of `j` of the forest
after these coalesce, plus `C(n, 2) - C(m, 2)` times the forest, `n` the number of lineages and `m`
the number of trees of `j`. -/
theorem hudson_sum_coalesce {s : State X k} (hs : s.Valid) {j : Fin k} (hf : s.found j = none)
    (t : ℝ) {M : Type*} [AddCommMonoid M] (G : ForestObs X → M) :
    ((lineagePairs s.lins.length).map fun p =>
        G (forestObs ((s.coalesce p.1 p.2 t).forest j))).sum =
      ∑ P ∈ (forestObs (s.forest j)).1.1.powersetCard 2,
          G ((forestObs (s.forest j)).merge P t) +
        (s.lins.length.choose 2 - (s.forest j).length.choose 2) • G (forestObs (s.forest j)) := by
  classical
  set i := s.lins.length with hi
  set o := forestObs (s.forest j) with ho
  let rl : ℕ → Option (TimedTree X) := fun a => s.lins[a]?.bind fun l => l.siteTree j
  let root : ℕ → Finset X := fun a => ((rl a).map fun T => T.tree.leafSet).getD ∅
  let MI : Finset ℕ := (range i).filter fun a => (rl a).isSome
  have hrl : ∀ a (ha : a < i), rl a = s.lins[a].siteTree j := by
    intro a ha
    simp only [rl, List.getElem?_eq_getElem ha, Option.bind_some]
  have hforest : s.forest j = s.lins.filterMap fun l => l.siteTree j := by
    rw [State.forest_eq, hf]
    simp
  -- two trees of `j` at distinct positions have disjoint taxa
  have hdisj : ∀ a b (hab : a < b) (hb : b < i) (u v : TimedTree X),
      s.lins[a].siteTree j = some u → s.lins[b].siteTree j = some v →
      Disjoint u.tree.leafSet v.tree.leafSet := by
    intro a b hab hb u v hu hv
    have h2 := State.perm_forest_lins hab hb j
    rw [hu, hv] at h2
    simp only [Option.toList_some, List.cons_append] at h2
    exact (disjoint_leafSet_of_validForest_cons ((hs.forest j).perm h2)
      List.mem_cons_self).symm
  let f : Finset ℕ → M := fun P => if P ⊆ MI then G (o.merge (P.image root) t) else G o
  have hpair : ∀ a b, a < b → b < i →
      G (forestObs ((s.coalesce a b t).forest j)) = f {a, b} := by
    intro a b hab hb
    simp only [f]
    by_cases hm : (rl a).isSome ∧ (rl b).isSome
    · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hm.1
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hm.2
      have hsub : ({a, b} : Finset ℕ) ⊆ MI := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [MI, Finset.mem_filter, Finset.mem_range]
        rcases hx with rfl | rfl
        · exact ⟨by omega, hm.1⟩
        · exact ⟨hb, hm.2⟩
      rw [ite_eq_left hsub]
      rw [hrl a (by omega)] at hu
      rw [hrl b hb] at hv
      set R := (((s.lins.eraseIdx b).eraseIdx a).filterMap fun l => l.siteTree j) ++
        (s.found j).toList
      have h1 : ((s.coalesce a b t).forest j).Perm (R ++ [u.join v t]) := by
        have := State.perm_forest_coalesce hab hb t j
        rw [hu, hv] at this
        simpa [TimedTree.joinOpt, R, List.append_assoc] using this
      have h2 : (s.forest j).Perm (u :: v :: R) := by
        have := State.perm_forest_lins hab hb j
        rw [hu, hv] at this
        simp only [Option.toList_some, List.cons_append] at this
        exact this.trans (List.Perm.swap _ _ _)
      have hv2 : ValidForest (u :: v :: R) := (hs.forest j).perm h2
      rw [forestObs_perm h1, forestObs_append_join hv2, ← forestObs_perm h2]
      congr 2
      simp [root, Finset.image_insert, hrl a (by omega), hrl b hb, hu, hv]
    · have hnone : s.lins[a].siteTree j = none ∨ s.lins[b].siteTree j = none := by
        rw [← hrl a (by omega), ← hrl b hb]
        rw [not_and_or] at hm
        simpa using hm
      have hsub : ¬ ({a, b} : Finset ℕ) ⊆ MI := by
        intro h
        apply hm
        have ha := h (Finset.mem_insert_self a _)
        have hb := h (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
        simp only [MI, Finset.mem_filter] at ha hb
        exact ⟨ha.2, hb.2⟩
      rw [ite_eq_right hsub, forestObs_perm (State.perm_forest_coalesce_of_none hab hb t hnone)]
  have hL1 : ((lineagePairs i).map fun p =>
      G (forestObs ((s.coalesce p.1 p.2 t).forest j))).sum =
      ∑ P ∈ (range i).powersetCard 2, f P := by
    rw [hudson_sum_map_eq _ _ (0, 1), length_lineagePairs, ← sum_range_choose_pairAt]
    refine Finset.sum_congr rfl fun q hq => ?_
    have h := pairAt_lt (Finset.mem_range.1 hq)
    exact hpair _ _ h.1 h.2
  rw [hL1, ← Finset.sum_filter_add_sum_filter_not _ (· ⊆ MI)]
  have hfilt : ((range i).powersetCard 2).filter (· ⊆ MI) = MI.powersetCard 2 := by
    ext P
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨-, h2⟩, h⟩
      exact ⟨h, h2⟩
    · rintro ⟨h, h2⟩
      exact ⟨⟨h.trans (Finset.filter_subset _ _), h2⟩, h⟩
  have hroot : ∀ a ∈ MI, ∃ T, rl a = some T ∧ root a = T.tree.leafSet := by
    intro a ha
    simp only [MI, Finset.mem_filter] at ha
    obtain ⟨T, hT⟩ := Option.isSome_iff_exists.1 ha.2
    exact ⟨T, hT, by simp [root, hT]⟩
  have himage : MI.image root = o.1.1 := by
    ext C
    simp only [Finset.mem_image, o, forestObs, List.mem_toFinset, List.mem_map, hforest,
      List.mem_filterMap]
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨T, hT, hr⟩ := hroot a ha
      have ha' : a < i := Finset.mem_range.1 (Finset.mem_filter.1 ha).1
      exact ⟨T, ⟨s.lins[a], List.getElem_mem _, (hrl a ha').symm.trans hT⟩, hr.symm⟩
    · rintro ⟨T, ⟨l, hl, hT⟩, rfl⟩
      obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hl
      have hT' : rl a = some T := (hrl a ha).trans hT
      refine ⟨a, ?_, by simp [root, hT']⟩
      simp only [MI, Finset.mem_filter, Finset.mem_range]
      exact ⟨ha, by simp [hT']⟩
  have hinj : Set.InjOn root MI := by
    intro a ha b hb e
    by_contra hab
    obtain ⟨A, hA, hrA⟩ := hroot a ha
    obtain ⟨B, hB, hrB⟩ := hroot b hb
    have ha' : a < i := Finset.mem_range.1 (Finset.mem_filter.1 ha).1
    have hb' : b < i := Finset.mem_range.1 (Finset.mem_filter.1 hb).1
    rw [hrl a ha'] at hA
    rw [hrl b hb'] at hB
    have hAB : A.tree.leafSet = B.tree.leafSet := by rw [← hrA, ← hrB]; exact e
    obtain ⟨y, hy⟩ := GeneTree.leafSet_nonempty A.tree
    rcases lt_or_gt_of_ne hab with h | h
    · exact Finset.disjoint_left.1 (hdisj a b h hb' A B hA hB) hy (hAB ▸ hy)
    · exact Finset.disjoint_left.1 (hdisj b a h ha' B A hB hA) (hAB ▸ hy) hy
  have hcard : MI.card = (s.forest j).length := by
    rw [← Finset.card_image_of_injOn hinj, himage, ho, card_forestObs_roots (hs.forest j)]
  rw [hfilt]
  congr 1
  · refine Finset.sum_nbij' (fun P => P.image root) (fun Q => MI.filter fun a => root a ∈ Q)
      ?_ ?_ ?_ ?_ ?_
    · intro P hP
      rw [Finset.mem_powersetCard] at hP ⊢
      refine ⟨?_, ?_⟩
      · rw [← himage]
        exact Finset.image_subset_image hP.1
      · rw [Finset.card_image_of_injOn (hinj.mono hP.1), hP.2]
    · intro Q hQ
      rw [Finset.mem_powersetCard] at hQ ⊢
      refine ⟨Finset.filter_subset _ _, ?_⟩
      rw [← hQ.2, ← Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))]
      congr 1
      ext C
      simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨a, ⟨-, h⟩, rfl⟩
        exact h
      · intro hC
        have : C ∈ MI.image root := himage ▸ hQ.1 hC
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 this
        exact ⟨a, ⟨ha, hC⟩, rfl⟩
    · intro P hP
      rw [Finset.mem_powersetCard] at hP
      ext a
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨ha, b, hb, e⟩
        rwa [← hinj ha (hP.1 hb) e.symm] at hb
      · intro ha
        exact ⟨hP.1 ha, a, ha, rfl⟩
    · intro Q hQ
      rw [Finset.mem_powersetCard] at hQ
      ext C
      simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨a, ⟨-, h⟩, rfl⟩
        exact h
      · intro hC
        have : C ∈ MI.image root := himage ▸ hQ.1 hC
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 this
        exact ⟨a, ⟨ha, hC⟩, rfl⟩
    · intro P hP
      rw [Finset.mem_powersetCard] at hP
      simp only [f, ite_eq_left hP.1]
  · rw [Finset.sum_congr rfl fun P hP => (show f P = G o from by
      simp only [f, ite_eq_right (Finset.mem_filter.1 hP).2]), Finset.sum_const]
    congr 1
    rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hfilt,
      Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_range, hcard]

/-- The recombinations of a state, with their rates. -/
def recombEvents (r : ℕ → ℝ) (s : State X k) : List (Event × ℝ) :=
  s.lins.zipIdx.flatMap fun la => la.1.breaks.map fun b => (Sum.inr (la.2, b), r b)

theorem events_eq_append (r : ℕ → ℝ) (s : State X k) :
    events r s = (lineagePairs s.lins.length).map (fun p => (Sum.inl p, 1)) ++ recombEvents r s :=
  rfl

/-- The total rate: `C(n, 2)` for the pairs of the `n` lineages, and the recombinations. -/
theorem rate_eq_add (r : ℕ → ℝ) (s : State X k) :
    rate r s = (s.lins.length.choose 2 : ℕ) + ((recombEvents r s).map Prod.snd).sum := by
  rw [rate, events_eq_append, List.map_append, List.sum_append, List.map_map]
  congr 1
  have : (Prod.snd ∘ fun p : ℕ × ℕ => ((Sum.inl p : Event), (1 : ℝ))) = fun _ => (1 : ℝ) := rfl
  rw [this, List.map_const', List.sum_replicate, length_lineagePairs, nsmul_eq_mul, mul_one]

theorem mem_recombEvents {r : ℕ → ℝ} {s : State X k} {p : Event × ℝ}
    (hp : p ∈ recombEvents r s) :
    ∃ a b, p = (Sum.inr (a, b), r b) ∧ a < s.lins.length := by
  simp only [recombEvents, List.mem_flatMap, List.mem_map] at hp
  obtain ⟨⟨l, a⟩, hla, b, -, rfl⟩ := hp
  exact ⟨a, b, rfl, (List.mem_zipIdx hla).2.1.trans_eq (by simp)⟩

theorem recombEvents_nonneg {r : ℕ → ℝ} (hr : ∀ b, 0 ≤ r b) {s : State X k} :
    ∀ p ∈ recombEvents r s, 0 ≤ p.2 := by
  intro p hp
  obtain ⟨a, b, rfl, -⟩ := mem_recombEvents hp
  exact hr b

theorem events_nonneg {r : ℕ → ℝ} (hr : ∀ b, 0 ≤ r b) {s : State X k} :
    ∀ p ∈ events r s, 0 ≤ p.2 := by
  intro p hp
  rw [events_eq_append, List.mem_append] at hp
  rcases hp with hp | hp
  · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hp
    exact zero_le_one
  · exact recombEvents_nonneg hr p hp

/-- A sum of nonnegative numbers, in `ℝ≥0∞`. -/
theorem hudson_ofReal_list_sum {α : Type*} (l : List (α × ℝ)) (hl : ∀ p ∈ l, 0 ≤ p.2) :
    (l.map fun p => ENNReal.ofReal p.2).sum = ENNReal.ofReal (l.map Prod.snd).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have h0 := hl p List.mem_cons_self
    have hl' : ∀ q ∈ l, 0 ≤ q.2 := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    have h1 : 0 ≤ (l.map Prod.snd).sum := List.sum_nonneg fun x hx => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
      exact hl' q hq
    rw [List.map_cons, List.sum_cons, ih hl', List.map_cons, List.sum_cons,
      ENNReal.ofReal_add h0 h1]

theorem recomb_sum_nonneg {r : ℕ → ℝ} (hr : ∀ b, 0 ≤ r b) (s : State X k) :
    0 ≤ ((recombEvents r s).map Prod.snd).sum :=
  List.sum_nonneg fun x hx => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
    exact recombEvents_nonneg hr q hq

/-- The total rate is at least the rate of the coalescences. -/
theorem choose_le_rate {r : ℕ → ℝ} (hr : ∀ b, 0 ≤ r b) (s : State X k) :
    ((s.lins.length.choose 2 : ℕ) : ℝ) ≤ rate r s := by
  rw [rate_eq_add]
  linarith [recomb_sum_nonneg hr s]

/-- With no recorded tree of `j`, there are at most as many trees of `j` as lineages. -/
theorem State.length_forest_le {s : State X k} {j : Fin k} (hf : s.found j = none) :
    (s.forest j).length ≤ s.lins.length := by
  rw [State.forest_eq, hf]
  simpa using List.length_filterMap_le _ _

/-- **The events seen on the site `j`**: over the events of a state, weighted by their rates, the
forests of `j` after them are the forests after the coalescence of each pair of trees of `j`, once
each, and the unchanged forest with the rest of the total rate. -/
theorem sum_events_forest {r : ℕ → ℝ} (hr : ∀ b, 0 ≤ r b) {s : State X k} (hs : s.Valid)
    {j : Fin k} (hf : s.found j = none) (t : ℝ) (G : ForestObs X → ℝ≥0∞) :
    ((events r s).map fun p => ENNReal.ofReal p.2 *
        G (forestObs (((s.apply p.1 t).settle).forest j))).sum =
      ∑ P ∈ (forestObs (s.forest j)).1.1.powersetCard 2,
          G ((forestObs (s.forest j)).merge P t) +
        ENNReal.ofReal (rate r s - ((s.forest j).length.choose 2 : ℕ)) *
          G (forestObs (s.forest j)) := by
  have hset : ∀ e, s.IsEvent e → ((s.apply e t).settle).forest j = (s.apply e t).forest j :=
    fun e he => State.forest_settle (((State.lineageTaxa_forest_apply he t j).nodup_iff).2
      (hs.forest j))
  rw [events_eq_append, List.map_append, List.sum_append, List.map_map]
  have hA : ((lineagePairs s.lins.length).map ((fun p : Event × ℝ => ENNReal.ofReal p.2 *
      G (forestObs (((s.apply p.1 t).settle).forest j))) ∘ fun p => (Sum.inl p, 1))) =
      (lineagePairs s.lins.length).map fun p =>
        G (forestObs ((s.coalesce p.1 p.2 t).forest j)) := by
    refine List.map_congr_left fun p hp => ?_
    have he : s.IsEvent (Sum.inl p) := mem_lineagePairs hp
    simp only [Function.comp_apply, ENNReal.ofReal_one, one_mul, hset _ he]
    rfl
  have hB : ((recombEvents r s).map fun p => ENNReal.ofReal p.2 *
      G (forestObs (((s.apply p.1 t).settle).forest j))) =
      (recombEvents r s).map fun p => ENNReal.ofReal p.2 * G (forestObs (s.forest j)) := by
    refine List.map_congr_left fun p hp => ?_
    obtain ⟨a, b, rfl, ha⟩ := mem_recombEvents hp
    have he : s.IsEvent (Sum.inr (a, b)) := ha
    simp only
    rw [hset _ he]
    exact congrArg _ (congrArg G (forestObs_perm (State.perm_forest_recombine ha b j)))
  rw [hA, hB, hudson_sum_coalesce hs hf t G, List.sum_map_mul_right,
    hudson_ofReal_list_sum _ (recombEvents_nonneg hr), add_assoc, nsmul_eq_mul, ← add_mul]
  congr 2
  have hm := Nat.choose_le_choose 2 (State.length_forest_le hf)
  rw [rate_eq_add, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_add (by positivity)
    (recomb_sum_nonneg hr s), Nat.cast_sub hm]
  congr 1
  ring

/-- Over the events of a state, the rates of those that keep the forest of `j` add up to the total
rate minus the rate of the coalescences of its trees. -/
theorem sum_events_keep {r : ℕ → ℝ} (hr : ∀ b, 0 ≤ r b) {s : State X k} (hs : s.Valid)
    {j : Fin k} (hf : s.found j = none) (t : ℝ) :
    ((events r s).map fun p => ENNReal.ofReal p.2 *
        (if forestObs (((s.apply p.1 t).settle).forest j) = forestObs (s.forest j) then 1
          else 0)).sum =
      ENNReal.ofReal (rate r s - ((s.forest j).length.choose 2 : ℕ)) := by
  have h := sum_events_forest hr hs hf t (fun o => if o = forestObs (s.forest j) then 1 else 0)
  simp only at h
  rw [h, Finset.sum_eq_zero, zero_add, ite_eq_left trivial, mul_one]
  intro P hP
  rw [ite_eq_right]
  intro e
  have hR : ForestObs.Realizable (forestObs (s.forest j)) := ⟨_, hs.forest j, rfl⟩
  have := hR.card_merge hP t
  rw [e] at this
  omega

end Caster.Hudson
