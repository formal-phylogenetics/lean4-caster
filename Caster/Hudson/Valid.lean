module

public import Caster.Hudson.Model

/-!
# The forests of the sites along the coalescent with recombination

The forest of the site `j` in a state (`State.forest`) is the list of the trees of `j` of the
lineages carrying it, followed by the tree of `j` if it has found its most recent common ancestor.

* `State.Valid`: every lineage carries some site, the forest of every site has distinct taxa, and
  a recorded tree holds all the species. `State.Covers s A`: the forest of every site carries each
  species of `A` exactly once.
* Every event keeps the forests up to order, except the coalescence of two lineages carrying `j`,
  which joins their trees of `j` (`State.perm_forest_coalesce`,
  `State.perm_forest_coalesce_of_none`, `State.perm_forest_recombine`); settling the sites that
  find their MRCA keeps the forests (`State.forest_settle`). So the steps of a population keep
  states valid (`runPop_spec`), and the states of the populations of the species tree are valid
  and cover their clusters (`valid_covers`). The forest of a site entering a population is made of
  the forests leaving its children (`forest_enteringState`).
* `length_carriers_le`, `length_lins_le`: each site is carried by at most `|X|` lineages, so
  there are at most `k |X|` lineages.

The covering of the clusters (`preEntering_spec`) is adapted from
`Wastral/Length/MSCTimes/Lineages.lean` of lean4-wastral (commit f3f51d3, Apache-2.0).
-/

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

open Finset Phylogenetics Wastral

namespace Caster.Hudson

variable {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}

/-- A list is a permutation of its entries at `j` and at `i < j` followed by the rest. -/
theorem hudson_perm_eraseIdx_eraseIdx {α : Type*} {ls : List α} {i j : ℕ} (hij : i < j)
    (hj : j < ls.length) : ls.Perm (ls[j] :: ls[i] :: (ls.eraseIdx j).eraseIdx i) := by
  have h1 := List.getElem_cons_eraseIdx_perm hj
  have hi : i < (ls.eraseIdx j).length := by rw [List.length_eraseIdx_of_lt hj]; omega
  have h2 := List.getElem_cons_eraseIdx_perm hi
  rw [List.getElem_eraseIdx_of_lt hi hij] at h2
  exact h1.symm.trans (List.Perm.cons _ h2.symm)

/-- In a forest with distinct taxa, a tree holding all the species is the only tree. -/
theorem hudson_eq_singleton_of_complete {L : List (TimedTree X)} (hL : ValidForest L)
    {T : TimedTree X} (hT : T ∈ L) (hc : T.tree.leafSet = univ) : L = [T] := by
  classical
  have hp := List.perm_cons_erase hT
  have hv := hL.perm hp
  have hnil : L.erase T = [] := by
    refine List.eq_nil_iff_forall_not_mem.2 fun T' hT' => ?_
    have hd := disjoint_leafSet_of_validForest_cons hv hT'
    obtain ⟨x, hx⟩ := GeneTree.leafSet_nonempty T'.tree
    exact Finset.disjoint_left.1 hd (hc ▸ mem_univ x) hx
  rw [hnil] at hp
  exact List.perm_singleton.1 hp

namespace Lineage

/-- The tree of the site `j` if `l` carries it. -/
def siteTree (l : Lineage X k) (j : Fin k) : Option (TimedTree X) :=
  if j ∈ l.sites then some (l.tree j) else none

private theorem siteTree_coalesce (u v : Lineage X k) (t : ℝ) (j : Fin k) :
    (u.coalesce v t).siteTree j = TimedTree.joinOpt (u.siteTree j) (v.siteTree j) t := by
  unfold siteTree coalesce
  by_cases hu : j ∈ u.sites <;> by_cases hv : j ∈ v.sites <;> simp [hu, hv, TimedTree.joinOpt]

private theorem siteTree_left_append_right (l : Lineage X k) (b : ℕ) (j : Fin k) :
    ((l.left b).siteTree j).toList ++ ((l.right b).siteTree j).toList = (l.siteTree j).toList := by
  unfold siteTree left right
  by_cases hj : j ∈ l.sites <;> by_cases hb : (j : ℕ) ≤ b <;> simp [hj, hb]

private theorem siteTree_settle (l : Lineage X k) (j : Fin k) :
    l.settle.siteTree j = if l.Complete j then none else l.siteTree j := by
  unfold siteTree settle
  by_cases hj : j ∈ l.sites <;> by_cases hc : l.Complete j <;> simp [hj, hc]

end Lineage

/-- The taxa of a joined pair of optional trees. -/
private theorem hudson_toList_joinOpt (a b : Option (TimedTree X)) (t : ℝ) :
    (lineageTaxa (TimedTree.joinOpt a b t).toList).Perm (lineageTaxa (a.toList ++ b.toList)) := by
  rcases a with _ | a <;> rcases b with _ | b <;>
    simp [TimedTree.joinOpt, lineageTaxa, TimedTree.join, GeneTree.leaves]

namespace State

theorem forest_eq (s : State X k) (j : Fin k) :
    s.forest j = s.lins.filterMap (fun l => l.siteTree j) ++ (s.found j).toList := rfl

/-- The coalescence of the lineages at positions `a < b`. -/
theorem coalesce_eq {s : State X k} {a b : ℕ} (hab : a < b) (hb : b < s.lins.length) (t : ℝ) :
    s.coalesce a b t = ⟨(s.lins.eraseIdx b).eraseIdx a ++ [s.lins[a].coalesce s.lins[b] t],
      s.found⟩ := by
  unfold coalesce
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hb]

/-- The recombination of the lineage at position `a`. -/
theorem recombine_eq {s : State X k} {a : ℕ} (ha : a < s.lins.length) (b : ℕ) :
    s.recombine a b = ⟨s.lins.eraseIdx a ++ [s.lins[a].left b, s.lins[a].right b], s.found⟩ := by
  unfold recombine
  rw [List.getElem?_eq_getElem ha]

/-- The forest of the site `j` before the coalescence of the lineages at positions `a < b`: their
trees of `j`, then the rest. -/
theorem perm_forest_lins {s : State X k} {a b : ℕ} (hab : a < b) (hb : b < s.lins.length)
    (j : Fin k) :
    (s.forest j).Perm ((s.lins[b].siteTree j).toList ++ (s.lins[a].siteTree j).toList ++
      (((s.lins.eraseIdx b).eraseIdx a).filterMap (fun l => l.siteTree j) ++
        (s.found j).toList)) := by
  rw [forest_eq]
  have hp := (hudson_perm_eraseIdx_eraseIdx hab hb).filterMap (fun l : Lineage X k => l.siteTree j)
  refine (hp.append_right _).trans ?_
  rw [List.filterMap_cons, List.filterMap_cons]
  rcases s.lins[b].siteTree j with _ | v <;> rcases s.lins[a].siteTree j with _ | u <;> simp

/-- The forest of the site `j` after the coalescence of the lineages at positions `a < b`. -/
theorem perm_forest_coalesce {s : State X k} {a b : ℕ} (hab : a < b) (hb : b < s.lins.length)
    (t : ℝ) (j : Fin k) :
    ((s.coalesce a b t).forest j).Perm
      ((((s.lins.eraseIdx b).eraseIdx a).filterMap (fun l => l.siteTree j) ++
        (s.found j).toList) ++
        (TimedTree.joinOpt (s.lins[a].siteTree j) (s.lins[b].siteTree j) t).toList) := by
  rw [coalesce_eq hab hb, forest_eq]
  simp only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
    Lineage.siteTree_coalesce]
  rcases TimedTree.joinOpt (s.lins[a].siteTree j) (s.lins[b].siteTree j) t with _ | w
  · simp
  · simp only [Option.toList_some, List.append_assoc]
    exact List.Perm.append_left _ List.perm_append_comm

/-- A coalescence keeps the taxa of the forest of every site. -/
theorem lineageTaxa_forest_coalesce {s : State X k} {a b : ℕ} (hab : a < b)
    (hb : b < s.lins.length) (t : ℝ) (j : Fin k) :
    (lineageTaxa ((s.coalesce a b t).forest j)).Perm (lineageTaxa (s.forest j)) := by
  refine ((perm_forest_coalesce hab hb t j).flatMap_right _).trans ?_
  refine List.Perm.trans ?_ ((perm_forest_lins hab hb j).flatMap_right _).symm
  simp only [List.flatMap_append] at *
  have h := hudson_toList_joinOpt (s.lins[a].siteTree j) (s.lins[b].siteTree j) t
  simp only [lineageTaxa, List.flatMap_append] at h
  refine (List.perm_append_comm.trans (h.append_right _)).trans ?_
  rw [List.perm_iff_count]
  intro x
  simp only [List.count_append]
  omega

/-- A coalescence of two lineages not both carrying `j` keeps the forest of `j` up to order. -/
theorem perm_forest_coalesce_of_none {s : State X k} {a b : ℕ} (hab : a < b)
    (hb : b < s.lins.length) (t : ℝ) {j : Fin k}
    (h : s.lins[a].siteTree j = none ∨ s.lins[b].siteTree j = none) :
    ((s.coalesce a b t).forest j).Perm (s.forest j) := by
  refine (perm_forest_coalesce hab hb t j).trans ?_
  refine List.Perm.trans ?_ (perm_forest_lins hab hb j).symm
  rcases h with h | h
  · rw [h]
    rcases s.lins[b].siteTree j with _ | v
    · simp [TimedTree.joinOpt]
    · simp only [TimedTree.joinOpt, Option.toList_some, Option.toList_none]
      exact List.perm_append_comm
  · rw [h]
    rcases s.lins[a].siteTree j with _ | u
    · simp [TimedTree.joinOpt]
    · simp only [TimedTree.joinOpt, Option.toList_some, Option.toList_none]
      exact List.perm_append_comm

/-- The trees of a site of a list of lineages, the first lineage first. -/
private theorem hudson_filterMap_cons (l : Lineage X k) (L : List (Lineage X k)) (j : Fin k) :
    (l :: L).filterMap (fun l => l.siteTree j) =
      (l.siteTree j).toList ++ L.filterMap (fun l => l.siteTree j) := by
  rw [List.filterMap_cons]
  rcases l.siteTree j <;> rfl

/-- The recombination of a lineage keeps the forest of every site up to order. -/
theorem perm_forest_recombine {s : State X k} {a : ℕ} (ha : a < s.lins.length) (b : ℕ)
    (j : Fin k) : ((s.recombine a b).forest j).Perm (s.forest j) := by
  rw [recombine_eq ha, forest_eq, forest_eq]
  have hp := (List.getElem_cons_eraseIdx_perm ha).filterMap (fun l : Lineage X k => l.siteTree j)
  refine List.Perm.trans ?_ (hp.append_right _)
  rw [List.filterMap_append, hudson_filterMap_cons, hudson_filterMap_cons, List.filterMap_nil,
    List.append_nil, hudson_filterMap_cons]
  simp only [List.append_assoc]
  rw [← List.append_assoc ((s.lins[a].left b).siteTree j).toList,
    Lineage.siteTree_left_append_right, ← List.append_assoc, ← List.append_assoc]
  exact List.Perm.append_right _ List.perm_append_comm

/-- The filter of the lineages with some material does not change the trees of a site. -/
private theorem hudson_filterMap_filter (L : List (Lineage X k)) (j : Fin k) :
    ((L.map Lineage.settle).filter fun l => l.sites.Nonempty).filterMap (fun l => l.siteTree j) =
      L.filterMap fun l => l.settle.siteTree j := by
  induction L with
  | nil => rfl
  | cons l L ih =>
    simp only [List.map_cons, List.filter_cons, List.filterMap_cons]
    by_cases hl : l.settle.sites.Nonempty
    · simp only [hl, decide_true, ite_true, List.filterMap_cons, ih]
    · have : l.settle.siteTree j = none := by
        unfold Lineage.siteTree
        rw [ite_eq_right_iff]
        intro hj
        exact absurd ⟨j, hj⟩ hl
      simp only [hl, decide_false, Bool.false_eq_true, ite_false, ih, this]

/-- **Settling keeps the forests**: the tree of a site that finds its most recent common ancestor
moves from its lineage to the record. -/
theorem forest_settle {s : State X k} {j : Fin k} (h : ValidForest (s.forest j)) :
    s.settle.forest j = s.forest j := by
  rw [forest_eq, forest_eq]
  simp only [settle]
  rw [hudson_filterMap_filter]
  by_cases hc : ∃ l ∈ s.lins, j ∈ l.sites ∧ l.Complete j
  · obtain ⟨l₀, hl₀, hj₀, hc₀⟩ := hc
    have hmem : l₀.tree j ∈ s.forest j := by
      rw [forest_eq]
      refine List.mem_append_left _ (List.mem_filterMap.2 ⟨l₀, hl₀, ?_⟩)
      simp [Lineage.siteTree, hj₀]
    have hsing := hudson_eq_singleton_of_complete h hmem hc₀
    rw [forest_eq] at hsing
    -- every lineage carrying `j` carries the complete tree
    have hcar : ∀ l ∈ s.lins, j ∈ l.sites → l.tree j = l₀.tree j := by
      intro l hl hj
      have : l.tree j ∈ s.forest j := by
        rw [forest_eq]
        refine List.mem_append_left _ (List.mem_filterMap.2 ⟨l, hl, ?_⟩)
        simp [Lineage.siteTree, hj]
      rw [forest_eq, hsing] at this
      exact List.mem_singleton.1 this
    have hnone : s.lins.filterMap (fun l => l.settle.siteTree j) = [] := by
      refine List.filterMap_eq_nil_iff.2 fun l hl => ?_
      rw [Lineage.siteTree_settle]
      split_ifs with hlc
      · rfl
      · unfold Lineage.siteTree
        rw [ite_eq_right]
        intro hj
        exact hlc (by unfold Lineage.Complete; rw [hcar l hl hj]; exact hc₀)
    have hfind : ∃ l, s.lins.find? (fun l => decide (j ∈ l.sites ∧ l.Complete j)) = some l := by
      refine Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨l₀, hl₀, ?_⟩)
      simp [hj₀, hc₀]
    obtain ⟨l, hl⟩ := hfind
    have hlmem := List.mem_of_find?_eq_some hl
    have hlp := List.find?_some hl
    simp only [decide_eq_true_eq] at hlp
    rw [hnone, hl, hsing]
    simp [hcar l hlmem hlp.1]
  · push Not at hc
    have hsame : s.lins.filterMap (fun l => l.settle.siteTree j) =
        s.lins.filterMap (fun l => l.siteTree j) := by
      refine List.filterMap_congr rfl fun l hl => ?_
      rw [Lineage.siteTree_settle]
      split_ifs with hlc
      · unfold Lineage.siteTree
        rw [ite_eq_right fun hj => hc l hl hj hlc]
      · rfl
    have hfind : s.lins.find? (fun l => decide (j ∈ l.sites ∧ l.Complete j)) = none := by
      refine List.find?_eq_none.2 fun l hl => ?_
      simp only [decide_eq_true_eq, not_and]
      exact hc l hl
    rw [hsame, hfind]

/-- **A valid state**: every lineage carries some site, the forest of every site has distinct
taxa, and the recorded trees hold all the species. -/
structure Valid (s : State X k) : Prop where
  nonempty : ∀ l ∈ s.lins, l.sites.Nonempty
  forest : ∀ j, ValidForest (s.forest j)
  found : ∀ j T, s.found j = some T → T.tree.leafSet = univ

/-- The forest of every site of `s` carries each species of `A` exactly once. -/
def Covers (s : State X k) (A : Finset X) : Prop :=
  ∀ j, (lineageTaxa (s.forest j)).Perm A.toList

private theorem Covers.validForest {s : State X k} {A : Finset X} (h : s.Covers A) (j : Fin k) :
    ValidForest (s.forest j) :=
  (h j).nodup_iff.2 (nodup_toList A)

/-- `e` is an event of the state `s`: a coalescence of positions `a < b` of its lineages, or a
recombination of one of its lineages. -/
def IsEvent (s : State X k) : Event → Prop
  | .inl (a, b) => a < b ∧ b < s.lins.length
  | .inr (a, _) => a < s.lins.length

/-- An event keeps the taxa of the forest of every site. -/
theorem lineageTaxa_forest_apply {s : State X k} {e : Event} (he : s.IsEvent e) (t : ℝ)
    (j : Fin k) : (lineageTaxa ((s.apply e t).forest j)).Perm (lineageTaxa (s.forest j)) := by
  rcases e with ⟨a, b⟩ | ⟨a, b⟩
  · exact lineageTaxa_forest_coalesce he.1 he.2 t j
  · exact (perm_forest_recombine he b j).flatMap_right _

/-- An event keeps the recorded trees. -/
private theorem found_apply (s : State X k) (e : Event) (t : ℝ) :
    (s.apply e t).found = s.found := by
  rcases e with ⟨a, b⟩ | ⟨a, b⟩
  · show (s.coalesce a b t).found = _
    unfold coalesce
    split <;> rfl
  · show (s.recombine a b).found = _
    unfold recombine
    split <;> rfl

/-- **Settling gives a valid state** from forests with distinct taxa and recorded trees that hold
all the species. -/
private theorem valid_settle {s : State X k} (hf : ∀ j, ValidForest (s.forest j))
    (hc : ∀ j T, s.found j = some T → T.tree.leafSet = univ) : s.settle.Valid where
  nonempty l hl := by simpa using (List.mem_filter.1 hl).2
  forest j := by rw [forest_settle (hf j)]; exact hf j
  found j T hT := by
    simp only [settle] at hT
    split at hT
    · rename_i l hl
      have := List.find?_some hl
      simp only [decide_eq_true_eq] at this
      rw [← Option.some_inj.1 hT]
      exact this.2
    · exact hc j T hT

/-- An event followed by settling keeps a state valid. -/
theorem Valid.apply_settle {s : State X k} (hs : s.Valid) {e : Event} (he : s.IsEvent e)
    (t : ℝ) : ((s.apply e t).settle).Valid :=
  valid_settle (fun j => ((lineageTaxa_forest_apply he t j).nodup_iff).2 (hs.forest j))
    (fun j T hT => hs.found j T (by rwa [found_apply] at hT))

/-- An event followed by settling keeps the species that the forests carry. -/
theorem Covers.apply_settle {s : State X k} {A : Finset X} (hs : s.Covers A) {e : Event}
    (he : s.IsEvent e) (t : ℝ) : ((s.apply e t).settle).Covers A := by
  intro j
  have hv : ValidForest ((s.apply e t).forest j) :=
    ((lineageTaxa_forest_apply he t j).nodup_iff).2 (hs.validForest j)
  rw [forest_settle hv]
  exact (lineageTaxa_forest_apply he t j).trans (hs j)

/-- The number of lineages carrying `j` is the number of their trees of `j`. -/
private theorem length_filter_eq (s : State X k) (j : Fin k) :
    (s.lins.filter fun l => j ∈ l.sites).length =
      (s.lins.filterMap fun l => l.siteTree j).length := by
  induction s.lins with
  | nil => rfl
  | cons l L ih =>
    rw [hudson_filterMap_cons, List.filter_cons, List.length_append, ← ih]
    unfold Lineage.siteTree
    by_cases hj : j ∈ l.sites <;> simp [hj, add_comm]

/-- **In a valid state, each site is carried by at most `|X|` lineages.** -/
theorem Valid.length_carriers_le {s : State X k} (hs : s.Valid) (j : Fin k) :
    (s.lins.filter fun l => j ∈ l.sites).length ≤ Fintype.card X := by
  rw [length_filter_eq]
  refine le_trans ?_ (hs.forest j).length_le
  rw [forest_eq, List.length_append]
  exact Nat.le_add_right _ _

/-- The number of lineages is at most the sum over the sites of the number of lineages carrying
them. -/
private theorem hudson_length_le_sum (L : List (Lineage X k)) (hL : ∀ l ∈ L, l.sites.Nonempty) :
    L.length ≤ ∑ j : Fin k, (L.filter fun l => j ∈ l.sites).length := by
  induction L with
  | nil => simp
  | cons l L ih =>
    have h1 := ih fun l' hl' => hL l' (List.mem_cons_of_mem _ hl')
    have h2 : 1 ≤ ∑ j : Fin k, if j ∈ l.sites then 1 else 0 := by
      rw [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact (hL l List.mem_cons_self).card_pos
    simp only [List.filter_cons, List.length_cons]
    have : ∀ j : Fin k, (if decide (j ∈ l.sites) = true then
        l :: L.filter (fun l => decide (j ∈ l.sites))
        else L.filter fun l => decide (j ∈ l.sites)).length
        = (if j ∈ l.sites then 1 else 0) + (L.filter fun l => j ∈ l.sites).length := by
      intro j
      by_cases hj : j ∈ l.sites <;> simp [hj, add_comm]
    rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_add_distrib]
    omega

/-- **In a valid state there are at most `k |X|` lineages.** -/
theorem Valid.length_lins_le {s : State X k} (hs : s.Valid) :
    s.lins.length ≤ k * Fintype.card X := by
  refine (hudson_length_le_sum s.lins hs.nonempty).trans ?_
  calc ∑ j : Fin k, (s.lins.filter fun l => j ∈ l.sites).length
      ≤ ∑ _j : Fin k, Fintype.card X := Finset.sum_le_sum fun j _ => hs.length_carriers_le j
    _ = k * Fintype.card X := by simp

/-- The union of two states, the first with no recorded tree of `j`. -/
private theorem forest_append {s s' : State X k} {j : Fin k} (h : s.found j = none) :
    (s.append s').forest j = s.forest j ++ s'.forest j := by
  simp only [forest_eq, append, h, Option.none_or, List.filterMap_append, Option.toList_none,
    List.append_nil, List.append_assoc]

end State


/-! ### Steps of a population -/

/-- The event picked from a list of events is one of them. -/
private theorem mem_of_pickEvent {α : Type*} : ∀ {l : List (α × ℝ)} {x : ℝ} {e : α},
    pickEvent l x = some e → e ∈ l.map Prod.fst
  | [], _, _, h => by simp [pickEvent] at h
  | (e', w) :: rest, x, e, h => by
    unfold pickEvent at h
    split_ifs at h with hx
    · rw [Option.some_inj] at h
      subst h
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_pickEvent h)

/-- The events of a state are events of it. -/
theorem isEvent_of_mem_events {r : ℕ → ℝ} {s : State X k} {e : Event}
    (he : e ∈ (events r s).map Prod.fst) : s.IsEvent e := by
  simp only [events, List.map_append, List.map_map, List.mem_append, List.mem_map,
    Function.comp_apply, List.map_flatMap, List.mem_flatMap] at he
  rcases he with ⟨p, hp, rfl⟩ | ⟨⟨l, a⟩, hla, b, -, rfl⟩
  · exact mem_lineagePairs hp
  · exact (List.mem_zipIdx hla).2.1.trans_eq (by simp)

/-- A step of a population is an event of the state followed by settling. -/
theorem exists_of_stepPop_eq_some {r : ℕ → ℝ} {top : WithTop ℝ} {p : ℝ × ℝ}
    {st st' : State X k × ℝ} (h : stepPop r top p st = some st') :
    ∃ e, st.1.IsEvent e ∧ st'.1 = (st.1.apply e st'.2).settle := by
  unfold stepPop at h
  split_ifs at h
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨e, isEvent_of_mem_events (mem_of_pickEvent he), rfl⟩

/-- **The steps of a population keep a state valid** and keep the species that its forests
carry. -/
theorem runPop_spec (r : ℕ → ℝ) (top : WithTop ℝ) (P : State X k → Prop)
    (hP : ∀ s e t, P s → s.IsEvent e → P ((s.apply e t).settle)) :
    ∀ (n : ℕ) (st : State X k × ℝ) (ω : ℕ → ℝ × ℝ), P st.1 → P (runPop r top n st ω).1
  | 0, _, _, h => h
  | n + 1, st, ω, h => by
    rw [runPop]
    split
    · rename_i st' hst
      obtain ⟨e, he, he'⟩ := exists_of_stepPop_eq_some hst
      exact runPop_spec r top P hP n st' _ (he' ▸ hP _ e _ h he)
    · exact h

/-- The state leaving a population is one of the states of its run. -/
private theorem outPop_spec (r : ℕ → ℝ) (top : WithTop ℝ) (P : State X k → Prop)
    (hP : ∀ s e t, P s → s.IsEvent e → P ((s.apply e t).settle)) (st : State X k × ℝ)
    (ω : ℕ → ℝ × ℝ) (h : P st.1) : P (outPop r top st ω) := by
  unfold outPop
  split_ifs
  · exact runPop_spec r top P hP _ st ω h
  · exact h

/-! ### The species tree -/

/-- The population of `A` runs from the state entering it. -/
theorem leavingState_eq (σ : SpeciesTree X) (r : ℕ → ℝ) (η : Finset X → ℕ → ℝ × ℝ)
    (A : Finset X) :
    leavingState (k := k) σ r η A =
      outPop r (populationTop σ A) (enteringState σ r η A, speciesHeight σ A) (η A) := by
  rw [leavingState, enteringState, List.attach_map_val (f := fun B => leavingState σ r η B)]

/-- The recorded trees of a state covering a set of species other than all of them are none. -/
private theorem State.found_eq_none {s : State X k} {A : Finset X} (hs : s.Valid) (hA : s.Covers A)
    (hne : A ≠ univ) (j : Fin k) : s.found j = none := by
  rcases h : s.found j with _ | T
  · rfl
  · exfalso
    apply hne
    refine Finset.eq_univ_of_forall fun x => ?_
    have hT : T ∈ s.forest j := by rw [State.forest_eq, h]; simp
    have hx : x ∈ T.tree.leaves := GeneTree.mem_leafSet.1 (hs.found j T h ▸ mem_univ x)
    have : x ∈ lineageTaxa (s.forest j) := List.mem_flatMap.2 ⟨T, hT, hx⟩
    exact Finset.mem_toList.1 ((hA j).mem_iff.1 this)

/-- The forest of a union of states with no recorded tree of `j`. -/
private theorem hudson_forest_foldr (l : List (State X k)) (j : Fin k)
    (h : ∀ s ∈ l, s.found j = none) :
    (l.foldr State.append State.empty).forest j = (l.flatMap fun s => s.forest j) ∧
      (l.foldr State.append State.empty).found j = none := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons s l ih =>
    have ih' := ih fun s' hs' => h s' (List.mem_cons_of_mem _ hs')
    have hs := h s List.mem_cons_self
    refine ⟨?_, ?_⟩
    · rw [List.foldr_cons, State.forest_append hs, ih'.1, List.flatMap_cons]
    · simp [List.foldr_cons, State.append, hs, ih'.2]

/-- The state entering the population of `A` before settling: the sampled lineage for a leaf,
the states leaving the children otherwise. -/
def preEntering (σ : SpeciesTree X) (r : ℕ → ℝ) (η : Finset X → ℕ → ℝ × ℝ) (A : Finset X) :
    State X k :=
  State.append ⟨if A.card = 1 then A.toList.map fun x => sample k x (speciesHeight σ A) else [],
      fun _ => none⟩
    (((childClusters σ.clusters A).toList.map fun B => leavingState σ r η B).foldr
      State.append State.empty)

theorem enteringState_eq_settle (σ : SpeciesTree X) (r : ℕ → ℝ) (η : Finset X → ℕ → ℝ × ℝ)
    (A : Finset X) : enteringState (k := k) σ r η A = (preEntering σ r η A).settle := rfl

/-- **The forest of a site entering a population**, before settling: the leaf of the sampled
lineage for a leaf of the species tree, the forests leaving the children otherwise. When the
children leave valid states covering them, it carries each species of `A` once and has no
recorded tree. -/
theorem preEntering_spec (σ : SpeciesTree X) (r : ℕ → ℝ) (η : Finset X → ℕ → ℝ × ℝ)
    {A : Finset X} (hA : A ∈ σ.clusters)
    (hch : ∀ B ∈ (childClusters σ.clusters A).toList,
      (leavingState (k := k) σ r η B).Valid ∧ (leavingState (k := k) σ r η B).Covers B)
    (j : Fin k) :
    (preEntering (k := k) σ r η A).forest j =
        (if A.card = 1 then A.toList.map fun x => TimedTree.leaf x (speciesHeight σ A) else []) ++
          (childClusters σ.clusters A).toList.flatMap
            (fun B => (leavingState (k := k) σ r η B).forest j) ∧
      (lineageTaxa ((preEntering (k := k) σ r η A).forest j)).Perm A.toList ∧
      (preEntering (k := k) σ r η A).found j = none := by
  have hnone : ∀ B ∈ (childClusters σ.clusters A).toList,
      ∀ j, (leavingState (k := k) σ r η B).found j = none := by
    intro B hB j
    have hBc := mem_childClusters.1 (Finset.mem_toList.1 hB)
    refine State.found_eq_none (hch B hB).1 (hch B hB).2 ?_ j
    rintro rfl
    exact absurd hBc.2.1 (not_ssubset_of_subset (subset_univ A))
  set S₀ : State X k := ⟨if A.card = 1 then A.toList.map fun x => sample k x (speciesHeight σ A)
    else [], fun _ => none⟩ with hS₀
  set F := ((childClusters σ.clusters A).toList.map fun B => leavingState (k := k) σ r η B)
  have hF : ∀ s ∈ F, ∀ j, s.found j = none := by
    intro s hs j
    obtain ⟨B, hB, rfl⟩ := List.mem_map.1 hs
    exact hnone B hB j
  have hS₀f : S₀.forest j =
      if A.card = 1 then A.toList.map fun x => TimedTree.leaf x (speciesHeight σ A) else [] := by
    by_cases h1 : A.card = 1
    · simp only [hS₀, h1, ite_true, State.forest_eq, Option.toList_none, List.append_nil]
      rw [List.filterMap_map]
      exact List.filterMap_eq_map_iff_forall_eq_some.2 fun x _ => by
        simp [Lineage.siteTree, sample]
    · simp [hS₀, h1, State.forest_eq]
  have hforest : (preEntering (k := k) σ r η A).forest j =
      S₀.forest j ++ F.flatMap fun s => s.forest j := by
    show (S₀.append (F.foldr State.append State.empty)).forest j = _
    rw [State.forest_append rfl, (hudson_forest_foldr F j fun s hs => hF s hs j).1]
  refine ⟨by rw [hforest, hS₀f, List.flatMap_map], ?_, ?_⟩
  · rw [hforest]
    by_cases h1 : A.card = 1
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 h1
      have hF0 : F = [] := by
        simp [F, σ.isHierarchy.childClusters_singleton x]
      rw [hF0]
      simp [hS₀, State.forest_eq, sample, Lineage.siteTree, lineageTaxa, TimedTree.leaf,
        GeneTree.leaves]
    · have h2 : 2 ≤ A.card := by
        have := (σ.nonempty_of_mem A hA).card_pos
        omega
      have hS₀n : S₀.forest j = [] := by simp [hS₀, h1, State.forest_eq]
      rw [hS₀n, List.nil_append, lineageTaxa_flatMap, List.flatMap_map]
      have hperm : ((childClusters σ.clusters A).toList.flatMap fun B =>
          lineageTaxa ((leavingState (k := k) σ r η B).forest j)).Perm
          ((childClusters σ.clusters A).toList.flatMap fun B => B.toList) :=
        List.Perm.flatMap_left _ fun B hB => (hch B hB).2 j
      refine hperm.trans (List.perm_of_nodup_nodup_toFinset_eq ?_ (Finset.nodup_toList A) ?_)
      · refine List.nodup_flatMap.2 ⟨fun B _ => Finset.nodup_toList B, ?_⟩
        refine List.Pairwise.imp_of_mem ?_ (Finset.nodup_toList _)
        intro B C hB hC hBC
        rw [Function.onFun, List.disjoint_iff_ne]
        intro x hx y hy hxy
        subst hxy
        exact Finset.disjoint_left.1 (σ.isHierarchy.disjoint_of_mem_childClusters
          (Finset.mem_toList.1 hB) (Finset.mem_toList.1 hC) hBC) (Finset.mem_toList.1 hx)
          (Finset.mem_toList.1 hy)
      · ext x
        simp only [List.mem_toFinset, List.mem_flatMap, Finset.mem_toList]
        constructor
        · rintro ⟨B, hB, hx⟩
          exact (mem_childClusters.1 hB).2.1.subset hx
        · intro hx
          obtain ⟨B, hB, hxB⟩ := σ.isHierarchy.exists_mem_childClusters h2 hx
          exact ⟨B, hB, hxB⟩
  · have := (hudson_forest_foldr F j fun s hs => hF s hs j).2
    simp only [preEntering, State.append, Option.none_or]
    exact this

/-- **The states of the populations are valid and cover their clusters**: the state entering and
the state leaving the population of a cluster are valid, and the forest of each site carries each
species of the cluster exactly once. -/
theorem valid_covers (σ : SpeciesTree X) (r : ℕ → ℝ) (η : Finset X → ℕ → ℝ × ℝ) :
    ∀ (n : ℕ) {A : Finset X}, A.card = n → A ∈ σ.clusters →
      ((enteringState (k := k) σ r η A).Valid ∧ (enteringState (k := k) σ r η A).Covers A) ∧
        ((leavingState (k := k) σ r η A).Valid ∧ (leavingState (k := k) σ r η A).Covers A) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A hn hA
  have hent : (enteringState (k := k) σ r η A).Valid ∧
      (enteringState (k := k) σ r η A).Covers A := by
    have hch : ∀ B ∈ (childClusters σ.clusters A).toList,
        (leavingState (k := k) σ r η B).Valid ∧ (leavingState (k := k) σ r η B).Covers B := by
      intro B hB
      have hBc := mem_childClusters.1 (Finset.mem_toList.1 hB)
      exact (ih B.card (by rw [← hn]; exact Finset.card_lt_card hBc.2.1) rfl hBc.1).2
    have hspec := preEntering_spec σ r η hA hch
    have hvf : ∀ j, ValidForest ((preEntering (k := k) σ r η A).forest j) :=
      fun j => (hspec j).2.1.nodup_iff.2 (Finset.nodup_toList A)
    rw [enteringState_eq_settle]
    refine ⟨State.valid_settle hvf (fun j T hT => by rw [(hspec j).2.2] at hT; cases hT),
      fun j => ?_⟩
    rw [State.forest_settle (hvf j)]
    exact (hspec j).2.1
  refine ⟨hent, ?_⟩
  rw [leavingState_eq]
  exact outPop_spec r _ (fun s => s.Valid ∧ s.Covers A)
    (fun s e t hs he => ⟨hs.1.apply_settle he t, hs.2.apply_settle he t⟩) _ _ hent

/-- **The forest of a site entering a population**: the leaf of the sampled lineage for a leaf of
the species tree, the forests leaving the children otherwise. -/
theorem forest_enteringState (σ : SpeciesTree X) (r : ℕ → ℝ) (η : Finset X → ℕ → ℝ × ℝ)
    {A : Finset X} (hA : A ∈ σ.clusters) (j : Fin k) :
    (enteringState (k := k) σ r η A).forest j =
      (if A.card = 1 then A.toList.map fun x => TimedTree.leaf x (speciesHeight σ A) else []) ++
        (childClusters σ.clusters A).toList.flatMap
          (fun B => (leavingState (k := k) σ r η B).forest j) := by
  have hch : ∀ B ∈ (childClusters σ.clusters A).toList,
      (leavingState (k := k) σ r η B).Valid ∧ (leavingState (k := k) σ r η B).Covers B := by
    intro B hB
    have hBc := mem_childClusters.1 (Finset.mem_toList.1 hB)
    exact (valid_covers σ r η _ rfl hBc.1).2
  have hspec := preEntering_spec σ r η hA hch j
  rw [enteringState_eq_settle, State.forest_settle
    (hspec.2.1.nodup_iff.2 (Finset.nodup_toList A)), hspec.1]

/-- The states of the run of the population of a cluster are valid and cover the cluster. -/
private theorem valid_covers_runPop (σ : SpeciesTree X) (r : ℕ → ℝ) (η : Finset X → ℕ → ℝ × ℝ)
    {A : Finset X} (hA : A ∈ σ.clusters) (n : ℕ) :
    (runPop r (populationTop σ A) n (enteringState (k := k) σ r η A, speciesHeight σ A)
      (η A)).1.Valid ∧
    (runPop r (populationTop σ A) n (enteringState (k := k) σ r η A, speciesHeight σ A)
      (η A)).1.Covers A :=
  runPop_spec r _ (fun s => s.Valid ∧ s.Covers A)
    (fun _ _ t hs he => ⟨hs.1.apply_settle he t, hs.2.apply_settle he t⟩) n _ _
    (valid_covers σ r η _ rfl hA).1

/-- **Each site is carried by at most `|X|` lineages**, in every population and at every step. -/
theorem length_carriers_le (σ : SpeciesTree X) (r : ℕ → ℝ) (η : Finset X → ℕ → ℝ × ℝ)
    {A : Finset X} (hA : A ∈ σ.clusters) (n : ℕ) (i : Fin k) :
    ((runPop r (populationTop σ A) n (enteringState σ r η A, speciesHeight σ A)
      (η A)).1.lins.filter fun l => i ∈ l.sites).length ≤ Fintype.card X :=
  (valid_covers_runPop σ r η hA n).1.length_carriers_le i

/-- **There are at most `k |X|` lineages**, in every population and at every step. -/
theorem length_lins_le (σ : SpeciesTree X) (r : ℕ → ℝ) (η : Finset X → ℕ → ℝ × ℝ)
    {A : Finset X} (hA : A ∈ σ.clusters) (n : ℕ) :
    (runPop r (populationTop σ A) n (enteringState (k := k) σ r η A, speciesHeight σ A)
      (η A)).1.lins.length ≤ k * Fintype.card X :=
  (valid_covers_runPop σ r η hA n).1.length_lins_le

end Caster.Hudson
