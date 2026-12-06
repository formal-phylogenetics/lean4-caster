module

public import Caster.Hudson.AtomCfg

/-!
# Merge heights in the forests of a site

In a forest of timed trees (`ForestObs`), two species are together when one tree holds both; their
merge height is then the height of the smallest cluster holding both (`mergeHt`), and `⊤` when they
are apart. After a coalescence of two trees at height `t`, two species that were together keep
their merge height, two species that the coalescence brings together have merge height `t`, and
the others stay apart (`mergeHt_merge`). So along the events of a state the merge heights of the
species of a site change only when they come together, at the height of the event
(`mergeHt_apply_settle`).
-/

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

open Finset MeasureTheory Phylogenetics Wastral

namespace Caster.Hudson

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- One tree of the forest holds both `x` and `y`. -/
def TogetherF (F : ForestObs X) (x y : X) : Prop := ∃ c ∈ F.1.1, x ∈ c ∧ y ∈ c

instance (F : ForestObs X) (x y : X) : Decidable (TogetherF F x y) := by
  unfold TogetherF
  infer_instance

/-- The smallest cluster of the forest holding `S`. -/
def mrcaClus (F : ForestObs X) (S : Finset X) : Finset X := (F.1.2.filter (S ⊆ ·)).inf id

/-- **The merge height of `x` and `y`** in a forest: the height of the smallest cluster holding both
when they are together, `⊤` otherwise. -/
def mergeHt (F : ForestObs X) (x y : X) : WithTop ℝ :=
  if TogetherF F x y then ((F.2 (mrcaClus F {x, y}) : ℝ) : WithTop ℝ) else ⊤

/-- What the merge heights need of a forest: its trees have disjoint, nonempty taxa sets, which
are clusters, and each cluster lies in a tree. -/
structure ForestGood (F : ForestObs X) : Prop where
  disj : ∀ c ∈ F.1.1, ∀ c' ∈ F.1.1, c ≠ c' → Disjoint c c'
  sub : ∀ C ∈ F.1.2, ∃ c ∈ F.1.1, C ⊆ c
  root : ∀ c ∈ F.1.1, c ∈ F.1.2
  ne : ∀ c ∈ F.1.1, c.Nonempty

/-- The forest of a valid list of trees is good. -/
private theorem forestObs_good {L : List (TimedTree X)} (hL : ValidForest L) :
    ForestGood (forestObs L) where
  disj := by
    intro c hc c' hc' hcc'
    simp only [forestObs, List.mem_toFinset, List.mem_map] at hc hc'
    obtain ⟨T, hT, rfl⟩ := hc
    obtain ⟨T', hT', rfl⟩ := hc'
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hT
    obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hT'
    have hpq : p ≠ q := fun h => hcc' (by subst h; rfl)
    have hnd := hL
    unfold ValidForest lineageTaxa at hnd
    rw [List.nodup_flatMap] at hnd
    have := List.pairwise_iff_getElem.1 hnd.2
    rcases lt_or_gt_of_ne hpq with h | h
    · exact (this p q hp hq h) (List.mem_toFinset.1 hx) (List.mem_toFinset.1 hx')
    · exact (this q p hq hp h) (List.mem_toFinset.1 hx') (List.mem_toFinset.1 hx)
  sub := by
    intro C hC
    simp only [forestObs, Finset.mem_sup, List.mem_toFinset, List.mem_map, id] at hC
    obtain ⟨_, ⟨T, hT, rfl⟩, hC⟩ := hC
    have hmem : T.tree.leafSet ∈ (forestObs L).1.1 := by
      simp only [forestObs, List.mem_toFinset, List.mem_map]
      exact ⟨T, hT, rfl⟩
    exact ⟨T.tree.leafSet, hmem, GeneTree.subset_leafSet_of_mem_clusters hC⟩
  root := by
    intro c hc
    simp only [forestObs, List.mem_toFinset, List.mem_map] at hc
    obtain ⟨T, hT, rfl⟩ := hc
    simp only [forestObs, Finset.mem_sup, List.mem_toFinset, List.mem_map, id]
    exact ⟨_, ⟨T, hT, rfl⟩, GeneTree.leafSet_mem_clusters _⟩
  ne := by
    intro c hc
    simp only [forestObs, List.mem_toFinset, List.mem_map] at hc
    obtain ⟨T, -, rfl⟩ := hc
    exact TimedTree.leafSet_nonempty _

namespace ForestGood

variable {F : ForestObs X} (hF : ForestGood F)
include hF

/-- In a good forest, the clusters holding two species together lie in their common tree. -/
private theorem sub_root {c : Finset X} (hc : c ∈ F.1.1) {C : Finset X} (hC : C ∈ F.1.2) {x : X}
    (hxc : x ∈ c) (hxC : x ∈ C) : C ⊆ c := by
  obtain ⟨c', hc', hCc'⟩ := hF.sub C hC
  by_cases h : c = c'
  · exact h ▸ hCc'
  · exact absurd (hCc' hxC) (Finset.disjoint_left.1 (hF.disj c hc c' hc' h) hxc)

/-- The smallest cluster holding two species of one tree is in the tree. -/
private theorem mrcaClus_subset {c : Finset X} (hc : c ∈ F.1.1) {x y : X} (hx : x ∈ c) (hy : y ∈ c) :
    mrcaClus F {x, y} ⊆ c :=
  Finset.inf_le (f := id) (mem_filter.2 ⟨hF.root c hc, insert_subset hx (by simpa using hy)⟩)

/-- **A coalescence in a good forest**: the merge heights after the trees `c₁ ≠ c₂` coalesce at
height `t`. -/
private theorem mergeHt_merge {c₁ c₂ : Finset X} (h₁ : c₁ ∈ F.1.1) (h₂ : c₂ ∈ F.1.1) (h12 : c₁ ≠ c₂)
    (t : ℝ) (x y : X) :
    mergeHt (F.merge {c₁, c₂} t) x y =
      if TogetherF F x y then mergeHt F x y
      else if (x ∈ c₁ ∧ y ∈ c₂) ∨ (x ∈ c₂ ∧ y ∈ c₁) then (t : WithTop ℝ) else ⊤ := by
  have hsup : ({c₁, c₂} : Finset (Finset X)).sup id = c₁ ∪ c₂ := by simp
  have hd := hF.disj c₁ h₁ c₂ h₂ h12
  -- the trees of the merged forest
  have hroots : ∀ c, c ∈ (F.merge {c₁, c₂} t).1.1 ↔
      c = c₁ ∪ c₂ ∨ (c ∈ F.1.1 ∧ c ≠ c₁ ∧ c ≠ c₂) := by
    intro c
    simp only [ForestObs.merge, hsup, mem_insert, mem_sdiff, mem_singleton]
    tauto
  have hclus : ∀ C, C ∈ (F.merge {c₁, c₂} t).1.2 ↔ C = c₁ ∪ c₂ ∨ C ∈ F.1.2 := by
    intro C
    simp only [ForestObs.merge, hsup, mem_insert]
  have hht : (F.merge {c₁, c₂} t).2 = Function.update F.2 (c₁ ∪ c₂) t := by
    simp only [ForestObs.merge, hsup]
  by_cases hT : TogetherF F x y
  · obtain ⟨c, hc, hx, hy⟩ := hT
    rw [ite_eq_left (show TogetherF F x y from ⟨c, hc, hx, hy⟩)]
    have hT' : TogetherF (F.merge {c₁, c₂} t) x y := by
      by_cases hc12 : c = c₁ ∨ c = c₂
      · refine ⟨c₁ ∪ c₂, (hroots _).2 (Or.inl rfl), ?_, ?_⟩ <;>
          rcases hc12 with rfl | rfl <;> simp [*]
      · push Not at hc12
        exact ⟨c, (hroots c).2 (Or.inr ⟨hc, hc12.1, hc12.2⟩), hx, hy⟩
    unfold mergeHt
    rw [ite_eq_left hT', ite_eq_left (show TogetherF F x y from ⟨c, hc, hx, hy⟩)]
    -- the smallest cluster does not change
    have hm : mrcaClus (F.merge {c₁, c₂} t) {x, y} = mrcaClus F {x, y} := by
      unfold mrcaClus
      have hfil : (F.merge {c₁, c₂} t).1.2.filter ({x, y} ⊆ ·) =
          if {x, y} ⊆ c₁ ∪ c₂ then insert (c₁ ∪ c₂) (F.1.2.filter ({x, y} ⊆ ·))
          else F.1.2.filter ({x, y} ⊆ ·) := by
        ext C
        simp only [mem_filter, hclus]
        split_ifs with h
        · simp only [mem_insert, mem_filter]
          constructor
          · rintro ⟨rfl | hC, hs⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hC, hs⟩
          · rintro (rfl | ⟨hC, hs⟩)
            · exact ⟨Or.inl rfl, h⟩
            · exact ⟨Or.inr hC, hs⟩
        · rw [mem_filter]
          constructor
          · rintro ⟨rfl | hC, hs⟩
            · exact absurd hs h
            · exact ⟨hC, hs⟩
          · rintro ⟨hC, hs⟩
            exact ⟨Or.inr hC, hs⟩
      rw [hfil]
      split_ifs with h
      · rw [Finset.inf_insert, id]
        refine inf_eq_right.2 ?_
        refine (Finset.inf_le (f := id) (mem_filter.2 ⟨hF.root c hc,
          insert_subset hx (by simpa using hy)⟩)).trans ?_
        intro z hz
        have : x ∈ c₁ ∪ c₂ := h (by simp)
        rcases mem_union.1 this with h1 | h1
        · have := hF.sub_root hc (hF.root c₁ h₁) hx h1
          exact mem_union_left _ (by
            by_cases hcc : c = c₁
            · exact hcc ▸ hz
            · exact absurd h1 (Finset.disjoint_left.1 (hF.disj c hc c₁ h₁ hcc) hx))
        · exact mem_union_right _ (by
            by_cases hcc : c = c₂
            · exact hcc ▸ hz
            · exact absurd h1 (Finset.disjoint_left.1 (hF.disj c hc c₂ h₂ hcc) hx))
      · rfl
    rw [hm, hht, Function.update_of_ne]
    -- the smallest cluster is not the new one
    intro he
    have hsub := hF.mrcaClus_subset hc hx hy
    rw [he] at hsub
    have h1 := hF.ne c₁ h₁
    have h2 := hF.ne c₂ h₂
    obtain ⟨z₁, hz₁⟩ := h1
    obtain ⟨z₂, hz₂⟩ := h2
    have hz1 := hsub (mem_union_left _ hz₁)
    have hz2 := hsub (mem_union_right _ hz₂)
    have e1 : c = c₁ := by
      by_contra hne
      exact Finset.disjoint_left.1 (hF.disj c hc c₁ h₁ hne) hz1 hz₁
    have e2 : c = c₂ := by
      by_contra hne
      exact Finset.disjoint_left.1 (hF.disj c hc c₂ h₂ hne) hz2 hz₂
    exact h12 (e1.symm.trans e2)
  · rw [ite_eq_right hT]
    by_cases hx : (x ∈ c₁ ∧ y ∈ c₂) ∨ (x ∈ c₂ ∧ y ∈ c₁)
    · rw [ite_eq_left hx]
      have hT' : TogetherF (F.merge {c₁, c₂} t) x y :=
        ⟨c₁ ∪ c₂, (hroots _).2 (Or.inl rfl), by rcases hx with h | h <;> simp [h],
          by rcases hx with h | h <;> simp [h]⟩
      unfold mergeHt
      rw [ite_eq_left hT']
      -- the only cluster holding both is the new one
      have hm : mrcaClus (F.merge {c₁, c₂} t) {x, y} = c₁ ∪ c₂ := by
        unfold mrcaClus
        have hfil : (F.merge {c₁, c₂} t).1.2.filter ({x, y} ⊆ ·) = {c₁ ∪ c₂} := by
          ext C
          simp only [mem_filter, hclus, mem_singleton]
          constructor
          · rintro ⟨rfl | hC, hs⟩
            · rfl
            · exfalso
              obtain ⟨c, hc, hCc⟩ := hF.sub C hC
              exact hT ⟨c, hc, hCc (hs (by simp)), hCc (hs (by simp))⟩
          · rintro rfl
            refine ⟨Or.inl rfl, ?_⟩
            rcases hx with h | h <;> intro z hz <;> simp only [mem_insert, mem_singleton] at hz <;>
              rcases hz with rfl | rfl <;> simp [h]
        rw [hfil, inf_singleton, id]
      rw [hm, hht, Function.update_self]
    · rw [ite_eq_right hx]
      unfold mergeHt
      refine ite_eq_right ?_
      rintro ⟨c, hc, hxc, hyc⟩
      rcases (hroots c).1 hc with rfl | ⟨hc, -, -⟩
      · rcases mem_union.1 hxc with h1 | h1 <;> rcases mem_union.1 hyc with h2 | h2
        · exact hT ⟨c₁, h₁, h1, h2⟩
        · exact hx (Or.inl ⟨h1, h2⟩)
        · exact hx (Or.inr ⟨h1, h2⟩)
        · exact hT ⟨c₂, h₂, h1, h2⟩
      · exact hT ⟨c, hc, hxc, hyc⟩

end ForestGood

theorem mergeHt_eq_top_iff (F : ForestObs X) (x y : X) :
    mergeHt F x y = ⊤ ↔ ¬ TogetherF F x y := by
  unfold mergeHt
  split_ifs with h <;> simp [h]

/-! ### Merge heights along the events of a state -/

variable {k : ℕ}

/-- **The merge heights after an event** at height `t`: two species together before keep their
merge height; two species that the event brings together have merge height `t`; the others stay
apart. -/
theorem State.mergeHt_apply_settle {s : State X k} (hs : s.Valid) {e : Event} (he : s.IsEvent e)
    (t : ℝ) (j : Fin k) (x y : X) :
    mergeHt (forestObs (((s.apply e t).settle).forest j)) x y =
      if TogetherF (forestObs (s.forest j)) x y then mergeHt (forestObs (s.forest j)) x y
      else if TogetherF (forestObs (((s.apply e t).settle).forest j)) x y then (t : WithTop ℝ)
      else ⊤ := by
  have hset : ((s.apply e t).settle).forest j = (s.apply e t).forest j :=
    State.forest_settle (((State.lineageTaxa_forest_apply he t j).nodup_iff).2 (hs.forest j))
  rw [hset]
  have hF := forestObs_good (hs.forest j)
  -- an unchanged forest
  have hsame : ∀ {F : ForestObs X}, F = forestObs (s.forest j) →
      mergeHt F x y = (if TogetherF (forestObs (s.forest j)) x y then
        mergeHt (forestObs (s.forest j)) x y
        else if TogetherF F x y then (t : WithTop ℝ) else ⊤) := by
    rintro F rfl
    split_ifs with h
    · rfl
    · exact (mergeHt_eq_top_iff _ _ _).2 h
  rcases e with ⟨p, q⟩ | ⟨p, b⟩
  · obtain ⟨hpq, hq⟩ := he
    have hp : p < s.lins.length := by omega
    rw [show s.apply (Sum.inl (p, q)) t = s.coalesce p q t from rfl,
      State.forestObs_coalesce hs hpq hq t j]
    by_cases hboth : j ∈ s.lins[p].sites ∧ j ∈ s.lins[q].sites
    · rw [ite_eq_left hboth]
      have h1 := (State.mem_roots).2 (Or.inl ⟨_, List.getElem_mem hp, hboth.1, rfl⟩)
      have h2 := (State.mem_roots).2 (Or.inl ⟨_, List.getElem_mem hq, hboth.2, rfl⟩)
      have h12 : (s.lins[p].tree j).tree.leafSet ≠ (s.lins[q].tree j).tree.leafSet := by
        intro he'
        have hd := State.disjoint_root hs (by omega) hp hq hboth.1 hboth.2
        rw [he'] at hd
        obtain ⟨z, hz⟩ := TimedTree.leafSet_nonempty (s.lins[q].tree j).tree
        exact Finset.disjoint_left.1 hd hz hz
      have hm := hF.mergeHt_merge h1 h2 h12 t x y
      rw [hm]
      by_cases hT : TogetherF (forestObs (s.forest j)) x y
      · rw [ite_eq_left hT, ite_eq_left hT]
      · rw [ite_eq_right hT, ite_eq_right hT] at *
        by_cases hx : ((x ∈ (s.lins[p].tree j).tree.leafSet ∧ y ∈ (s.lins[q].tree j).tree.leafSet) ∨
            (x ∈ (s.lins[q].tree j).tree.leafSet ∧ y ∈ (s.lins[p].tree j).tree.leafSet))
        · rw [ite_eq_left hx]
          rw [ite_eq_left hx] at hm
          have hT' : TogetherF ((forestObs (s.forest j)).merge {(s.lins[p].tree j).tree.leafSet,
              (s.lins[q].tree j).tree.leafSet} t) x y := by
            by_contra h
            rw [(mergeHt_eq_top_iff _ _ _).2 h] at hm
            exact WithTop.top_ne_coe hm
          rw [ite_eq_left hT']
        · rw [ite_eq_right hx]
          rw [ite_eq_right hx] at hm
          rw [ite_eq_right ((mergeHt_eq_top_iff _ _ _).1 hm)]
    · rw [ite_eq_right hboth]
      exact hsame rfl
  · rw [show s.apply (Sum.inr (p, b)) t = s.recombine p b from rfl,
      forestObs_perm (State.perm_forest_recombine he b j)]
    exact hsame rfl

/-- The species together after a coalescence of two trees: those together before, and those split
across the two trees. -/
private theorem ForestGood.togetherF_merge {F : ForestObs X} (hF : ForestGood F) {c₁ c₂ : Finset X}
    (h₁ : c₁ ∈ F.1.1) (h₂ : c₂ ∈ F.1.1) (h12 : c₁ ≠ c₂) (t : ℝ) (x y : X) :
    TogetherF (F.merge {c₁, c₂} t) x y ↔
      TogetherF F x y ∨ (x ∈ c₁ ∧ y ∈ c₂) ∨ (x ∈ c₂ ∧ y ∈ c₁) := by
  have hm := hF.mergeHt_merge h₁ h₂ h12 t x y
  rw [← not_iff_not, ← mergeHt_eq_top_iff, hm, not_or]
  by_cases hT : TogetherF F x y
  · rw [ite_eq_left hT]
    simp only [hT, not_true_eq_false, false_and, iff_false]
    exact (mergeHt_eq_top_iff _ _ _).not.2 (not_not.2 hT)
  · rw [ite_eq_right hT]
    by_cases hx : (x ∈ c₁ ∧ y ∈ c₂) ∨ (x ∈ c₂ ∧ y ∈ c₁)
    · rw [ite_eq_left hx]
      simp [hT, hx]
    · rw [ite_eq_right hx]
      simp [hT, hx]

/-- **Togetherness after a coalescence** of the lineages at `p < q`: the species together before,
and those split across the trees of the two lineages. -/
theorem State.together_coalesce_settle {s : State X k} (hs : s.Valid) {p q : ℕ} (hpq : p < q)
    (hq : q < s.lins.length) (t : ℝ) (j : Fin k) (x y : X) :
    TogetherF (forestObs (((s.coalesce p q t).settle).forest j)) x y ↔
      TogetherF (forestObs (s.forest j)) x y ∨
        (j ∈ s.lins[p].sites ∧ j ∈ s.lins[q].sites ∧
          ((x ∈ (s.lins[p].tree j).tree.leafSet ∧ y ∈ (s.lins[q].tree j).tree.leafSet) ∨
            (x ∈ (s.lins[q].tree j).tree.leafSet ∧ y ∈ (s.lins[p].tree j).tree.leafSet))) := by
  have hp : p < s.lins.length := by omega
  have he : s.IsEvent (Sum.inl (p, q)) := ⟨hpq, hq⟩
  have hset : ((s.coalesce p q t).settle).forest j = (s.coalesce p q t).forest j :=
    State.forest_settle (((State.lineageTaxa_forest_apply he t j).nodup_iff).2 (hs.forest j))
  rw [hset, State.forestObs_coalesce hs hpq hq t j]
  have hF := forestObs_good (hs.forest j)
  by_cases hboth : j ∈ s.lins[p].sites ∧ j ∈ s.lins[q].sites
  · rw [ite_eq_left hboth]
    have h1 := (State.mem_roots).2 (Or.inl ⟨_, List.getElem_mem hp, hboth.1, rfl⟩)
    have h2 := (State.mem_roots).2 (Or.inl ⟨_, List.getElem_mem hq, hboth.2, rfl⟩)
    have h12 : (s.lins[p].tree j).tree.leafSet ≠ (s.lins[q].tree j).tree.leafSet := by
      intro he'
      have hd := State.disjoint_root hs (by omega) hp hq hboth.1 hboth.2
      rw [he'] at hd
      obtain ⟨z, hz⟩ := TimedTree.leafSet_nonempty (s.lins[q].tree j).tree
      exact Finset.disjoint_left.1 hd hz hz
    rw [hF.togetherF_merge h1 h2 h12]
    simp [hboth]
  · rw [ite_eq_right hboth]
    constructor
    · exact Or.inl
    · rintro (h | ⟨h1, h2, -⟩)
      · exact h
      · exact absurd ⟨h1, h2⟩ hboth

/-- **Togetherness after a recombination** does not change. -/
theorem State.together_recombine_settle {s : State X k} (hs : s.Valid) {p : ℕ}
    (hp : p < s.lins.length) (b : ℕ) (j : Fin k) (x y : X) :
    TogetherF (forestObs (((s.recombine p b).settle).forest j)) x y ↔
      TogetherF (forestObs (s.forest j)) x y := by
  have he : s.IsEvent (Sum.inr (p, b)) := hp
  have hset : ((s.recombine p b).settle).forest j = (s.recombine p b).forest j :=
    State.forest_settle (((State.lineageTaxa_forest_apply he 0 j).nodup_iff).2 (hs.forest j))
  rw [hset, forestObs_perm (State.perm_forest_recombine hp b j)]

end Caster.Hudson
