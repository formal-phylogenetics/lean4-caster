module

public import Caster.Hudson.PairsKernel
public import Caster.Hudson.PairUnit.Generator

/-!
# The configuration of the four atoms of a pair unit

A pair unit is a genome of two sites. For a quartet of species and an arrangement of it, the four
*atoms* are the first site of the species `sp 0`, `sp 1` and the second site of `sp 2`, `sp 3`
(`atomSite`). A lineage carries an atom when its material holds the site of the atom and its tree
of that site holds the species of the atom (`Lineage.HasAtom`). The configuration of a state
(`State.cfg`) labels each atom by the smallest atom on its lineage, the atoms of a site that has
found its most recent common ancestor being together; it is read from the pair view of the state
(`viewCfg`, `viewCfg_pairView`), measurably (`measurable_viewCfg`).
-/

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

open Finset MeasureTheory Phylogenetics Wastral
open Caster.Hudson.PairUnit

namespace Caster.Hudson

variable {X : Type*} [Fintype X] [DecidableEq X] (sp : Fin 4 → X)

/-! ### Atoms of lineages and states -/

/-- The site of an atom: `0` for the atoms `0, 1`, `1` for the atoms `2, 3`. -/
def atomSite (a : Fin 4) : Fin 2 := if (a : ℕ) < 2 then 0 else 1

/-- The lineage `l` carries the atom `a`: its material holds the site of `a`, and its tree of that
site holds the species `sp a`. -/
def Lineage.HasAtom (l : Lineage X 2) (a : Fin 4) : Prop :=
  atomSite a ∈ l.sites ∧ sp a ∈ (l.tree (atomSite a)).tree.leafSet

instance (l : Lineage X 2) (a : Fin 4) : Decidable (l.HasAtom sp a) := by
  unfold Lineage.HasAtom
  infer_instance

/-- The atoms of a lineage. -/
def Lineage.atoms (l : Lineage X 2) : Finset (Fin 4) := univ.filter fun a => l.HasAtom sp a

/-- The atom `a` is in the recorded tree of its site. -/
def State.FoundAtom (s : State X 2) (a : Fin 4) : Prop :=
  ∃ T, s.found (atomSite a) = some T ∧ sp a ∈ T.tree.leafSet

/-- Two atoms are together: on one lineage, or both in the recorded tree of their site. -/
def State.Together (s : State X 2) (a a' : Fin 4) : Prop :=
  (∃ l ∈ s.lins, l.HasAtom sp a ∧ l.HasAtom sp a') ∨
    (atomSite a = atomSite a' ∧ s.FoundAtom sp a ∧ s.FoundAtom sp a')

open Classical in
/-- The atoms together with `a`, and `a`. -/
def State.block (s : State X 2) (a : Fin 4) : Finset (Fin 4) :=
  insert a (univ.filter fun a' => s.Together sp a a')

/-- **The configuration of a state**: each atom is labelled by the smallest atom together with
it. -/
def State.cfg (s : State X 2) : Cfg := fun a => (s.block sp a).min' (insert_nonempty _ _)

/-! ### The configuration of a pair view -/

/-- The link `ℓ` holds the atom `a`: its tree of the site of `a` holds the species of `a`. -/
def linkHas (ℓ : Finset X × Finset X) (a : Fin 4) : Prop :=
  if atomSite a = 0 then sp a ∈ ℓ.1 else sp a ∈ ℓ.2

/-- The taxa sets of the trees of the site `j` of a view. -/
def viewRoots (o : PairView X) (j : Fin 2) : Finset (Finset X) :=
  if j = 0 then o.1.1.1 else o.2.1.1.1

/-- Two atoms are together in a view: in one tree of their site, or in one link. -/
def ViewTogether (o : PairView X) (a a' : Fin 4) : Prop :=
  (atomSite a = atomSite a' ∧ ∃ c ∈ viewRoots o (atomSite a), sp a ∈ c ∧ sp a' ∈ c) ∨
    ∃ ℓ ∈ o.2.2, linkHas sp ℓ a ∧ linkHas sp ℓ a'

open Classical in
/-- **The configuration of a view**. -/
def viewCfg (o : PairView X) : Cfg := fun a =>
  (insert a (univ.filter fun a' => ViewTogether sp o a a')).min' (insert_nonempty _ _)

theorem atomSite_eq_or (a : Fin 4) : atomSite a = 0 ∨ atomSite a = 1 := by
  unfold atomSite
  split_ifs <;> simp

theorem viewTogether_pairView_iff (s : State X 2) (a a' : Fin 4) :
    ViewTogether sp (pairView 0 1 s) a a' ↔ s.Together sp a a' := by
  have hroots : ∀ j : Fin 2, viewRoots (pairView 0 1 s) j = (forestObs (s.forest j)).1.1 := by
    intro j
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> rfl
  constructor
  · rintro (⟨hj, c, hc, ha, ha'⟩ | ⟨ℓ, hℓ, ha, ha'⟩)
    · rw [hroots, State.mem_roots] at hc
      rcases hc with ⟨l, hl, hjl, rfl⟩ | ⟨T, hT, rfl⟩
      · exact Or.inl ⟨l, hl, ⟨hjl, ha⟩, ⟨hj ▸ hjl, hj ▸ ha'⟩⟩
      · exact Or.inr ⟨hj, ⟨T, hT, ha⟩, ⟨T, hj ▸ hT, ha'⟩⟩
    · obtain ⟨l, hl, h0, h1, rfl⟩ := mem_pairLinks.1 hℓ
      have key : ∀ b, linkHas sp (l.link 0 1) b → l.HasAtom sp b := by
        intro b hb
        unfold linkHas Lineage.link at hb
        rcases atomSite_eq_or b with hb0 | hb0
        · rw [ite_eq_left hb0] at hb
          exact ⟨hb0 ▸ h0, hb0 ▸ hb⟩
        · rw [ite_eq_right (show ¬ atomSite b = 0 by rw [hb0]; decide)] at hb
          exact ⟨hb0 ▸ h1, hb0 ▸ hb⟩
      exact Or.inl ⟨l, hl, key a ha, key a' ha'⟩
  · rintro (⟨l, hl, ⟨ha1, ha2⟩, ⟨ha1', ha2'⟩⟩ | ⟨hj, ⟨T, hT, ha⟩, ⟨T', hT', ha'⟩⟩)
    · by_cases hj : atomSite a = atomSite a'
      · refine Or.inl ⟨hj, _, ?_, ha2, hj ▸ ha2'⟩
        rw [hroots, State.mem_roots]
        exact Or.inl ⟨l, hl, ha1, rfl⟩
      · have hsites : (0 : Fin 2) ∈ l.sites ∧ (1 : Fin 2) ∈ l.sites := by
          rcases atomSite_eq_or a with h | h <;> rcases atomSite_eq_or a' with h' | h'
          · exact absurd (h.trans h'.symm) hj
          · exact ⟨h ▸ ha1, h' ▸ ha1'⟩
          · exact ⟨h' ▸ ha1', h ▸ ha1⟩
          · exact absurd (h.trans h'.symm) hj
        refine Or.inr ⟨l.link 0 1, mem_pairLinks.2 ⟨l, hl, hsites.1, hsites.2, rfl⟩, ?_, ?_⟩
        · unfold linkHas Lineage.link
          rcases atomSite_eq_or a with h | h
          · rw [ite_eq_left h]; exact h ▸ ha2
          · rw [ite_eq_right (show ¬ atomSite a = 0 by rw [h]; decide)]; exact h ▸ ha2
        · unfold linkHas Lineage.link
          rcases atomSite_eq_or a' with h | h
          · rw [ite_eq_left h]; exact h ▸ ha2'
          · rw [ite_eq_right (show ¬ atomSite a' = 0 by rw [h]; decide)]; exact h ▸ ha2'
    · have hTT : T = T' := by
        rw [hj, hT'] at hT
        exact (Option.some_inj.1 hT).symm
      refine Or.inl ⟨hj, T.tree.leafSet, ?_, ha, hTT ▸ ha'⟩
      rw [hroots, State.mem_roots]
      exact Or.inr ⟨T, hT, rfl⟩

/-- **The configuration is read from the pair view.** -/
theorem viewCfg_pairView (s : State X 2) : viewCfg sp (pairView 0 1 s) = s.cfg sp := by
  funext a
  unfold viewCfg State.cfg State.block
  congr 2
  ext a'
  simp only [mem_filter, mem_univ, true_and, viewTogether_pairView_iff]

/-! ### Valid states -/

section Valid

variable {sp}

/-- In a valid state, an atom is carried by at most one position. -/
theorem State.pos_eq_of_hasAtom {s : State X 2} (hs : s.Valid) {p q : ℕ} (hp : p < s.lins.length)
    (hq : q < s.lins.length) {a : Fin 4} (ha : s.lins[p].HasAtom sp a)
    (ha' : s.lins[q].HasAtom sp a) : p = q := by
  by_contra hpq
  exact Finset.disjoint_left.1 (State.disjoint_root hs hpq hp hq ha.1 ha'.1) ha.2 ha'.2

/-- In a valid state, two lineages carrying one atom are equal. -/
theorem State.eq_of_hasAtom {s : State X 2} (hs : s.Valid) {l l' : Lineage X 2}
    (hl : l ∈ s.lins) (hl' : l' ∈ s.lins) {a : Fin 4} (ha : l.HasAtom sp a)
    (ha' : l'.HasAtom sp a) : l = l' := by
  obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hl
  obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hl'
  have := State.pos_eq_of_hasAtom hs hp hq ha ha'
  subst this
  rfl

/-- The block of an atom carried by a lineage of a valid state with no recorded tree is the set of
atoms of that lineage. -/
private theorem State.block_eq_atoms {s : State X 2} (hs : s.Valid) (hnf : ∀ j, s.found j = none)
    {l : Lineage X 2} (hl : l ∈ s.lins) {a : Fin 4} (ha : l.HasAtom sp a) :
    s.block sp a = l.atoms sp := by
  ext a'
  simp only [State.block, mem_insert, mem_filter, mem_univ, true_and, Lineage.atoms,
    State.Together, State.FoundAtom, hnf, reduceCtorEq, false_and, exists_false, and_false,
    or_false]
  constructor
  · rintro (rfl | ⟨l', hl', h1, h2⟩)
    · exact ha
    · rwa [State.eq_of_hasAtom hs hl hl' ha h1]
  · exact fun h => Or.inr ⟨l, hl, ha, h⟩

/-- The block of an atom carried by no lineage of a state with no recorded tree is the atom. -/
private theorem State.block_eq_singleton {s : State X 2} (hnf : ∀ j, s.found j = none) {a : Fin 4}
    (ha : ∀ l ∈ s.lins, ¬ l.HasAtom sp a) : s.block sp a = {a} := by
  ext a'
  simp only [State.block, mem_insert, mem_filter, mem_univ, true_and, State.Together,
    State.FoundAtom, hnf, reduceCtorEq, false_and, exists_false, and_false, or_false,
    mem_singleton]
  constructor
  · rintro (rfl | ⟨l, hl, h1, -⟩)
    · rfl
    · exact absurd h1 (ha l hl)
  · exact fun h => Or.inl h

theorem State.cfg_eq_min_atoms {s : State X 2} (hs : s.Valid) (hnf : ∀ j, s.found j = none)
    {l : Lineage X 2} (hl : l ∈ s.lins) {a : Fin 4} (ha : l.HasAtom sp a) :
    s.cfg sp a = (l.atoms sp).min' ⟨a, by simp [Lineage.atoms, ha]⟩ := by
  unfold State.cfg
  congr 1
  exact State.block_eq_atoms hs hnf hl ha

private theorem State.cfg_eq_self {s : State X 2} (hnf : ∀ j, s.found j = none) {a : Fin 4}
    (ha : ∀ l ∈ s.lins, ¬ l.HasAtom sp a) : s.cfg sp a = a := by
  unfold State.cfg
  simp only [State.block_eq_singleton hnf ha, min'_singleton]

/-- A state whose lineages are nonempty and hold no complete tree is settled already. -/
theorem State.settle_eq_self_of {s : State X 2} (h1 : ∀ l ∈ s.lins, l.sites.Nonempty)
    (h2 : ∀ l ∈ s.lins, ∀ i ∈ l.sites, ¬ l.Complete i) : s.settle = s := by
  cases s with
  | mk lins found =>
    simp only [State.settle, State.mk.injEq]
    constructor
    · rw [List.map_congr_left fun l hl => Lineage.settle_eq_self (h2 l hl), List.map_id']
      exact List.filter_eq_self.2 fun l hl => decide_eq_true (h1 l hl)
    · funext i
      have : lins.find? (fun l => decide (i ∈ l.sites ∧ l.Complete i)) = none := by
        rw [List.find?_eq_none]
        intro l hl
        simp only [decide_eq_true_eq, not_and]
        exact fun hi => h2 l hl i hi
      simp only [this]

/-- The trees of a state covering `C` have their taxa in `C`. -/
theorem State.Covers.leafSet_subset {s : State X 2} {C : Finset X} (hcov : s.Covers C)
    {j : Fin 2} {T : TimedTree X} (hT : T ∈ s.forest j) : T.tree.leafSet ⊆ C := by
  intro x hx
  have hx' : x ∈ lineageTaxa (s.forest j) :=
    List.mem_flatMap.2 ⟨T, hT, List.mem_toFinset.1 hx⟩
  exact Finset.mem_toList.1 ((hcov j).subset hx')

end Valid

/-! ### The configuration after an event, away from the root -/

/-- The label of a lineage: its smallest atom (`0` if it has none). -/
def Lineage.label4 (l : Lineage X 2) : Fin 4 :=
  if h : (l.atoms sp).Nonempty then (l.atoms sp).min' h else 0

private theorem Lineage.hasAtom_coalesce (u v : Lineage X 2) (t : ℝ) (a : Fin 4) :
    (u.coalesce v t).HasAtom sp a ↔ u.HasAtom sp a ∨ v.HasAtom sp a := by
  unfold Lineage.HasAtom Lineage.coalesce
  simp only [mem_union]
  by_cases hu : atomSite a ∈ u.sites <;> by_cases hv : atomSite a ∈ v.sites
  · simp only [hu, hv, ite_true, Phylogenetics.TimedTree.leafSet_join, mem_union, true_or, true_and]
  · simp [hu, hv]
  · simp [hu, hv]
  · simp [hu, hv]

private theorem Lineage.atoms_coalesce (u v : Lineage X 2) (t : ℝ) :
    (u.coalesce v t).atoms sp = u.atoms sp ∪ v.atoms sp := by
  ext a
  simp only [Lineage.atoms, mem_filter, mem_univ, true_and, mem_union,
    Lineage.hasAtom_coalesce]

section Event

variable {sp} {s : State X 2} {C : Finset X}

theorem State.not_complete_of_covers (hC : C ≠ univ) (hcov : s.Covers C) {l : Lineage X 2}
    (hl : l ∈ s.lins) {i : Fin 2} (hi : i ∈ l.sites) : ¬ l.Complete i := fun h =>
  hC (Finset.univ_subset_iff.1 (h ▸ hcov.leafSet_subset (State.tree_mem_forest hl hi)))

theorem State.found_eq_none_of_covers (hs : s.Valid) (hC : C ≠ univ) (hcov : s.Covers C)
    (j : Fin 2) : s.found j = none := by
  rcases h : s.found j with _ | T
  · rfl
  · have hT : T ∈ s.forest j := by
      rw [State.forest_eq, h]
      exact List.mem_append_right _ (by simp)
    exact absurd (Finset.univ_subset_iff.1 (hs.found j T h ▸ hcov.leafSet_subset hT)) hC

/-- **After a coalescence away from the root**: the state is settled already, valid, and with no
recorded tree. -/
private theorem State.coalesce_facts (hs : s.Valid) (hC : C ≠ univ) (hcov : s.Covers C) {p q : ℕ}
    (hpq : p < q) (hq : q < s.lins.length) (t : ℝ) :
    (s.coalesce p q t).settle = s.coalesce p q t ∧ (s.coalesce p q t).Valid ∧
      ∀ j, (s.coalesce p q t).found j = none := by
  have hnf := State.found_eq_none_of_covers hs hC hcov
  have hp : p < s.lins.length := by omega
  have hsub : ∀ l ∈ s.lins, ∀ i ∈ l.sites, (l.tree i).tree.leafSet ⊆ C := fun l hl i hi =>
    hcov.leafSet_subset (State.tree_mem_forest hl hi)
  have hset : (s.coalesce p q t).settle = s.coalesce p q t := by
    rw [State.coalesce_eq hpq hq]
    refine State.settle_eq_self_of ?_ ?_
    · intro l hl
      rcases List.mem_append.1 hl with hl | hl
      · exact hs.nonempty l (List.mem_of_mem_eraseIdx (List.mem_of_mem_eraseIdx hl))
      · rw [List.mem_singleton.1 hl]
        exact (hs.nonempty _ (List.getElem_mem hp)).mono subset_union_left
    · intro l hl i hi hc
      rcases List.mem_append.1 hl with hl | hl
      · have hl' := List.mem_of_mem_eraseIdx (List.mem_of_mem_eraseIdx hl)
        exact State.not_complete_of_covers hC hcov hl' hi hc
      · rw [List.mem_singleton.1 hl] at hi hc
        apply hC
        refine Finset.univ_subset_iff.1 (hc ▸ ?_)
        unfold Lineage.coalesce at hi ⊢
        simp only at hi ⊢
        rw [mem_union] at hi
        by_cases hu : i ∈ s.lins[p].sites <;> by_cases hv : i ∈ s.lins[q].sites
        · simp only [hu, hv, ite_true, Phylogenetics.TimedTree.leafSet_join]
          exact union_subset (hsub _ (List.getElem_mem hp) i hu)
            (hsub _ (List.getElem_mem hq) i hv)
        · simp only [hu, hv, ite_true, ite_false]
          exact hsub _ (List.getElem_mem hp) i hu
        · simp only [hu, ite_false]
          exact hsub _ (List.getElem_mem hq) i hv
        · exact absurd hi (by tauto)
  have hv := hs.apply_settle (e := Sum.inl (p, q)) ⟨hpq, hq⟩ t
  rw [show s.apply (Sum.inl (p, q)) t = s.coalesce p q t from rfl, hset] at hv
  refine ⟨hset, hv, fun j => ?_⟩
  rw [State.coalesce_eq hpq hq]
  exact hnf j

/-- A coalescence in a valid state with no recorded tree leaves a valid state with no recorded
tree, before settling. -/
theorem State.coalesce_valid_raw (hs : s.Valid) (hnf : ∀ j, s.found j = none) {p q : ℕ}
    (hpq : p < q) (hq : q < s.lins.length) (t : ℝ) :
    (s.coalesce p q t).Valid ∧ ∀ j, (s.coalesce p q t).found j = none := by
  have hp : p < s.lins.length := by omega
  refine ⟨⟨?_, fun j => ((State.lineageTaxa_forest_apply (e := Sum.inl (p, q)) ⟨hpq, hq⟩ t
    j).nodup_iff).2 (hs.forest j), ?_⟩, ?_⟩
  · intro l hl
    rw [State.coalesce_eq hpq hq] at hl
    rcases List.mem_append.1 hl with hl | hl
    · exact hs.nonempty l (List.mem_of_mem_eraseIdx (List.mem_of_mem_eraseIdx hl))
    · rw [List.mem_singleton.1 hl]
      exact (hs.nonempty _ (List.getElem_mem hp)).mono subset_union_left
  · intro j T hT
    rw [State.coalesce_eq hpq hq] at hT
    simp [hnf j] at hT
  · intro j
    rw [State.coalesce_eq hpq hq]
    exact hnf j

/-- **The configuration after a coalescence**, before settling: the two lineages merge their
atoms. -/
private theorem State.cfg_coalesce_raw (hs : s.Valid) (hnf : ∀ j, s.found j = none) {p q : ℕ}
    (hpq : p < q) (hq : q < s.lins.length) (t : ℝ) :
    (s.coalesce p q t).cfg sp =
      if (s.lins[p].atoms sp).Nonempty ∧ (s.lins[q].atoms sp).Nonempty then
        mergeCfg (s.cfg sp) (min (s.lins[p].label4 sp) (s.lins[q].label4 sp),
          max (s.lins[p].label4 sp) (s.lins[q].label4 sp))
      else s.cfg sp := by
  have hp : p < s.lins.length := by omega
  obtain ⟨hv', hnf'⟩ := State.coalesce_valid_raw hs hnf hpq hq t
  set u := s.lins[p] with hu_def
  set v := s.lins[q] with hv_def
  have humem : u ∈ s.lins := List.getElem_mem hp
  have hvmem : v ∈ s.lins := List.getElem_mem hq
  set E := (s.lins.eraseIdx q).eraseIdx p with hE
  have hperm := hudson_perm_eraseIdx_eraseIdx hpq hq
  have hlins : (s.coalesce p q t).lins = E ++ [u.coalesce v t] := by
    rw [State.coalesce_eq hpq hq]
  have hEs : ∀ w ∈ E, w ∈ s.lins := fun w hw =>
    List.mem_of_mem_eraseIdx (List.mem_of_mem_eraseIdx hw)
  have hmem : ∀ w ∈ s.lins, w = v ∨ w = u ∨ w ∈ E := fun w hw => by
    have := hperm.mem_iff.1 hw
    simpa using this
  -- the atoms of `u` and `v` are disjoint
  have hdisj : Disjoint (u.atoms sp) (v.atoms sp) := by
    rw [Finset.disjoint_left]
    intro a hau hav
    simp only [Lineage.atoms, mem_filter, mem_univ, true_and] at hau hav
    exact absurd (State.pos_eq_of_hasAtom hs hp hq hau hav) (by omega)
  have hcarry : ∀ a, (u.coalesce v t).HasAtom sp a ↔ a ∈ u.atoms sp ∪ v.atoms sp := by
    intro a
    simp [Lineage.atoms, Lineage.hasAtom_coalesce]
  have hwmem : u.coalesce v t ∈ (s.coalesce p q t).lins := by rw [hlins]; simp
  funext a
  by_cases hA : a ∈ u.atoms sp ∪ v.atoms sp
  · -- the atom is on the merged lineage
    have hca := State.cfg_eq_min_atoms (sp := sp) hv' hnf' hwmem ((hcarry a).2 hA)
    rw [hca]
    simp only [Lineage.atoms_coalesce]
    have hsa : ∀ {l : Lineage X 2} (_ : l ∈ s.lins) (ha : a ∈ l.atoms sp),
        s.cfg sp a = (l.atoms sp).min' ⟨a, ha⟩ := fun hl ha =>
      State.cfg_eq_min_atoms hs hnf hl (by simpa [Lineage.atoms] using ha)
    split_ifs with hne
    · obtain ⟨hun, hvn⟩ := hne
      have hlu : u.label4 sp = (u.atoms sp).min' hun := by simp [Lineage.label4, hun]
      have hlv : v.label4 sp = (v.atoms sp).min' hvn := by simp [Lineage.label4, hvn]
      have hmin : (u.atoms sp ∪ v.atoms sp).min' ⟨a, hA⟩ =
          min ((u.atoms sp).min' hun) ((v.atoms sp).min' hvn) := by
        rw [Finset.min'_union hun hvn]
      rw [hmin, mergeCfg, hlu, hlv]
      simp only
      rcases mem_union.1 hA with ha | ha
      · rw [hsa humem ha]
        split_ifs with h
        · rfl
        · rcases le_total ((u.atoms sp).min' hun) ((v.atoms sp).min' hvn) with h' | h'
          · rw [min_eq_left h']
          · rw [max_eq_left h'] at h
            exact absurd rfl h
      · rw [hsa hvmem ha]
        split_ifs with h
        · rfl
        · rcases le_total ((u.atoms sp).min' hun) ((v.atoms sp).min' hvn) with h' | h'
          · rw [max_eq_right h'] at h
            exact absurd rfl h
          · rw [min_eq_right h']
    · rcases mem_union.1 hA with ha | ha
      · have hvn : v.atoms sp = ∅ := by
          by_contra h
          exact hne ⟨⟨a, ha⟩, Finset.ne_empty_iff_nonempty.1 h⟩
        rw [hsa humem ha]
        simp only [hvn, union_empty]
      · have hun : u.atoms sp = ∅ := by
          by_contra h
          exact hne ⟨Finset.ne_empty_iff_nonempty.1 h, ⟨a, ha⟩⟩
        rw [hsa hvmem ha]
        simp only [hun, empty_union]
  · -- the atom is elsewhere: its block does not change
    have hnu : ¬ u.HasAtom sp a := fun h => hA (mem_union_left _ (by simp [Lineage.atoms, h]))
    have hnv : ¬ v.HasAtom sp a := fun h => hA (mem_union_right _ (by simp [Lineage.atoms, h]))
    have hsame : (s.coalesce p q t).cfg sp a = s.cfg sp a := by
      by_cases hw : ∃ w ∈ E, w.HasAtom sp a
      · obtain ⟨w, hwE, hwa⟩ := hw
        rw [State.cfg_eq_min_atoms hv' hnf' (by rw [hlins]; exact List.mem_append_left _ hwE) hwa,
          State.cfg_eq_min_atoms hs hnf (hEs w hwE) hwa]
      · push Not at hw
        rw [State.cfg_eq_self hnf' (fun l hl => by
            rw [hlins] at hl
            rcases List.mem_append.1 hl with hl | hl
            · exact hw l hl
            · rw [List.mem_singleton.1 hl]
              exact fun h => hA ((hcarry a).1 h)),
          State.cfg_eq_self hnf (fun l hl => by
            rcases hmem l hl with rfl | rfl | hl
            · exact hnv
            · exact hnu
            · exact hw l hl)]
    rw [hsame]
    split_ifs with hne
    · rw [mergeCfg]
      simp only
      split_ifs with hb
      swap
      · rfl
      exfalso
      -- the label of `a` would be an atom of `u` or `v`
      have hlab : max (u.label4 sp) (v.label4 sp) ∈ u.atoms sp ∪ v.atoms sp := by
        rcases le_total (u.label4 sp) (v.label4 sp) with h | h
        · rw [max_eq_right h]
          refine mem_union_right _ ?_
          simp only [Lineage.label4, hne.2, dite_true]
          exact min'_mem _ _
        · rw [max_eq_left h]
          refine mem_union_left _ ?_
          simp only [Lineage.label4, hne.1, dite_true]
          exact min'_mem _ _
      rw [← hb] at hlab
      have hmb : s.cfg sp a ∈ s.block sp a := min'_mem _ _
      simp only [State.block, mem_insert, mem_filter, mem_univ, true_and, State.Together,
        State.FoundAtom, hnf, reduceCtorEq, false_and, exists_false, and_false, or_false]
        at hmb
      rcases hmb with h | ⟨l, hl, h1, h2⟩
      · exact hA (h ▸ hlab)
      · rcases mem_union.1 hlab with hl' | hl'
        · have := State.eq_of_hasAtom hs hl humem h2 (by simpa [Lineage.atoms] using hl')
          exact hnu (this ▸ h1)
        · have := State.eq_of_hasAtom hs hl hvmem h2 (by simpa [Lineage.atoms] using hl')
          exact hnv (this ▸ h1)
    · rfl

/-- **The configuration after a coalescence away from the root**: the two lineages merge their
atoms. -/
private theorem State.cfg_coalesce (hs : s.Valid) (hC : C ≠ univ) (hcov : s.Covers C) {p q : ℕ}
    (hpq : p < q) (hq : q < s.lins.length) (t : ℝ) :
    ((s.coalesce p q t).settle).cfg sp =
      if (s.lins[p].atoms sp).Nonempty ∧ (s.lins[q].atoms sp).Nonempty then
        mergeCfg (s.cfg sp) (min (s.lins[p].label4 sp) (s.lins[q].label4 sp),
          max (s.lins[p].label4 sp) (s.lins[q].label4 sp))
      else s.cfg sp := by
  rw [(State.coalesce_facts hs hC hcov hpq hq t).1]
  exact State.cfg_coalesce_raw hs (State.found_eq_none_of_covers hs hC hcov) hpq hq t

end Event

private theorem Lineage.hasAtom_left (l : Lineage X 2) (a : Fin 4) :
    (l.left 0).HasAtom sp a ↔ l.HasAtom sp a ∧ atomSite a = 0 := by
  unfold Lineage.HasAtom Lineage.left
  simp only [mem_filter]
  rcases atomSite_eq_or a with h | h <;> simp [h]

private theorem Lineage.hasAtom_right (l : Lineage X 2) (a : Fin 4) :
    (l.right 0).HasAtom sp a ↔ l.HasAtom sp a ∧ atomSite a = 1 := by
  unfold Lineage.HasAtom Lineage.right
  simp only [mem_filter]
  rcases atomSite_eq_or a with h | h <;> simp [h]

private theorem atomSite_eq_zero_iff (a : Fin 4) : atomSite a = 0 ↔ (a : ℕ) < 2 := by
  unfold atomSite
  split_ifs with h <;> simp [h]

section Event

variable {sp} {s : State X 2} {C : Finset X}

/-- **After a recombination away from the root**: the state is settled already, valid, and with
no recorded tree. -/
private theorem State.recombine_facts (hs : s.Valid) (hC : C ≠ univ) (hcov : s.Covers C) {p : ℕ}
    (hp : p < s.lins.length)
    (hboth : (0 : Fin 2) ∈ s.lins[p].sites ∧ (1 : Fin 2) ∈ s.lins[p].sites) :
    (s.recombine p 0).settle = s.recombine p 0 ∧ (s.recombine p 0).Valid ∧
      ∀ j, (s.recombine p 0).found j = none := by
  have hnf := State.found_eq_none_of_covers hs hC hcov
  have hlmem : s.lins[p] ∈ s.lins := List.getElem_mem hp
  have hset : (s.recombine p 0).settle = s.recombine p 0 := by
    rw [State.recombine_eq hp]
    refine State.settle_eq_self_of ?_ ?_
    · intro l hl
      rcases List.mem_append.1 hl with hl | hl
      · exact hs.nonempty l (List.mem_of_mem_eraseIdx hl)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · exact ⟨0, by simp [Lineage.left, hboth.1]⟩
        · exact ⟨1, by simp [Lineage.right, hboth.2]⟩
    · intro l hl i hi hc
      rcases List.mem_append.1 hl with hl | hl
      · exact State.not_complete_of_covers hC hcov (List.mem_of_mem_eraseIdx hl) hi hc
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · simp only [Lineage.left, mem_filter] at hi
          exact State.not_complete_of_covers hC hcov hlmem hi.1 hc
        · simp only [Lineage.right, mem_filter] at hi
          exact State.not_complete_of_covers hC hcov hlmem hi.1 hc
  have hv := hs.apply_settle (e := Sum.inr (p, 0)) hp 0
  rw [show s.apply (Sum.inr (p, 0)) 0 = s.recombine p 0 from rfl, hset] at hv
  refine ⟨hset, hv, fun j => ?_⟩
  rw [State.recombine_eq hp]
  exact hnf j

/-- **The configuration after a recombination away from the root**: the atoms of the lineage of
each site separate. -/
theorem State.recombine_valid_raw (hs : s.Valid) (hnf : ∀ j, s.found j = none) {p : ℕ}
    (hp : p < s.lins.length)
    (hboth : (0 : Fin 2) ∈ s.lins[p].sites ∧ (1 : Fin 2) ∈ s.lins[p].sites) :
    (s.recombine p 0).Valid ∧ ∀ j, (s.recombine p 0).found j = none := by
  refine ⟨⟨?_, fun j => ((State.lineageTaxa_forest_apply (e := Sum.inr (p, 0)) hp 0
    j).nodup_iff).2 (hs.forest j), ?_⟩, ?_⟩
  · intro l hl
    rw [State.recombine_eq hp] at hl
    rcases List.mem_append.1 hl with hl | hl
    · exact hs.nonempty l (List.mem_of_mem_eraseIdx hl)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact ⟨0, by simp [Lineage.left, hboth.1]⟩
      · exact ⟨1, by simp [Lineage.right, hboth.2]⟩
  · intro j T hT
    rw [State.recombine_eq hp] at hT
    simp [hnf j] at hT
  · intro j
    rw [State.recombine_eq hp]
    exact hnf j

/-- **The configuration after a recombination**, before settling: the atoms of the lineage of
each site separate. -/
private theorem State.cfg_recombine_raw (hs : s.Valid) (hnf : ∀ j, s.found j = none) {p : ℕ}
    (hp : p < s.lins.length)
    (hboth : (0 : Fin 2) ∈ s.lins[p].sites ∧ (1 : Fin 2) ∈ s.lins[p].sites) :
    (s.recombine p 0).cfg sp =
      if (∃ a ∈ s.lins[p].atoms sp, atomSite a = 0) ∧ (∃ a ∈ s.lins[p].atoms sp, atomSite a = 1)
      then splitCfg (s.cfg sp) (s.lins[p].label4 sp) else s.cfg sp := by
  obtain ⟨hv', hnf'⟩ := State.recombine_valid_raw hs hnf hp hboth
  set l := s.lins[p] with hl_def
  have hlmem : l ∈ s.lins := List.getElem_mem hp
  set E := s.lins.eraseIdx p with hE
  have hlins : (s.recombine p 0).lins = E ++ [l.left 0, l.right 0] := by
    rw [State.recombine_eq hp]
  have hEs : ∀ w ∈ E, w ∈ s.lins := fun w hw => List.mem_of_mem_eraseIdx hw
  have hmem : ∀ w ∈ s.lins, w = l ∨ w ∈ E := fun w hw => by
    have := (List.getElem_cons_eraseIdx_perm hp).symm.mem_iff.1 hw
    simpa using this
  have hleft : (l.left 0) ∈ (s.recombine p 0).lins := by rw [hlins]; simp
  have hright : (l.right 0) ∈ (s.recombine p 0).lins := by rw [hlins]; simp
  have hEmem : ∀ w ∈ E, w ∈ (s.recombine p 0).lins := fun w hw => by
    rw [hlins]; exact List.mem_append_left _ hw
  have hsa : ∀ {w : Lineage X 2} (_ : w ∈ s.lins) {a : Fin 4} (ha : w.HasAtom sp a),
      s.cfg sp a = (w.atoms sp).min' ⟨a, by simp [Lineage.atoms, ha]⟩ :=
    fun hw _ ha => State.cfg_eq_min_atoms hs hnf hw ha
  -- the label of `l` is not the label of an atom elsewhere
  have hother : ∀ a, ¬ l.HasAtom sp a → ∀ (h : (l.atoms sp).Nonempty),
      s.cfg sp a ≠ (l.atoms sp).min' h := by
    intro a hna h hb
    have hmb : s.cfg sp a ∈ s.block sp a := min'_mem _ _
    simp only [State.block, mem_insert, mem_filter, mem_univ, true_and, State.Together,
      State.FoundAtom, hnf, reduceCtorEq, false_and, exists_false, and_false, or_false] at hmb
    have hlab : (l.atoms sp).min' h ∈ l.atoms sp := min'_mem _ _
    rw [← hb] at hlab
    simp only [Lineage.atoms, mem_filter, mem_univ, true_and] at hlab
    rcases hmb with h' | ⟨w, hw, h1, h2⟩
    · exact hna (h' ▸ hlab)
    · exact hna ((State.eq_of_hasAtom hs hw hlmem h2 hlab) ▸ h1)
  have hLeft : (l.left 0).atoms sp = (l.atoms sp).filter (atomSite · = 0) := by
    ext b
    simp [Lineage.atoms, Lineage.hasAtom_left]
  have hRight : (l.right 0).atoms sp = (l.atoms sp).filter (atomSite · = 1) := by
    ext b
    simp [Lineage.atoms, Lineage.hasAtom_right]
  have hlt2 : ∀ b, atomSite b = 1 → ¬ (b : ℕ) < 2 := fun b h hb => by
    rw [(atomSite_eq_zero_iff b).2 hb] at h
    exact absurd h (by decide)
  funext a
  by_cases hla : l.HasAtom sp a
  · have hal : a ∈ l.atoms sp := by simp [Lineage.atoms, hla]
    have hne : (l.atoms sp).Nonempty := ⟨a, hal⟩
    by_cases ha0 : atomSite a = 0
    · have hla' : (l.left 0).HasAtom sp a := (Lineage.hasAtom_left sp l a).2 ⟨hla, ha0⟩
      rw [State.cfg_eq_min_atoms hv' hnf' hleft hla']
      -- the smallest atom of `l` is of the first site
      have hmin0 : atomSite ((l.atoms sp).min' hne) = 0 := by
        rw [atomSite_eq_zero_iff]
        exact lt_of_le_of_lt (Fin.le_def.1 (Finset.min'_le _ a hal))
          ((atomSite_eq_zero_iff a).1 ha0)
      have heq : ((l.left 0).atoms sp).min' ⟨a, by simp [Lineage.atoms, hla']⟩ =
          (l.atoms sp).min' hne := by
        refine le_antisymm (Finset.min'_le _ _ ?_) (Finset.min'_subset _ ?_)
        · rw [hLeft, mem_filter]
          exact ⟨min'_mem _ _, hmin0⟩
        · rw [hLeft]
          exact filter_subset _ _
      rw [heq]
      split_ifs with hboth'
      · rw [splitCfg]
        have h2a : ¬ (2 ≤ (a : ℕ)) := by
          have := (atomSite_eq_zero_iff a).1 ha0
          omega
        simp only [Fin.le_def, show ((2 : Fin 4) : ℕ) = 2 from rfl, h2a, false_and, ite_false]
        rw [hsa hlmem hla]
      · rw [hsa hlmem hla]
    · have ha1 : atomSite a = 1 := (atomSite_eq_or a).resolve_left ha0
      have hla' : (l.right 0).HasAtom sp a := (Lineage.hasAtom_right sp l a).2 ⟨hla, ha1⟩
      rw [State.cfg_eq_min_atoms hv' hnf' hright hla']
      split_ifs with hboth'
      · obtain ⟨⟨c, hc, hc0⟩, -⟩ := hboth'
        have hlab : l.label4 sp = (l.atoms sp).min' hne := by simp [Lineage.label4, hne]
        have h2a : 2 ≤ (a : ℕ) := by
          have := hlt2 a ha1
          omega
        rw [splitCfg, hlab, hsa hlmem hla]
        simp only [Fin.le_def, show ((2 : Fin 4) : ℕ) = 2 from rfl, h2a, true_and, ite_true]
        have hmlt : (((l.atoms sp).min' hne : Fin 4) : ℕ) < 2 :=
          lt_of_le_of_lt (Fin.le_def.1 (Finset.min'_le _ c hc)) ((atomSite_eq_zero_iff c).1 hc0)
        by_cases h2 : l.HasAtom sp 2
        · rw [ite_eq_left (show s.cfg sp 2 = (l.atoms sp).min' hne by rw [hsa hlmem h2])]
          refine le_antisymm (Finset.min'_le _ _ ?_) ?_
          · rw [hRight, mem_filter]
            exact ⟨by simp [Lineage.atoms, h2], rfl⟩
          · refine Finset.le_min' _ _ _ fun b hb => ?_
            rw [hRight, mem_filter] at hb
            exact Fin.le_def.2 (by have := hlt2 b hb.2; simp; omega)
        · have hS : (l.right 0).atoms sp = {3} := by
            rw [hRight]
            ext b
            simp only [mem_filter, mem_singleton]
            constructor
            · rintro ⟨hb, hb1⟩
              have := hlt2 b hb1
              have hb2 : b ≠ 2 := fun h => h2 (by simpa [Lineage.atoms, h] using hb)
              fin_cases b <;> simp_all
            · rintro rfl
              have : a = 3 := by
                have := hlt2 a ha1
                have ha2 : a ≠ 2 := fun h => h2 (h ▸ hla)
                fin_cases a <;> simp_all
              subst this
              exact ⟨hal, ha1⟩
          simp only [hS, min'_singleton]
          have hb : s.cfg sp 2 ≠ (l.atoms sp).min' hne := by
            intro hb
            by_cases h2c : ∃ w ∈ s.lins, w.HasAtom sp 2
            · exact hother 2 h2 hne hb
            · push Not at h2c
              rw [State.cfg_eq_self hnf h2c] at hb
              rw [← hb] at hmlt
              exact absurd hmlt (by decide)
          rw [ite_eq_right hb]
      · rw [hsa hlmem hla]
        refine le_antisymm (Finset.min'_subset _ ?_) (Finset.min'_subset _ ?_)
        · intro b hb
          rw [hRight, mem_filter]
          refine ⟨hb, ?_⟩
          rcases atomSite_eq_or b with h | h
          · exact absurd ⟨⟨b, hb, h⟩, ⟨a, hal, ha1⟩⟩ hboth'
          · exact h
        · rw [hRight]
          exact filter_subset _ _
  · -- the atom is elsewhere
    have hsame : (s.recombine p 0).cfg sp a = s.cfg sp a := by
      by_cases hw : ∃ w ∈ E, w.HasAtom sp a
      · obtain ⟨w, hwE, hwa⟩ := hw
        rw [State.cfg_eq_min_atoms hv' hnf' (hEmem w hwE) hwa, hsa (hEs w hwE) hwa]
      · push Not at hw
        rw [State.cfg_eq_self hnf' (fun w hw' => by
            rw [hlins] at hw'
            rcases List.mem_append.1 hw' with hw' | hw'
            · exact hw w hw'
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
              rcases hw' with rfl | rfl
              · exact fun h => hla ((Lineage.hasAtom_left sp l a).1 h).1
              · exact fun h => hla ((Lineage.hasAtom_right sp l a).1 h).1),
          State.cfg_eq_self hnf (fun w hw' => by
            rcases hmem w hw' with rfl | hw'
            · exact hla
            · exact hw w hw')]
    rw [hsame]
    split_ifs with hboth'
    · obtain ⟨⟨c, hc, -⟩, -⟩ := hboth'
      have hne : (l.atoms sp).Nonempty := ⟨c, hc⟩
      have hb : ¬ (2 ≤ a ∧ s.cfg sp a = l.label4 sp) := by
        rintro ⟨-, hb⟩
        exact hother a hla hne (by rw [hb]; simp [Lineage.label4, hne])
      rw [splitCfg, ite_eq_right hb]
    · rfl

/-- **The configuration after a recombination away from the root**: the atoms of the lineage of
each site separate. -/
private theorem State.cfg_recombine (hs : s.Valid) (hC : C ≠ univ) (hcov : s.Covers C) {p : ℕ}
    (hp : p < s.lins.length)
    (hboth : (0 : Fin 2) ∈ s.lins[p].sites ∧ (1 : Fin 2) ∈ s.lins[p].sites) :
    ((s.recombine p 0).settle).cfg sp =
      if (∃ a ∈ s.lins[p].atoms sp, atomSite a = 0) ∧ (∃ a ∈ s.lins[p].atoms sp, atomSite a = 1)
      then splitCfg (s.cfg sp) (s.lins[p].label4 sp) else s.cfg sp := by
  rw [(State.recombine_facts hs hC hcov hp hboth).1]
  exact State.cfg_recombine_raw hs (State.found_eq_none_of_covers hs hC hcov) hp hboth

end Event

/-! ### Labels and the moves of the chain -/

open Classical in
/-- The atoms carried by the lineages of a state. -/
def State.active (s : State X 2) : Finset (Fin 4) :=
  univ.filter fun a => ∃ l ∈ s.lins, l.HasAtom sp a

/-- The lineage has an atom of each site. -/
def Lineage.BothAtoms (l : Lineage X 2) : Prop :=
  (∃ a ∈ l.atoms sp, atomSite a = 0) ∧ ∃ a ∈ l.atoms sp, atomSite a = 1

instance (l : Lineage X 2) : Decidable (l.BothAtoms sp) := by
  unfold Lineage.BothAtoms
  infer_instance

/-- The two-element sets of a finite set of labels are the pairs `l < l'` of them. -/
private theorem sum_powersetCard_two {M : Type*} [AddCommMonoid M] (S : Finset (Fin 4))
    (g : Fin 4 × Fin 4 → M) :
    ∑ P ∈ S.powersetCard 2, (if h : P.Nonempty then g (P.min' h, P.max' h) else 0) =
      ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 < p.2), g p := by
  have hpair : ∀ P ∈ S.powersetCard 2, ∃ x y, x < y ∧ P = {x, y} := by
    intro P hP
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 (mem_powersetCard.1 hP).2
    rcases lt_or_gt_of_ne hxy with h | h
    · exact ⟨x, y, h, rfl⟩
    · exact ⟨y, x, h, Finset.pair_comm _ _⟩
  have hmin : ∀ x y : Fin 4, x < y → ({x, y} : Finset (Fin 4)).min' (by simp) = x := fun x y h =>
    le_antisymm (Finset.min'_le _ _ (by simp)) (Finset.le_min' _ _ _ fun z hz => by
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact le_rfl
      · exact h.le)
  have hmax : ∀ x y : Fin 4, x < y → ({x, y} : Finset (Fin 4)).max' (by simp) = y := fun x y h =>
    le_antisymm (Finset.max'_le _ _ _ fun z hz => by
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact h.le
      · exact le_rfl) (Finset.le_max' _ _ (by simp))
  refine Finset.sum_nbij' (fun P => if h : P.Nonempty then (P.min' h, P.max' h) else (0, 0))
    (fun p => {p.1, p.2}) ?_ ?_ ?_ ?_ ?_
  · intro P hP
    obtain ⟨x, y, hxy, rfl⟩ := hpair P hP
    have hsub := (mem_powersetCard.1 hP).1
    simp only [mem_filter, mem_product, insert_nonempty, dite_true, hmin x y hxy, hmax x y hxy]
    exact ⟨⟨hsub (by simp), hsub (by simp)⟩, hxy⟩
  · intro p hp
    simp only [mem_filter, mem_product] at hp
    simp only [mem_powersetCard]
    exact ⟨insert_subset hp.1.1 (singleton_subset_iff.2 hp.1.2), card_pair hp.2.ne⟩
  · intro P hP
    obtain ⟨x, y, hxy, rfl⟩ := hpair P hP
    simp [hmin x y hxy, hmax x y hxy]
  · intro p hp
    simp only [mem_filter, mem_product] at hp
    simp [hmin _ _ hp.2, hmax _ _ hp.2]
  · intro P hP
    obtain ⟨x, y, hxy, rfl⟩ := hpair P hP
    simp

section Labels

variable {sp} {s : State X 2}

private theorem State.label4_eq (hs : s.Valid) (hnf : ∀ j, s.found j = none) {l : Lineage X 2}
    (hl : l ∈ s.lins) (hne : (l.atoms sp).Nonempty) :
    s.cfg sp (l.label4 sp) = l.label4 sp := by
  have hm : l.label4 sp ∈ l.atoms sp := by
    simp only [Lineage.label4, hne, dite_true]
    exact min'_mem _ _
  have hm' : l.HasAtom sp (l.label4 sp) := by simpa [Lineage.atoms] using hm
  rw [State.cfg_eq_min_atoms hs hnf hl hm']
  simp [Lineage.label4, hne]

/-- **The labels of the lineages with atoms** are the active atoms that label themselves. -/
private theorem State.labels_eq (hs : s.Valid) (hnf : ∀ j, s.found j = none) :
    ((s.lins.filter fun l => decide (l.atoms sp).Nonempty).map (Lineage.label4 sp)).toFinset =
      univ.filter fun a => a ∈ s.active sp ∧ s.cfg sp a = a := by
  ext a
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq, mem_filter,
    mem_univ, true_and, State.active]
  constructor
  · rintro ⟨l, ⟨hl, hne⟩, rfl⟩
    have hm : l.label4 sp ∈ l.atoms sp := by
      simp only [Lineage.label4, hne, dite_true]
      exact min'_mem _ _
    exact ⟨⟨l, hl, by simpa [Lineage.atoms] using hm⟩, State.label4_eq hs hnf hl hne⟩
  · rintro ⟨⟨l, hl, ha⟩, hself⟩
    have hne : (l.atoms sp).Nonempty := ⟨a, by simp [Lineage.atoms, ha]⟩
    refine ⟨l, ⟨hl, hne⟩, ?_⟩
    rw [State.cfg_eq_min_atoms hs hnf hl ha] at hself
    simp only [Lineage.label4, hne, dite_true]
    exact hself

/-- The labels of the lineages with atoms are distinct. -/
private theorem State.nodup_label4 (hs : s.Valid) :
    ((s.lins.filter fun l => decide (l.atoms sp).Nonempty).map (Lineage.label4 sp)).Nodup := by
  have hpw : s.lins.Pairwise fun l l' => (l.atoms sp).Nonempty → (l'.atoms sp).Nonempty →
      l.label4 sp ≠ l'.label4 sp := by
    rw [List.pairwise_iff_getElem]
    intro p q hp hq hpq hne hne' he
    have hm : s.lins[p].label4 sp ∈ s.lins[p].atoms sp := by
      simp only [Lineage.label4, hne, dite_true]
      exact min'_mem _ _
    have hm' : s.lins[q].label4 sp ∈ s.lins[q].atoms sp := by
      simp only [Lineage.label4, hne', dite_true]
      exact min'_mem _ _
    rw [he] at hm
    have := State.pos_eq_of_hasAtom hs hp hq (a := s.lins[q].label4 sp)
      (by simpa [Lineage.atoms] using hm) (by simpa [Lineage.atoms] using hm')
    omega
  have := (hpw.filter fun l => decide (l.atoms sp).Nonempty).imp_of_mem (S := fun l l' =>
    l.label4 sp ≠ l'.label4 sp) fun hl hl' h =>
      h (by simpa using List.of_mem_filter hl) (by simpa using List.of_mem_filter hl')
  exact List.pairwise_map.2 this

/-- **The merges of the chain are the pairs of labels of the lineages with atoms.** -/
private theorem State.mergePairs_eq (hs : s.Valid) (hnf : ∀ j, s.found j = none) :
    mergePairs (s.active sp) (s.cfg sp) =
      (((s.lins.filter fun l => decide (l.atoms sp).Nonempty).map (Lineage.label4 sp)).toFinset
        ×ˢ ((s.lins.filter fun l => decide (l.atoms sp).Nonempty).map
          (Lineage.label4 sp)).toFinset).filter (fun p => p.1 < p.2) := by
  rw [State.labels_eq hs hnf]
  ext p
  simp only [mergePairs, mem_filter, mem_univ, true_and, mem_product]
  tauto

/-- **The splits of the chain are the labels of the lineages with atoms of both sites.** -/
private theorem State.splitLabels_eq (hs : s.Valid) (hnf : ∀ j, s.found j = none) :
    splitLabels (s.active sp) (s.cfg sp) =
      ((s.lins.filter fun l => decide (l.BothAtoms sp)).map (Lineage.label4 sp)).toFinset := by
  ext lab
  simp only [splitLabels, mem_filter, mem_univ, true_and, List.mem_toFinset, List.mem_map,
    List.mem_filter, decide_eq_true_eq, State.active]
  have hlt2 : ∀ b, atomSite b = 1 → ¬ (b : ℕ) < 2 := fun b h hb => by
    rw [(atomSite_eq_zero_iff b).2 hb] at h
    exact absurd h (by decide)
  constructor
  · rintro ⟨hlt, hself, ⟨l, hl, hla⟩, h23⟩
    have hne : (l.atoms sp).Nonempty := ⟨lab, by simp [Lineage.atoms, hla]⟩
    have hlab : l.label4 sp = lab := by
      rw [State.cfg_eq_min_atoms hs hnf hl hla] at hself
      simp only [Lineage.label4, hne, dite_true]
      exact hself
    refine ⟨l, ⟨hl, ⟨lab, by simp [Lineage.atoms, hla], (atomSite_eq_zero_iff lab).2 hlt⟩, ?_⟩,
      hlab⟩
    -- an atom of the second site on `l`
    have key : ∀ c : Fin 4, 2 ≤ (c : ℕ) → s.cfg sp c = lab → l.HasAtom sp c := by
      intro c hc hcl
      by_cases hcc : ∃ w ∈ s.lins, w.HasAtom sp c
      · obtain ⟨w, hw, hwc⟩ := hcc
        have hmb : s.cfg sp c ∈ w.atoms sp := by
          rw [State.cfg_eq_min_atoms hs hnf hw hwc]
          exact min'_mem _ _
        rw [hcl] at hmb
        have := State.eq_of_hasAtom hs hl hw hla (by simpa [Lineage.atoms] using hmb)
        exact this ▸ hwc
      · push Not at hcc
        rw [State.cfg_eq_self hnf hcc] at hcl
        exact absurd (hcl ▸ hlt) (by omega)
    rcases h23 with h | h
    · exact ⟨2, by simp [Lineage.atoms, key 2 (by decide) h], by decide⟩
    · exact ⟨3, by simp [Lineage.atoms, key 3 (by decide) h], by decide⟩
  · rintro ⟨l, ⟨hl, ⟨c, hc, hc0⟩, ⟨d, hd, hd1⟩⟩, rfl⟩
    have hne : (l.atoms sp).Nonempty := ⟨c, hc⟩
    have hm : l.label4 sp ∈ l.atoms sp := by
      simp only [Lineage.label4, hne, dite_true]
      exact min'_mem _ _
    have hlt : l.label4 sp < 2 := by
      have hle : l.label4 sp ≤ c := by
        simp only [Lineage.label4, hne, dite_true]
        exact Finset.min'_le _ _ hc
      exact lt_of_le_of_lt (Fin.le_def.1 hle) ((atomSite_eq_zero_iff c).1 hc0)
    refine ⟨hlt, State.label4_eq hs hnf hl hne, ⟨l, hl, by simpa [Lineage.atoms] using hm⟩, ?_⟩
    have hdl : s.cfg sp d = l.label4 sp := by
      rw [State.cfg_eq_min_atoms hs hnf hl (by simpa [Lineage.atoms] using hd)]
      simp [Lineage.label4, hne]
    have hd23 : d = 2 ∨ d = 3 := by
      have := hlt2 d hd1
      fin_cases d <;> simp_all
    rcases hd23 with rfl | rfl
    · exact Or.inl hdl
    · exact Or.inr hdl

end Labels

/-! ### The events of a state through its configuration -/

private theorem min'_pair (x y : Fin 4) : ({x, y} : Finset (Fin 4)).min' (by simp) = min x y := by
  rw [Finset.min'_insert _ _ (by simp), min'_singleton, min_comm]

private theorem max'_pair (x y : Fin 4) : ({x, y} : Finset (Fin 4)).max' (by simp) = max x y := by
  rw [Finset.max'_insert _ _ (by simp), max'_singleton, max_comm]

section Push

variable {sp} {s : State X 2} {C : Finset X}

/-- The number of merges of the chain is the number of pairs of lineages with atoms. -/
private theorem State.card_mergePairs (hs : s.Valid) (hnf : ∀ j, s.found j = none) :
    (mergePairs (s.active sp) (s.cfg sp)).card =
      (s.lins.filter fun l => decide (l.atoms sp).Nonempty).length.choose 2 := by
  rw [State.mergePairs_eq hs hnf]
  set S := ((s.lins.filter fun l => decide (l.atoms sp).Nonempty).map (Lineage.label4 sp)).toFinset
  have h := sum_powersetCard_two (M := ℕ) S fun _ => 1
  have h1 : ∑ P ∈ S.powersetCard 2, (if h : P.Nonempty then (fun _ => 1) (P.min' h, P.max' h)
      else 0) = (S.powersetCard 2).card := by
    rw [card_eq_sum_ones]
    refine Finset.sum_congr rfl fun P hP => ?_
    have : P.Nonempty := Finset.card_pos.1 (by rw [(mem_powersetCard.1 hP).2]; norm_num)
    simp [this]
  rw [h1, card_powersetCard, ← card_eq_sum_ones] at h
  rw [← h, List.toFinset_card_of_nodup (State.nodup_label4 hs), List.length_map]

/-- **The events of a state, read through its configuration, are the moves of the chain**, away
from the root: the coalescences of two lineages with atoms are its merges, the recombinations of a
lineage with atoms of both sites its splits, and the other events leave the configuration. -/
theorem State.sum_events_cfg {R : ℝ} (hs : s.Valid) (hC : C ≠ univ) (hcov : s.Covers C)
    (t : ℝ) (Q : Cfg → ℝ) :
    ((events (fun _ => R) s).map fun p => p.2 * Q (((s.apply p.1 t).settle).cfg sp)).sum =
      jumps (s.active sp) R Q (s.cfg sp) +
        (rate (fun _ => R) s - evRate (s.active sp) R (s.cfg sp)) * Q (s.cfg sp) := by
  have hnf := State.found_eq_none_of_covers hs hC hcov
  set b := s.cfg sp with hb
  set n := s.lins.length with hn
  set c : Lineage X 2 → Bool := fun l => decide (l.atoms sp).Nonempty with hc
  set m := (s.lins.filter c).length with hm
  have hmn : m ≤ n := List.length_filter_le _ _
  have hchoose : m.choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 hmn
  -- the coalescences
  have hcoal : ((lineagePairs n).map fun pq : ℕ × ℕ =>
      (1 : ℝ) * Q (((s.apply (Sum.inl pq) t).settle).cfg sp)).sum =
      ∑ p ∈ mergePairs (s.active sp) b, Q (mergeCfg b p) +
        ((n.choose 2 - m.choose 2 : ℕ) : ℝ) * Q b := by
    have h := hudson_sum_pairs_label s.lins c (Lineage.label4 sp) (State.nodup_label4 hs)
      (fun pq : ℕ × ℕ => (1 : ℝ) * Q (((s.apply (Sum.inl pq) t).settle).cfg sp))
      (fun P => if h : P.Nonempty then Q (mergeCfg b (P.min' h, P.max' h)) else 0) (Q b)
      (fun p q hpq hq => by
        simp only [one_mul]
        rw [show s.apply (Sum.inl (p, q)) t = s.coalesce p q t from rfl,
          State.cfg_coalesce hs hC hcov hpq hq t]
        simp only [hc, decide_eq_true_eq]
        split_ifs with h1 h2
        · simp only [min'_pair, max'_pair]
          rfl
        · exact absurd (insert_nonempty _ _) h2
        · rfl)
    rw [h, sum_powersetCard_two _ (fun p => Q (mergeCfg b p)), ← State.mergePairs_eq hs hnf,
      nsmul_eq_mul]
  -- the recombinations
  have hbreaks : ∀ l : Lineage X 2, (l.breaks.map fun _ => R) =
      if (0 : Fin 2) ∈ l.sites ∧ (1 : Fin 2) ∈ l.sites then [R] else [] := by
    intro l
    rw [Lineage.breaks_two]
    split_ifs <;> rfl
  have hrec : ((recombEvents (fun _ => R) s).map fun p =>
      p.2 * Q (((s.apply p.1 t).settle).cfg sp)).sum =
      (s.lins.map fun l => if (0 : Fin 2) ∈ l.sites ∧ (1 : Fin 2) ∈ l.sites then
        R * Q (if l.BothAtoms sp then splitCfg b (l.label4 sp) else b) else 0).sum := by
    unfold recombEvents
    rw [List.map_flatMap, hudson_sum_flatMap]
    conv_rhs => rw [← List.zipIdx_map_fst 0 s.lins, List.map_map]
    congr 1
    refine List.map_congr_left fun la hla => ?_
    obtain ⟨hlt, hl⟩ := List.mem_zipIdx' hla
    simp only [Function.comp_apply, List.map_map]
    rw [Lineage.breaks_two]
    by_cases hboth : (0 : Fin 2) ∈ la.1.sites ∧ (1 : Fin 2) ∈ la.1.sites
    · rw [ite_eq_left hboth, ite_eq_left hboth]
      simp only [List.map_cons, List.map_nil, Function.comp_apply, List.sum_cons,
        List.sum_nil, add_zero]
      rw [show s.apply (Sum.inr (la.2, 0)) t = s.recombine la.2 0 from rfl]
      have hboth' : (0 : Fin 2) ∈ s.lins[la.2].sites ∧ (1 : Fin 2) ∈ s.lins[la.2].sites := by
        rw [← hl]; exact hboth
      rw [State.cfg_recombine hs hC hcov hlt hboth', ← hl]
      by_cases hB : la.1.BothAtoms sp
      · rw [ite_eq_left hB, ite_eq_left (show (∃ a ∈ la.1.atoms sp, atomSite a = 0) ∧
          (∃ a ∈ la.1.atoms sp, atomSite a = 1) from hB)]
      · rw [ite_eq_right hB, ite_eq_right (show ¬ ((∃ a ∈ la.1.atoms sp, atomSite a = 0) ∧
          (∃ a ∈ la.1.atoms sp, atomSite a = 1)) from hB)]
    · rw [ite_eq_right hboth, ite_eq_right hboth]
      rfl
  have hrate_rec : ((recombEvents (fun _ => R) s).map Prod.snd).sum =
      (s.lins.map fun l => if (0 : Fin 2) ∈ l.sites ∧ (1 : Fin 2) ∈ l.sites then R else 0).sum
      := by
    unfold recombEvents
    rw [List.map_flatMap, hudson_sum_flatMap]
    conv_rhs => rw [← List.zipIdx_map_fst 0 s.lins, List.map_map]
    congr 1
    refine List.map_congr_left fun la _ => ?_
    simp only [Function.comp_apply, List.map_map]
    rw [Lineage.breaks_two]
    split_ifs <;> simp
  have hBA : ∀ l : Lineage X 2, l.BothAtoms sp →
      (0 : Fin 2) ∈ l.sites ∧ (1 : Fin 2) ∈ l.sites := by
    rintro l ⟨⟨a, ha, ha0⟩, ⟨a', ha', ha1⟩⟩
    simp only [Lineage.atoms, mem_filter, mem_univ, true_and] at ha ha'
    exact ⟨ha0 ▸ ha.1, ha1 ▸ ha'.1⟩
  have hsplit : ∀ l : Lineage X 2,
      (if (0 : Fin 2) ∈ l.sites ∧ (1 : Fin 2) ∈ l.sites then
        R * Q (if l.BothAtoms sp then splitCfg b (l.label4 sp) else b) else 0) =
      (if l.BothAtoms sp then R * Q (splitCfg b (l.label4 sp)) else 0) +
        (if (0 : Fin 2) ∈ l.sites ∧ (1 : Fin 2) ∈ l.sites then R * Q b else 0) -
        (if l.BothAtoms sp then R * Q b else 0) := by
    intro l
    by_cases hB : l.BothAtoms sp
    · simp [hB, hBA l hB]
    · by_cases h2 : (0 : Fin 2) ∈ l.sites ∧ (1 : Fin 2) ∈ l.sites <;> simp [hB, h2]
  -- the labels of the lineages with atoms of both sites
  have hndB : ((s.lins.filter fun l => decide (l.BothAtoms sp)).map (Lineage.label4 sp)).Nodup := by
    refine (State.nodup_label4 hs).sublist (List.Sublist.map _ ?_)
    have : s.lins.filter (fun l => decide (l.BothAtoms sp)) =
        (s.lins.filter c).filter (fun l => decide (l.BothAtoms sp)) := by
      rw [List.filter_filter]
      congr 1
      funext l
      simp only [hc]
      by_cases hB : l.BothAtoms sp
      · have hne : (l.atoms sp).Nonempty := by
          obtain ⟨⟨a, ha, -⟩, -⟩ := hB
          exact ⟨a, ha⟩
        simp [hB, hne]
      · simp [hB]
    rw [this]
    exact List.filter_sublist
  have hfilt : ∀ (P : Lineage X 2 → Prop) [DecidablePred P] (g : Lineage X 2 → ℝ),
      (s.lins.map fun l => if P l then g l else 0).sum =
        ((s.lins.filter fun l => decide (P l)).map g).sum := by
    intro P _ g
    rw [hudson_sum_map_filter_eq]
    simp only [decide_eq_true_eq]
  have hsumB : (s.lins.map fun l => if l.BothAtoms sp then R * Q (splitCfg b (l.label4 sp))
      else 0).sum = R * ∑ lab ∈ splitLabels (s.active sp) b, Q (splitCfg b lab) := by
    rw [hfilt (fun l => l.BothAtoms sp) (fun l => R * Q (splitCfg b (l.label4 sp))),
      List.sum_map_mul_left, State.splitLabels_eq hs hnf, List.sum_toFinset _ hndB, List.map_map]
    rfl
  have hcardB : (splitLabels (s.active sp) b).card =
      (s.lins.filter fun l => decide (l.BothAtoms sp)).length := by
    rw [State.splitLabels_eq hs hnf, List.toFinset_card_of_nodup hndB, List.length_map]
  have hcount : ∀ (P : Lineage X 2 → Prop) [DecidablePred P] (x : ℝ),
      (s.lins.map fun l => if P l then x else 0).sum =
        (s.lins.filter fun l => decide (P l)).length * x := by
    intro P _ x
    rw [hfilt P (fun _ => x), List.map_const', List.sum_replicate, nsmul_eq_mul]
  -- assembling
  rw [events_eq_append, List.map_append, List.sum_append, List.map_map]
  have e1 : ((fun p : Event × ℝ => p.2 * Q (((s.apply p.1 t).settle).cfg sp)) ∘
      fun p : ℕ × ℕ => ((Sum.inl p : Event), (1 : ℝ))) =
      fun pq : ℕ × ℕ => (1 : ℝ) * Q (((s.apply (Sum.inl pq) t).settle).cfg sp) := rfl
  have hlin3 : ∀ (f g h : Lineage X 2 → ℝ) (L : List (Lineage X 2)),
      (L.map fun l => f l + g l - h l).sum = (L.map f).sum + (L.map g).sum - (L.map h).sum := by
    intro f g h L
    induction L with
    | nil => simp
    | cons a L ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  have hlin : (s.lins.map fun l =>
      (if l.BothAtoms sp then R * Q (splitCfg b (l.label4 sp)) else 0) +
        (if (0 : Fin 2) ∈ l.sites ∧ (1 : Fin 2) ∈ l.sites then R * Q b else 0) -
        (if l.BothAtoms sp then R * Q b else 0)).sum =
      (s.lins.map fun l => if l.BothAtoms sp then R * Q (splitCfg b (l.label4 sp)) else 0).sum +
        (s.lins.map fun l => if (0 : Fin 2) ∈ l.sites ∧ (1 : Fin 2) ∈ l.sites then R * Q b
          else 0).sum -
        (s.lins.map fun l => if l.BothAtoms sp then R * Q b else 0).sum := hlin3 _ _ _ _
  rw [e1, hcoal, hrec, List.map_congr_left fun l _ => hsplit l, hlin, hsumB, hcount, hcount,
    rate_eq_add, hrate_rec, hcount]
  unfold jumps evRate
  rw [State.card_mergePairs hs hnf, hcardB, Nat.cast_sub hchoose]
  simp only [hm, hn, hc]
  ring

/-- **The events of a state with no recorded tree, read through the configuration before
settling, are the moves of the chain.** -/
theorem State.sum_events_cfg_raw {R : ℝ} (hs : s.Valid) (hnf : ∀ j, s.found j = none)
    (t : ℝ) (Q : Cfg → ℝ) :
    ((events (fun _ => R) s).map fun p => p.2 * Q ((s.apply p.1 t).cfg sp)).sum =
      jumps (s.active sp) R Q (s.cfg sp) +
        (rate (fun _ => R) s - evRate (s.active sp) R (s.cfg sp)) * Q (s.cfg sp) := by
  set b := s.cfg sp with hb
  set n := s.lins.length with hn
  set c : Lineage X 2 → Bool := fun l => decide (l.atoms sp).Nonempty with hc
  set m := (s.lins.filter c).length with hm
  have hmn : m ≤ n := List.length_filter_le _ _
  have hchoose : m.choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 hmn
  -- the coalescences
  have hcoal : ((lineagePairs n).map fun pq : ℕ × ℕ =>
      (1 : ℝ) * Q ((s.apply (Sum.inl pq) t).cfg sp)).sum =
      ∑ p ∈ mergePairs (s.active sp) b, Q (mergeCfg b p) +
        ((n.choose 2 - m.choose 2 : ℕ) : ℝ) * Q b := by
    have h := hudson_sum_pairs_label s.lins c (Lineage.label4 sp) (State.nodup_label4 hs)
      (fun pq : ℕ × ℕ => (1 : ℝ) * Q ((s.apply (Sum.inl pq) t).cfg sp))
      (fun P => if h : P.Nonempty then Q (mergeCfg b (P.min' h, P.max' h)) else 0) (Q b)
      (fun p q hpq hq => by
        simp only [one_mul]
        rw [show s.apply (Sum.inl (p, q)) t = s.coalesce p q t from rfl,
          State.cfg_coalesce_raw hs hnf hpq hq t]
        simp only [hc, decide_eq_true_eq]
        split_ifs with h1 h2
        · simp only [min'_pair, max'_pair]
          rfl
        · exact absurd (insert_nonempty _ _) h2
        · rfl)
    rw [h, sum_powersetCard_two _ (fun p => Q (mergeCfg b p)), ← State.mergePairs_eq hs hnf,
      nsmul_eq_mul]
  -- the recombinations
  have hbreaks : ∀ l : Lineage X 2, (l.breaks.map fun _ => R) =
      if (0 : Fin 2) ∈ l.sites ∧ (1 : Fin 2) ∈ l.sites then [R] else [] := by
    intro l
    rw [Lineage.breaks_two]
    split_ifs <;> rfl
  have hrec : ((recombEvents (fun _ => R) s).map fun p =>
      p.2 * Q ((s.apply p.1 t).cfg sp)).sum =
      (s.lins.map fun l => if (0 : Fin 2) ∈ l.sites ∧ (1 : Fin 2) ∈ l.sites then
        R * Q (if l.BothAtoms sp then splitCfg b (l.label4 sp) else b) else 0).sum := by
    unfold recombEvents
    rw [List.map_flatMap, hudson_sum_flatMap]
    conv_rhs => rw [← List.zipIdx_map_fst 0 s.lins, List.map_map]
    congr 1
    refine List.map_congr_left fun la hla => ?_
    obtain ⟨hlt, hl⟩ := List.mem_zipIdx' hla
    simp only [Function.comp_apply, List.map_map]
    rw [Lineage.breaks_two]
    by_cases hboth : (0 : Fin 2) ∈ la.1.sites ∧ (1 : Fin 2) ∈ la.1.sites
    · rw [ite_eq_left hboth, ite_eq_left hboth]
      simp only [List.map_cons, List.map_nil, Function.comp_apply, List.sum_cons,
        List.sum_nil, add_zero]
      rw [show s.apply (Sum.inr (la.2, 0)) t = s.recombine la.2 0 from rfl]
      have hboth' : (0 : Fin 2) ∈ s.lins[la.2].sites ∧ (1 : Fin 2) ∈ s.lins[la.2].sites := by
        rw [← hl]; exact hboth
      rw [State.cfg_recombine_raw hs hnf hlt hboth', ← hl]
      by_cases hB : la.1.BothAtoms sp
      · rw [ite_eq_left hB, ite_eq_left (show (∃ a ∈ la.1.atoms sp, atomSite a = 0) ∧
          (∃ a ∈ la.1.atoms sp, atomSite a = 1) from hB)]
      · rw [ite_eq_right hB, ite_eq_right (show ¬ ((∃ a ∈ la.1.atoms sp, atomSite a = 0) ∧
          (∃ a ∈ la.1.atoms sp, atomSite a = 1)) from hB)]
    · rw [ite_eq_right hboth, ite_eq_right hboth]
      rfl
  have hrate_rec : ((recombEvents (fun _ => R) s).map Prod.snd).sum =
      (s.lins.map fun l => if (0 : Fin 2) ∈ l.sites ∧ (1 : Fin 2) ∈ l.sites then R else 0).sum
      := by
    unfold recombEvents
    rw [List.map_flatMap, hudson_sum_flatMap]
    conv_rhs => rw [← List.zipIdx_map_fst 0 s.lins, List.map_map]
    congr 1
    refine List.map_congr_left fun la _ => ?_
    simp only [Function.comp_apply, List.map_map]
    rw [Lineage.breaks_two]
    split_ifs <;> simp
  have hBA : ∀ l : Lineage X 2, l.BothAtoms sp →
      (0 : Fin 2) ∈ l.sites ∧ (1 : Fin 2) ∈ l.sites := by
    rintro l ⟨⟨a, ha, ha0⟩, ⟨a', ha', ha1⟩⟩
    simp only [Lineage.atoms, mem_filter, mem_univ, true_and] at ha ha'
    exact ⟨ha0 ▸ ha.1, ha1 ▸ ha'.1⟩
  have hsplit : ∀ l : Lineage X 2,
      (if (0 : Fin 2) ∈ l.sites ∧ (1 : Fin 2) ∈ l.sites then
        R * Q (if l.BothAtoms sp then splitCfg b (l.label4 sp) else b) else 0) =
      (if l.BothAtoms sp then R * Q (splitCfg b (l.label4 sp)) else 0) +
        (if (0 : Fin 2) ∈ l.sites ∧ (1 : Fin 2) ∈ l.sites then R * Q b else 0) -
        (if l.BothAtoms sp then R * Q b else 0) := by
    intro l
    by_cases hB : l.BothAtoms sp
    · simp [hB, hBA l hB]
    · by_cases h2 : (0 : Fin 2) ∈ l.sites ∧ (1 : Fin 2) ∈ l.sites <;> simp [hB, h2]
  -- the labels of the lineages with atoms of both sites
  have hndB : ((s.lins.filter fun l => decide (l.BothAtoms sp)).map (Lineage.label4 sp)).Nodup := by
    refine (State.nodup_label4 hs).sublist (List.Sublist.map _ ?_)
    have : s.lins.filter (fun l => decide (l.BothAtoms sp)) =
        (s.lins.filter c).filter (fun l => decide (l.BothAtoms sp)) := by
      rw [List.filter_filter]
      congr 1
      funext l
      simp only [hc]
      by_cases hB : l.BothAtoms sp
      · have hne : (l.atoms sp).Nonempty := by
          obtain ⟨⟨a, ha, -⟩, -⟩ := hB
          exact ⟨a, ha⟩
        simp [hB, hne]
      · simp [hB]
    rw [this]
    exact List.filter_sublist
  have hfilt : ∀ (P : Lineage X 2 → Prop) [DecidablePred P] (g : Lineage X 2 → ℝ),
      (s.lins.map fun l => if P l then g l else 0).sum =
        ((s.lins.filter fun l => decide (P l)).map g).sum := by
    intro P _ g
    rw [hudson_sum_map_filter_eq]
    simp only [decide_eq_true_eq]
  have hsumB : (s.lins.map fun l => if l.BothAtoms sp then R * Q (splitCfg b (l.label4 sp))
      else 0).sum = R * ∑ lab ∈ splitLabels (s.active sp) b, Q (splitCfg b lab) := by
    rw [hfilt (fun l => l.BothAtoms sp) (fun l => R * Q (splitCfg b (l.label4 sp))),
      List.sum_map_mul_left, State.splitLabels_eq hs hnf, List.sum_toFinset _ hndB, List.map_map]
    rfl
  have hcardB : (splitLabels (s.active sp) b).card =
      (s.lins.filter fun l => decide (l.BothAtoms sp)).length := by
    rw [State.splitLabels_eq hs hnf, List.toFinset_card_of_nodup hndB, List.length_map]
  have hcount : ∀ (P : Lineage X 2 → Prop) [DecidablePred P] (x : ℝ),
      (s.lins.map fun l => if P l then x else 0).sum =
        (s.lins.filter fun l => decide (P l)).length * x := by
    intro P _ x
    rw [hfilt P (fun _ => x), List.map_const', List.sum_replicate, nsmul_eq_mul]
  -- assembling
  rw [events_eq_append, List.map_append, List.sum_append, List.map_map]
  have e1 : ((fun p : Event × ℝ => p.2 * Q ((s.apply p.1 t).cfg sp)) ∘
      fun p : ℕ × ℕ => ((Sum.inl p : Event), (1 : ℝ))) =
      fun pq : ℕ × ℕ => (1 : ℝ) * Q ((s.apply (Sum.inl pq) t).cfg sp) := rfl
  have hlin3 : ∀ (f g h : Lineage X 2 → ℝ) (L : List (Lineage X 2)),
      (L.map fun l => f l + g l - h l).sum = (L.map f).sum + (L.map g).sum - (L.map h).sum := by
    intro f g h L
    induction L with
    | nil => simp
    | cons a L ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  have hlin : (s.lins.map fun l =>
      (if l.BothAtoms sp then R * Q (splitCfg b (l.label4 sp)) else 0) +
        (if (0 : Fin 2) ∈ l.sites ∧ (1 : Fin 2) ∈ l.sites then R * Q b else 0) -
        (if l.BothAtoms sp then R * Q b else 0)).sum =
      (s.lins.map fun l => if l.BothAtoms sp then R * Q (splitCfg b (l.label4 sp)) else 0).sum +
        (s.lins.map fun l => if (0 : Fin 2) ∈ l.sites ∧ (1 : Fin 2) ∈ l.sites then R * Q b
          else 0).sum -
        (s.lins.map fun l => if l.BothAtoms sp then R * Q b else 0).sum := hlin3 _ _ _ _
  rw [e1, hcoal, hrec, List.map_congr_left fun l _ => hsplit l, hlin, hsumB, hcount, hcount,
    rate_eq_add, hrate_rec, hcount]
  unfold jumps evRate
  rw [State.card_mergePairs hs hnf, hcardB, Nat.cast_sub hchoose]
  simp only [hm, hn, hc]
  ring

end Push

end Caster.Hudson
