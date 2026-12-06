module

public import Caster.Hudson.Marginal
public import Caster.Hudson.PairSteps

/-!
# What the laws of a pair of sites see of a state

For two sites `a < a'`, the law of the future of the two sites depends on a state only through its
*pair view* (`pairView a a' s`): the forests of `a` and of `a'`, and the *links*, the pairs of
taxa sets of the trees of `a` and of `a'` carried by one lineage (`pairLinks`). The lineages
carrying `a` or `a'` are the *objects* of the view (`PairView.objs`), each labelled by the taxa
sets of its trees of `a` and of `a'` (`Lineage.label`).

* `PairView.coal`: two objects coalesce: their trees of each site join, and their links merge.
* `PairView.unlink`: a recombination between `a` and `a'` splits a linked object.
* `PairView.rate`: the rate of these moves, `C(n, 2)` for the `n` objects and `R` per link.
-/

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

open Finset MeasureTheory ProbabilityTheory Phylogenetics Wastral
open scoped ENNReal

namespace Caster.Hudson

variable {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}

/-! ### The pair view -/

/-- The pair view: the forests of the two sites, and the links. -/
abbrev PairView (X : Type*) : Type _ :=
  ForestObs X × ForestObs X × Finset (Finset X × Finset X)

/-- The taxa set of the tree of the site `a` of a lineage carrying it. -/
def Lineage.rootAt (l : Lineage X k) (a : Fin k) : Option (Finset X) :=
  if a ∈ l.sites then some (l.tree a).tree.leafSet else none

/-- The label of a lineage: the taxa sets of its trees of `a` and of `a'`. -/
def Lineage.label (a a' : Fin k) (l : Lineage X k) : Option (Finset X) × Option (Finset X) :=
  (l.rootAt a, l.rootAt a')

/-- The lineage carries `a` or `a'`. -/
def carriesPair (a a' : Fin k) (l : Lineage X k) : Bool := decide (a ∈ l.sites ∨ a' ∈ l.sites)

/-- The link of a lineage: the taxa sets of its trees of `a` and of `a'`. -/
def Lineage.link (a a' : Fin k) (l : Lineage X k) : Finset X × Finset X :=
  ((l.tree a).tree.leafSet, (l.tree a').tree.leafSet)

/-- The links of a state: the links of its lineages carrying both `a` and `a'`. -/
def pairLinks (a a' : Fin k) (s : State X k) : Finset (Finset X × Finset X) :=
  ((s.lins.filter (isLinked a a')).map (Lineage.link a a')).toFinset

/-- **The pair view** of a state: the forests of `a` and of `a'`, and the links. -/
def pairView (a a' : Fin k) (s : State X k) : PairView X :=
  (forestObs (s.forest a), forestObs (s.forest a'), pairLinks a a' s)

namespace PairView

/-- The objects of a view: the links, and the trees of each site that are neither linked nor
recorded (a recorded tree holds all the species). -/
def objs (o : PairView X) : Finset (Option (Finset X) × Option (Finset X)) :=
  o.2.2.image (fun p => (some p.1, some p.2)) ∪
    ((o.1.1.1.filter fun c => c ≠ univ ∧ c ∉ o.2.2.image Prod.fst).image fun c => (some c, none)) ∪
    ((o.2.1.1.1.filter fun c => c ≠ univ ∧ c ∉ o.2.2.image Prod.snd).image
      fun c => (none, some c))

/-- The taxa sets of the trees of the first site of a set of objects. -/
def fsts (P : Finset (Option (Finset X) × Option (Finset X))) : Finset (Finset X) :=
  P.biUnion fun x => x.1.toFinset

/-- The taxa sets of the trees of the second site of a set of objects. -/
def snds (P : Finset (Option (Finset X) × Option (Finset X))) : Finset (Finset X) :=
  P.biUnion fun x => x.2.toFinset

/-- **The coalescence of the objects of `P`** at height `t`: the trees of each site carried by
both join, and the new object is linked when it carries both sites and neither of its trees holds
all the species. -/
def coal (o : PairView X) (P : Finset (Option (Finset X) × Option (Finset X))) (t : ℝ) :
    PairView X :=
  (if (fsts P).card = 2 then o.1.merge (fsts P) t else o.1,
    if (snds P).card = 2 then o.2.1.merge (snds P) t else o.2.1,
    (o.2.2.filter fun ℓ => (some ℓ.1, some ℓ.2) ∉ P) ∪
      if (fsts P).Nonempty ∧ (snds P).Nonempty ∧ (fsts P).sup id ≠ univ ∧
          (snds P).sup id ≠ univ then {((fsts P).sup id, (snds P).sup id)} else ∅)

/-- **A recombination between the two sites** of the linked object `ℓ`. -/
def unlink (o : PairView X) (ℓ : Finset X × Finset X) : PairView X := (o.1, o.2.1, o.2.2.erase ℓ)

/-- The rate of the moves of a view: `1` per pair of objects, `R` per link. -/
def rate (R : ℝ) (o : PairView X) : ℝ := ((o.objs.card.choose 2 : ℕ) : ℝ) + R * o.2.2.card

end PairView

/-! ### Lineages of a valid settled state -/

private theorem Lineage.settle_eq_self {l : Lineage X k} (h : ∀ i ∈ l.sites, ¬ l.Complete i) :
    l.settle = l := by
  cases l with
  | mk sites tree =>
    simp only [Lineage.settle, Lineage.mk.injEq, and_true]
    exact Finset.filter_true_of_mem h

/-- In a valid state, the trees of a site carried by two lineages at distinct positions have
disjoint taxa. -/
private theorem State.disjoint_root {s : State X k} (hs : s.Valid) {p q : ℕ} (hpq : p ≠ q)
    (hp : p < s.lins.length) (hq : q < s.lins.length) {j : Fin k} (hjp : j ∈ s.lins[p].sites)
    (hjq : j ∈ s.lins[q].sites) :
    Disjoint (s.lins[p].tree j).tree.leafSet (s.lins[q].tree j).tree.leafSet := by
  wlog h : p < q generalizing p q
  · exact (this hpq.symm hq hp hjq hjp (by omega)).symm
  have h2 := State.perm_forest_lins h hq j
  simp only [Lineage.siteTree, hjp, hjq, ite_true, Option.toList_some, List.cons_append] at h2
  exact (disjoint_leafSet_of_validForest_cons ((hs.forest j).perm h2)
    List.mem_cons_self).symm

/-- A tree of a lineage is in the forest of its site. -/
private theorem State.tree_mem_forest {s : State X k} {l : Lineage X k} (hl : l ∈ s.lins)
    {j : Fin k}
    (hj : j ∈ l.sites) : l.tree j ∈ s.forest j := by
  rw [State.forest_eq]
  refine List.mem_append_left _ (List.mem_filterMap.2 ⟨l, hl, ?_⟩)
  simp [Lineage.siteTree, hj]

/-- In a valid settled state, a tree of a lineage does not hold all the species. -/
private theorem State.root_ne_univ {s : State X k} (hset : s.Settled) {l : Lineage X k}
    (hl : l ∈ s.lins) {j : Fin k} (hj : j ∈ l.sites) : (l.tree j).tree.leafSet ≠ univ :=
  hset l hl j hj

/-- The labels of the lineages carrying `a` or `a'` of a valid state are distinct. -/
private theorem State.nodup_labels {s : State X k} (hs : s.Valid) (a a' : Fin k) :
    ((s.lins.filter (carriesPair a a')).map (Lineage.label a a')).Nodup := by
  have hpw : s.lins.Pairwise fun l l' => carriesPair a a' l → carriesPair a a' l' →
      l.label a a' ≠ l'.label a a' := by
    rw [List.pairwise_iff_getElem]
    intro p q hp hq hpq hcp hcq he
    simp only [carriesPair, decide_eq_true_eq] at hcp hcq
    simp only [Lineage.label, Lineage.rootAt, Prod.mk.injEq] at he
    rcases hcp with ha | ha
    · have hb : a ∈ s.lins[q].sites := by
        by_contra hb
        rw [ite_eq_left ha, ite_eq_right hb] at he
        exact Option.some_ne_none _ he.1
      rw [ite_eq_left ha, ite_eq_left hb, Option.some_inj] at he
      have hd := State.disjoint_root hs (by omega) hp hq ha hb
      rw [he.1] at hd
      obtain ⟨x, hx⟩ := TimedTree.leafSet_nonempty (s.lins[q].tree a).tree
      exact Finset.disjoint_left.1 hd hx hx
    · have hb : a' ∈ s.lins[q].sites := by
        by_contra hb
        rw [ite_eq_left ha, ite_eq_right hb] at he
        exact Option.some_ne_none _ he.2
      rw [ite_eq_left ha, ite_eq_left hb, Option.some_inj] at he
      have hd := State.disjoint_root hs (by omega) hp hq ha hb
      rw [he.2] at hd
      obtain ⟨x, hx⟩ := TimedTree.leafSet_nonempty (s.lins[q].tree a').tree
      exact Finset.disjoint_left.1 hd hx hx
  have := (hpw.filter (carriesPair a a')).imp_of_mem (R := fun l l' =>
    carriesPair a a' l → carriesPair a a' l' → l.label a a' ≠ l'.label a a')
    (S := fun l l' => l.label a a' ≠ l'.label a a') fun hl hl' h =>
      h (List.of_mem_filter hl) (List.of_mem_filter hl')
  exact List.pairwise_map.2 this

/-- Two lineages of a valid state carrying `j` with trees of `j` on the same taxa are equal. -/
private theorem State.eq_of_root_eq {s : State X k} (hs : s.Valid) {l l' : Lineage X k}
    (hl : l ∈ s.lins) (hl' : l' ∈ s.lins) {j : Fin k} (hj : j ∈ l.sites) (hj' : j ∈ l'.sites)
    (he : (l.tree j).tree.leafSet = (l'.tree j).tree.leafSet) : l = l' := by
  obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hl
  obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hl'
  by_contra hne
  have hpq : p ≠ q := fun h => hne (by subst h; rfl)
  have hd := State.disjoint_root hs hpq hp hq hj hj'
  rw [he] at hd
  obtain ⟨x, hx⟩ := TimedTree.leafSet_nonempty (s.lins[q].tree j).tree
  exact Finset.disjoint_left.1 hd hx hx

/-- The taxa sets of the trees of a site: those of the lineages carrying it, and that of the
recorded tree. -/
private theorem State.mem_roots {s : State X k} {j : Fin k} {c : Finset X} :
    c ∈ (forestObs (s.forest j)).1.1 ↔
      (∃ l ∈ s.lins, j ∈ l.sites ∧ (l.tree j).tree.leafSet = c) ∨
        ∃ T, s.found j = some T ∧ T.tree.leafSet = c := by
  simp only [forestObs, List.mem_toFinset, List.mem_map, State.forest_eq, List.mem_append,
    List.mem_filterMap, Lineage.siteTree, Option.mem_toList]
  constructor
  · rintro ⟨T, hT | hT, rfl⟩
    · obtain ⟨l, hl, hlT⟩ := hT
      split_ifs at hlT with hj
      exact Or.inl ⟨l, hl, hj, by rw [Option.some_inj.1 hlT]⟩
    · exact Or.inr ⟨T, hT, rfl⟩
  · rintro (⟨l, hl, hj, rfl⟩ | ⟨T, hT, rfl⟩)
    · exact ⟨l.tree j, Or.inl ⟨l, hl, by simp [hj]⟩, rfl⟩
    · exact ⟨T, Or.inr hT, rfl⟩

theorem mem_pairLinks {a a' : Fin k} {s : State X k} {ℓ : Finset X × Finset X} :
    ℓ ∈ pairLinks a a' s ↔ ∃ l ∈ s.lins, a ∈ l.sites ∧ a' ∈ l.sites ∧ l.link a a' = ℓ := by
  simp only [pairLinks, List.mem_toFinset, List.mem_map, List.mem_filter, isLinked,
    decide_eq_true_eq]
  constructor
  · rintro ⟨l, ⟨hl, ha, ha'⟩, rfl⟩
    exact ⟨l, hl, ha, ha', rfl⟩
  · rintro ⟨l, hl, ha, ha', rfl⟩
    exact ⟨l, ⟨hl, ha, ha'⟩, rfl⟩

/-- **The objects of the view are the labels of the lineages carrying `a` or `a'`.** -/
private theorem State.objs_pairView {s : State X k} (hs : s.Valid) (hset : s.Settled)
    (a a' : Fin k) :
    (pairView a a' s).objs =
      ((s.lins.filter (carriesPair a a')).map (Lineage.label a a')).toFinset := by
  ext ⟨x₁, x₂⟩
  simp only [PairView.objs, pairView, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    List.mem_toFinset, List.mem_map, List.mem_filter, carriesPair, decide_eq_true_eq,
    Lineage.label, Lineage.rootAt, Prod.mk.injEq]
  constructor
  · rintro ((⟨ℓ, hℓ, h1, h2⟩ | ⟨c, ⟨hc, hcu, hcl⟩, h1, h2⟩) | ⟨c, ⟨hc, hcu, hcl⟩, h1, h2⟩)
    · obtain ⟨l, hl, ha, ha', rfl⟩ := mem_pairLinks.1 hℓ
      exact ⟨l, ⟨hl, Or.inl ha⟩, by simp [ha, ← h1, Lineage.link],
        by simp [ha', ← h2, Lineage.link]⟩
    · subst h1 h2
      rcases State.mem_roots.1 hc with ⟨l, hl, ha, rfl⟩ | ⟨T, hT, rfl⟩
      · refine ⟨l, ⟨hl, Or.inl ha⟩, by simp [ha], ?_⟩
        rw [ite_eq_right]
        intro ha'
        exact hcl ⟨l.link a a', mem_pairLinks.2 ⟨l, hl, ha, ha', rfl⟩, rfl⟩
      · exact absurd (hs.found a T hT) hcu
    · subst h1 h2
      rcases State.mem_roots.1 hc with ⟨l, hl, ha', rfl⟩ | ⟨T, hT, rfl⟩
      · refine ⟨l, ⟨hl, Or.inr ha'⟩, ?_, by simp [ha']⟩
        rw [ite_eq_right]
        intro ha
        exact hcl ⟨l.link a a', mem_pairLinks.2 ⟨l, hl, ha, ha', rfl⟩, rfl⟩
      · exact absurd (hs.found a' T hT) hcu
  · rintro ⟨l, ⟨hl, hcar⟩, h1, h2⟩
    subst h1 h2
    by_cases ha : a ∈ l.sites <;> by_cases ha' : a' ∈ l.sites
    · left; left
      exact ⟨l.link a a', mem_pairLinks.2 ⟨l, hl, ha, ha', rfl⟩, by simp [ha, Lineage.link],
        by simp [ha', Lineage.link]⟩
    · left; right
      refine ⟨(l.tree a).tree.leafSet, ⟨State.mem_roots.2 (Or.inl ⟨l, hl, ha, rfl⟩),
        State.root_ne_univ hset hl ha, ?_⟩, by simp [ha], by simp [ha']⟩
      rintro ⟨ℓ, hℓ, he⟩
      obtain ⟨l', hl', ha₂, ha₂', rfl⟩ := mem_pairLinks.1 hℓ
      have := State.eq_of_root_eq hs hl' hl ha₂ ha he
      exact ha' (this ▸ ha₂')
    · right
      refine ⟨(l.tree a').tree.leafSet, ⟨State.mem_roots.2 (Or.inl ⟨l, hl, ha', rfl⟩),
        State.root_ne_univ hset hl ha', ?_⟩, by simp [ha], by simp [ha']⟩
      rintro ⟨ℓ, hℓ, he⟩
      obtain ⟨l', hl', ha₂, ha₂', rfl⟩ := mem_pairLinks.1 hℓ
      have := State.eq_of_root_eq hs hl' hl ha₂' ha' he
      exact ha (this ▸ ha₂)
    · exact absurd hcar (by simp [ha, ha'])

/-- The number of objects of the view is the number of lineages carrying `a` or `a'`. -/
theorem State.card_objs_pairView {s : State X k} (hs : s.Valid) (hset : s.Settled)
    (a a' : Fin k) :
    (pairView a a' s).objs.card = (s.lins.filter (carriesPair a a')).length := by
  rw [State.objs_pairView hs hset, List.toFinset_card_of_nodup (State.nodup_labels hs a a'),
    List.length_map]

/-- The links of the lineages carrying both sites are distinct. -/
private theorem State.nodup_links {s : State X k} (hs : s.Valid) (a a' : Fin k) :
    ((s.lins.filter (isLinked a a')).map (Lineage.link a a')).Nodup := by
  have hpw : s.lins.Pairwise fun l l' => isLinked a a' l → isLinked a a' l' →
      l.link a a' ≠ l'.link a a' := by
    rw [List.pairwise_iff_getElem]
    intro p q hp hq hpq hcp hcq he
    simp only [isLinked, decide_eq_true_eq] at hcp hcq
    simp only [Lineage.link, Prod.mk.injEq] at he
    have hd := State.disjoint_root hs (by omega) hp hq hcp.1 hcq.1
    rw [he.1] at hd
    obtain ⟨x, hx⟩ := TimedTree.leafSet_nonempty (s.lins[q].tree a).tree
    exact Finset.disjoint_left.1 hd hx hx
  have := (hpw.filter (isLinked a a')).imp_of_mem (S := fun l l' =>
    l.link a a' ≠ l'.link a a') fun hl hl' h =>
      h (List.of_mem_filter hl) (List.of_mem_filter hl')
  exact List.pairwise_map.2 this

/-- The number of links is the number of lineages carrying both `a` and `a'`. -/
theorem State.card_pairLinks {s : State X k} (hs : s.Valid) (a a' : Fin k) :
    (pairLinks a a' s).card = s.nLinked a a' := by
  rw [pairLinks, List.toFinset_card_of_nodup (State.nodup_links hs a a'), List.length_map,
    State.nLinked]

/-! ### A coalescence, seen by the pair view -/

/-- **The forest of a site after a coalescence**: the trees of `j` of the two lineages join when
both carry `j`; otherwise the forest is unchanged. -/
private theorem State.forestObs_coalesce {s : State X k} (hs : s.Valid) {p q : ℕ} (hpq : p < q)
    (hq : q < s.lins.length) (t : ℝ) (j : Fin k) :
    forestObs ((s.coalesce p q t).forest j) =
      if j ∈ s.lins[p].sites ∧ j ∈ s.lins[q].sites then
        (forestObs (s.forest j)).merge
          {(s.lins[p].tree j).tree.leafSet, (s.lins[q].tree j).tree.leafSet} t
      else forestObs (s.forest j) := by
  split_ifs with h
  · obtain ⟨hp, hq'⟩ := h
    have hu : s.lins[p].siteTree j = some (s.lins[p].tree j) := by
      simp [Lineage.siteTree, hp]
    have hv : s.lins[q].siteTree j = some (s.lins[q].tree j) := by
      simp [Lineage.siteTree, hq']
    set R := (((s.lins.eraseIdx q).eraseIdx p).filterMap fun l => l.siteTree j) ++
      (s.found j).toList
    have h1 : ((s.coalesce p q t).forest j).Perm
        (R ++ [(s.lins[p].tree j).join (s.lins[q].tree j) t]) := by
      have := State.perm_forest_coalesce hpq hq t j
      rw [hu, hv] at this
      simpa [joinOpt, R, List.append_assoc] using this
    have h2 : (s.forest j).Perm (s.lins[p].tree j :: s.lins[q].tree j :: R) := by
      have := State.perm_forest_lins hpq hq j
      rw [hu, hv] at this
      simp only [Option.toList_some, List.cons_append] at this
      exact this.trans (List.Perm.swap _ _ _)
    have hv2 : ValidForest (s.lins[p].tree j :: s.lins[q].tree j :: R) := (hs.forest j).perm h2
    rw [forestObs_perm h1, forestObs_append_join hv2, ← forestObs_perm h2]
  · have hn : s.lins[p].siteTree j = none ∨ s.lins[q].siteTree j = none := by
      rw [not_and_or] at h
      rcases h with h | h
      · exact Or.inl (by simp [Lineage.siteTree, h])
      · exact Or.inr (by simp [Lineage.siteTree, h])
    exact forestObs_perm (State.perm_forest_coalesce_of_none hpq hq t hn)

/-- The lineages after a coalescence and settling, in a settled state with nonempty materials:
the others, then the new lineage if it carries some site. -/
private theorem State.lins_coalesce_settle {s : State X k} (hs : s.Valid) (hset : s.Settled)
    {p q : ℕ}
    (hpq : p < q) (hq : q < s.lins.length) (t : ℝ) :
    ((s.coalesce p q t).settle).lins = (s.lins.eraseIdx q).eraseIdx p ++
      [(s.lins[p].coalesce s.lins[q] t).settle].filter fun l => l.sites.Nonempty := by
  rw [State.coalesce_eq hpq hq]
  simp only [State.settle, List.map_append, List.filter_append, List.map_cons, List.map_nil]
  congr 1
  have hmem : ∀ l ∈ (s.lins.eraseIdx q).eraseIdx p, l ∈ s.lins := fun l hl =>
    List.mem_of_mem_eraseIdx (List.mem_of_mem_eraseIdx hl)
  rw [List.map_congr_left fun l hl => Lineage.settle_eq_self (hset l (hmem l hl)), List.map_id']
  exact List.filter_eq_self.2 fun l hl => by simpa using hs.nonempty l (hmem l hl)

/-- The tree of a site of a coalesced lineage carrying it holds the union of the taxa. -/
private theorem Lineage.root_coalesce (u v : Lineage X k) (t : ℝ) (j : Fin k)
    (h : j ∈ u.sites ∨ j ∈ v.sites) :
    ((u.coalesce v t).tree j).tree.leafSet =
      ((u.rootAt j).toFinset ∪ (v.rootAt j).toFinset).sup id := by
  simp only [Lineage.coalesce, Lineage.rootAt]
  by_cases hu : j ∈ u.sites <;> by_cases hv : j ∈ v.sites
  · simp [hu, hv, GeneTree.leafSet_node]
  · simp [hu, hv]
  · simp [hu, hv]
  · exact absurd h (by simp [hu, hv])

/-- The first components of two labels. -/
private theorem PairView.fsts_pair (x y : Option (Finset X) × Option (Finset X)) :
    PairView.fsts {x, y} = x.1.toFinset ∪ y.1.toFinset := by
  simp [PairView.fsts, Finset.biUnion_insert]

/-- The second components of two labels. -/
private theorem PairView.snds_pair (x y : Option (Finset X) × Option (Finset X)) :
    PairView.snds {x, y} = x.2.toFinset ∪ y.2.toFinset := by
  simp [PairView.snds, Finset.biUnion_insert]

/-- **The links after a coalescence**: those of the other lineages, and that of the new lineage if
it carries both sites, neither of its trees holding all the species. -/
private theorem State.pairLinks_coalesce_settle {s : State X k} (hs : s.Valid) (hset : s.Settled)
    {p q : ℕ} (hpq : p < q) (hq : q < s.lins.length) (t : ℝ) (a a' : Fin k) :
    pairLinks a a' ((s.coalesce p q t).settle) =
      ((pairLinks a a' s).filter fun ℓ =>
          (some ℓ.1, some ℓ.2) ∉ ({s.lins[p].label a a', s.lins[q].label a a'} :
            Finset (Option (Finset X) × Option (Finset X)))) ∪
        if (PairView.fsts {s.lins[p].label a a', s.lins[q].label a a'}).Nonempty ∧
            (PairView.snds {s.lins[p].label a a', s.lins[q].label a a'}).Nonempty ∧
            (PairView.fsts {s.lins[p].label a a', s.lins[q].label a a'}).sup id ≠ univ ∧
            (PairView.snds {s.lins[p].label a a', s.lins[q].label a a'}).sup id ≠ univ then
          {((PairView.fsts {s.lins[p].label a a', s.lins[q].label a a'}).sup id,
            (PairView.snds {s.lins[p].label a a', s.lins[q].label a a'}).sup id)}
        else ∅ := by
  set u := s.lins[p]
  set v := s.lins[q]
  set rest := (s.lins.eraseIdx q).eraseIdx p
  set w := u.coalesce v t
  have hperm : s.lins.Perm (v :: u :: rest) := hudson_perm_eraseIdx_eraseIdx hpq hq
  have hmem : ∀ l ∈ rest, l ∈ s.lins := fun l hl => hperm.symm.subset (by simp [hl])
  -- the labels of `u`, `v` and the lineages of `rest` are distinct
  have hnd := (hperm.filter (carriesPair a a')).map (Lineage.label a a') |>.nodup_iff.1
    (State.nodup_labels hs a a')
  have hnd' : List.Nodup (((u :: rest).filter (carriesPair a a')).map (Lineage.label a a')) :=
    hnd.sublist (((List.sublist_cons_self v (u :: rest)).filter _).map _)
  have hrest : ∀ l ∈ rest, isLinked a a' l →
      l.label a a' ≠ u.label a a' ∧ l.label a a' ≠ v.label a a' := by
    intro l hl hlk
    simp only [isLinked, decide_eq_true_eq] at hlk
    have hcl : carriesPair a a' l := by simp [carriesPair, hlk.1]
    have hsome : (l.label a a').1 = some (l.tree a).tree.leafSet := by
      simp [Lineage.label, Lineage.rootAt, hlk.1]
    have key : ∀ x, ∀ L : List (Lineage X k), l ∈ L →
        List.Nodup (((x :: L).filter (carriesPair a a')).map (Lineage.label a a')) →
        l.label a a' ≠ x.label a a' := by
      intro x L hlL hN e
      by_cases hcx : carriesPair a a' x
      · rw [List.filter_cons_of_pos hcx, List.map_cons, List.nodup_cons] at hN
        exact hN.1 (List.mem_map.2 ⟨l, List.mem_filter.2 ⟨hlL, hcl⟩, e⟩)
      · have hx1 : (x.label a a').1 = none := by
          simp only [carriesPair, decide_eq_true_eq, not_or] at hcx
          simp [Lineage.label, Lineage.rootAt, hcx.1]
        rw [← e, hsome] at hx1
        exact Option.some_ne_none _ hx1
    exact ⟨key u rest hl hnd', key v (u :: rest) (List.mem_cons_of_mem _ hl) hnd⟩
  have hfn : ∀ j : Fin k, (j ∈ u.sites ∨ j ∈ v.sites) ↔
      ((u.rootAt j).toFinset ∪ (v.rootAt j).toFinset).Nonempty := by
    intro j
    by_cases hu : j ∈ u.sites <;> by_cases hv : j ∈ v.sites <;>
      simp [Lineage.rootAt, hu, hv]
  have hws : ∀ j : Fin k, j ∈ w.settle.sites ↔
      ((u.rootAt j).toFinset ∪ (v.rootAt j).toFinset).Nonempty ∧
        ((u.rootAt j).toFinset ∪ (v.rootAt j).toFinset).sup id ≠ univ := by
    intro j
    have e : w.settle.sites = w.sites.filter fun i => ¬ w.Complete i := rfl
    rw [e, Finset.mem_filter]
    simp only [w, Lineage.Complete]
    rw [← hfn j]
    constructor
    · rintro ⟨hj, hc⟩
      have hj' : j ∈ u.sites ∨ j ∈ v.sites := by simpa [Lineage.coalesce] using hj
      exact ⟨hj', by rwa [← Lineage.root_coalesce u v t j hj']⟩
    · rintro ⟨hj, hc⟩
      exact ⟨by simpa [Lineage.coalesce] using hj, by rwa [Lineage.root_coalesce u v t j hj]⟩
  have hwl : isLinked a a' w.settle ↔
      (PairView.fsts {u.label a a', v.label a a'}).Nonempty ∧
        (PairView.snds {u.label a a', v.label a a'}).Nonempty ∧
        (PairView.fsts {u.label a a', v.label a a'}).sup id ≠ univ ∧
        (PairView.snds {u.label a a', v.label a a'}).sup id ≠ univ := by
    simp only [isLinked, decide_eq_true_eq, hws, PairView.fsts_pair, PairView.snds_pair,
      Lineage.label]
    tauto
  have hwk : isLinked a a' w.settle → w.settle.link a a' =
      ((PairView.fsts {u.label a a', v.label a a'}).sup id,
        (PairView.snds {u.label a a', v.label a a'}).sup id) := by
    intro h
    simp only [isLinked, decide_eq_true_eq, hws] at h
    simp only [Lineage.link, Lineage.settle, PairView.fsts_pair, PairView.snds_pair,
      Lineage.label]
    rw [Lineage.root_coalesce u v t a ((hfn a).2 h.1.1),
      Lineage.root_coalesce u v t a' ((hfn a').2 h.2.1)]
  simp only [pairLinks]
  rw [State.lins_coalesce_settle hs hset hpq hq t, List.filter_append, List.map_append,
    List.toFinset_append]
  congr 1
  · ext ℓ
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter, Finset.mem_filter,
      Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor
    · rintro ⟨l, ⟨hl, hlk⟩, rfl⟩
      have hlab : (some (l.link a a').1, some (l.link a a').2) = l.label a a' := by
        simp only [isLinked, decide_eq_true_eq] at hlk
        simp [Lineage.label, Lineage.rootAt, Lineage.link, hlk.1, hlk.2]
      refine ⟨⟨l, ⟨hmem l hl, hlk⟩, rfl⟩, ?_, ?_⟩
      · rw [hlab]; exact (hrest l hl hlk).1
      · rw [hlab]; exact (hrest l hl hlk).2
    · rintro ⟨⟨l, ⟨hl, hlk⟩, rfl⟩, hu, hv⟩
      have hlab : (some (l.link a a').1, some (l.link a a').2) = l.label a a' := by
        simp only [isLinked, decide_eq_true_eq] at hlk
        simp [Lineage.label, Lineage.rootAt, Lineage.link, hlk.1, hlk.2]
      rw [hlab] at hu hv
      rcases List.mem_cons.1 (hperm.subset hl) with h | h
      · exact absurd (congrArg (Lineage.label a a') h) hv
      · rcases List.mem_cons.1 h with h | h
        · exact absurd (congrArg (Lineage.label a a') h) hu
        · exact ⟨l, ⟨h, hlk⟩, rfl⟩
  · by_cases hc : isLinked a a' w.settle
    · have hne : w.settle.sites.Nonempty := by
        simp only [isLinked, decide_eq_true_eq] at hc
        exact ⟨a, hc.1⟩
      rw [ite_eq_left (hwl.1 hc)]
      show ((([w.settle].filter fun l => decide l.sites.Nonempty).filter
        (isLinked a a')).map (Lineage.link a a')).toFinset = _
      simp [hne, hc, hwk hc]
    · rw [ite_eq_right (by rwa [← hwl])]
      show ((([w.settle].filter fun l => decide l.sites.Nonempty).filter
        (isLinked a a')).map (Lineage.link a a')).toFinset = _
      by_cases hne : w.settle.sites.Nonempty <;> simp [hne, hc]

/-- The taxa sets of the trees of `j` of two lineages at distinct positions: two sets when both
carry `j`, at most one otherwise. -/
private theorem State.roots_pair {s : State X k} (hs : s.Valid) {p q : ℕ} (hpq : p < q)
    (hq : q < s.lins.length) (j : Fin k) :
    (((s.lins[p].rootAt j).toFinset ∪ (s.lins[q].rootAt j).toFinset).card = 2 ↔
      j ∈ s.lins[p].sites ∧ j ∈ s.lins[q].sites) ∧
    (j ∈ s.lins[p].sites ∧ j ∈ s.lins[q].sites →
      (s.lins[p].rootAt j).toFinset ∪ (s.lins[q].rootAt j).toFinset =
        {(s.lins[p].tree j).tree.leafSet, (s.lins[q].tree j).tree.leafSet}) := by
  have h2 : j ∈ s.lins[p].sites ∧ j ∈ s.lins[q].sites →
      (s.lins[p].rootAt j).toFinset ∪ (s.lins[q].rootAt j).toFinset =
        {(s.lins[p].tree j).tree.leafSet, (s.lins[q].tree j).tree.leafSet} := by
    rintro ⟨hp, hq'⟩
    simp only [Lineage.rootAt, hp, hq', ite_true, Option.toFinset_some]
    exact (Finset.insert_eq _ _).symm
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, h2⟩
  · by_contra hn
    rw [not_and_or] at hn
    have : ((s.lins[p].rootAt j).toFinset ∪ (s.lins[q].rootAt j).toFinset).card ≤ 1 := by
      rcases hn with hn | hn
      · simp only [Lineage.rootAt, hn, ite_false, Option.toFinset_none, Finset.empty_union]
        exact (Finset.card_le_one).2 fun x hx y hy => by
          split_ifs at hx hy <;> simp_all
      · simp only [Lineage.rootAt, hn, ite_false, Option.toFinset_none, Finset.union_empty]
        exact (Finset.card_le_one).2 fun x hx y hy => by
          split_ifs at hx hy <;> simp_all
    omega
  · rw [h2 h, Finset.card_pair]
    intro e
    have hd := State.disjoint_root hs (by omega) (by omega) hq h.1 h.2
    rw [e] at hd
    obtain ⟨x, hx⟩ := TimedTree.leafSet_nonempty (s.lins[q].tree j).tree
    exact Finset.disjoint_left.1 hd hx hx

/-- **A coalescence, seen by the pair view**: the coalescence of the objects of the two
lineages. -/
theorem State.pairView_coalesce {s : State X k} (hs : s.Valid) (hset : s.Settled) {p q : ℕ}
    (hpq : p < q) (hq : q < s.lins.length) (t : ℝ) (a a' : Fin k) :
    pairView a a' ((s.coalesce p q t).settle) =
      (pairView a a' s).coal {s.lins[p].label a a', s.lins[q].label a a'} t := by
  have he : s.IsEvent (Sum.inl (p, q)) := ⟨hpq, hq⟩
  have hset' : ∀ j, ((s.coalesce p q t).settle).forest j = (s.coalesce p q t).forest j :=
    fun j => State.forest_settle (((State.lineageTaxa_forest_apply he t j).nodup_iff).2
      (hs.forest j))
  have hf : ∀ j, forestObs (((s.coalesce p q t).settle).forest j) =
      if (((s.lins[p].rootAt j).toFinset ∪ (s.lins[q].rootAt j).toFinset).card = 2) then
        (forestObs (s.forest j)).merge
          ((s.lins[p].rootAt j).toFinset ∪ (s.lins[q].rootAt j).toFinset) t
      else forestObs (s.forest j) := by
    intro j
    rw [hset', State.forestObs_coalesce hs hpq hq t j]
    have hr := State.roots_pair hs hpq hq j
    by_cases h : j ∈ s.lins[p].sites ∧ j ∈ s.lins[q].sites
    · rw [ite_eq_left h, ite_eq_left (hr.1.2 h), hr.2 h]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hr.1.1 h'))]
  simp only [pairView, PairView.coal, PairView.fsts_pair, PairView.snds_pair, Lineage.label]
  rw [hf a, hf a', State.pairLinks_coalesce_settle hs hset hpq hq t a a']
  simp only [PairView.fsts_pair, PairView.snds_pair, Lineage.label]

/-! ### A recombination, seen by the pair view -/

/-- **A recombination, seen by the pair view**: a recombination between `a` and `a'` of a lineage
carrying both unlinks it; any other recombination keeps the view. -/
theorem State.pairView_recombine {s : State X k} (hs : s.Valid) (hset : s.Settled) {p : ℕ}
    (hp : p < s.lins.length) (b : ℕ) {a a' : Fin k} (haa' : a < a') :
    pairView a a' ((s.recombine p b).settle) =
      if isLinked a a' s.lins[p] ∧ (a : ℕ) ≤ b ∧ b < a' then
        (pairView a a' s).unlink (s.lins[p].link a a')
      else pairView a a' s := by
  have he : s.IsEvent (Sum.inr (p, b)) := hp
  have hset' : ∀ j, ((s.recombine p b).settle).forest j = (s.recombine p b).forest j :=
    fun j => State.forest_settle (((State.lineageTaxa_forest_apply he 0 j).nodup_iff).2
      (hs.forest j))
  have hf : ∀ j, forestObs (((s.recombine p b).settle).forest j) = forestObs (s.forest j) :=
    fun j => by rw [hset']; exact forestObs_perm (State.perm_forest_recombine hp b j)
  generalize hlp : s.lins[p] = l
  have hl : l ∈ s.lins := hlp ▸ List.getElem_mem hp
  set rest := s.lins.eraseIdx p
  have hperm : s.lins.Perm (l :: rest) := hlp ▸ (List.getElem_cons_eraseIdx_perm hp).symm
  have hmem : ∀ l' ∈ rest, l' ∈ s.lins := fun l' hl' => List.mem_of_mem_eraseIdx hl'
  have hlins : ((s.recombine p b).settle).lins =
      rest ++ [l.left b, l.right b].filter fun l' => l'.sites.Nonempty := by
    have hget : s.lins[p]? = some l := (List.getElem?_eq_getElem hp).trans (congrArg some hlp)
    have hrec : s.recombine p b = ⟨s.lins.eraseIdx p ++ [l.left b, l.right b], s.found⟩ := by
      unfold State.recombine
      rw [hget]
    rw [hrec]
    simp only [State.settle, List.map_append, List.filter_append, List.map_cons, List.map_nil]
    congr 1
    · rw [List.map_congr_left fun l' hl' => Lineage.settle_eq_self (hset l' (hmem l' hl')),
        List.map_id']
      exact List.filter_eq_self.2 fun l' hl' => by simpa using hs.nonempty l' (hmem l' hl')
    · have e1 : (l.left b).settle = l.left b :=
        Lineage.settle_eq_self fun i hi => hset l hl i (Finset.mem_filter.1 hi).1
      have e2 : (l.right b).settle = l.right b :=
        Lineage.settle_eq_self fun i hi => hset l hl i (Finset.mem_filter.1 hi).1
      rw [e1, e2]
  -- the links of the other lineages
  set RL := ((rest.filter (isLinked a a')).map (Lineage.link a a')).toFinset
  have hL : pairLinks a a' s = if isLinked a a' l then insert (l.link a a') RL else RL := by
    rw [pairLinks, List.toFinset_eq_of_perm _ _ ((hperm.filter _).map _)]
    by_cases hlk : isLinked a a' l <;> simp [hlk, RL]
  have hnot : isLinked a a' l → l.link a a' ∉ RL := by
    intro hlk hmemRL
    obtain ⟨l', hl', he'⟩ := List.mem_map.1 (List.mem_toFinset.1 hmemRL)
    have hl'r := (List.mem_filter.1 hl').1
    simp only [isLinked, decide_eq_true_eq] at hlk
    have hlk' := (List.mem_filter.1 hl').2
    simp only [isLinked, decide_eq_true_eq] at hlk'
    have heq := State.eq_of_root_eq hs (hmem l' hl'r) hl hlk'.1 hlk.1 (congrArg Prod.fst he')
    -- `l` occurs once among `l :: rest`
    have hnd := (hperm.filter (carriesPair a a')).map (Lineage.label a a') |>.nodup_iff.1
      (State.nodup_labels hs a a')
    have hcl : carriesPair a a' l := by simp [carriesPair, hlk.1]
    rw [List.filter_cons_of_pos hcl, List.map_cons, List.nodup_cons] at hnd
    exact hnd.1 (List.mem_map.2 ⟨l', List.mem_filter.2 ⟨hl'r, by simp [carriesPair, hlk'.1]⟩,
      by rw [heq]⟩)
  have hL' : pairLinks a a' ((s.recombine p b).settle) =
      RL ∪ ((([l.left b, l.right b].filter fun l' => l'.sites.Nonempty).filter
        (isLinked a a')).map (Lineage.link a a')).toFinset := by
    simp only [pairLinks]
    rw [hlins, List.filter_append, List.map_append, List.toFinset_append]
  have hab : (a : ℕ) < a' := haa'
  have hpart : ((([l.left b, l.right b].filter fun l' => l'.sites.Nonempty).filter
      (isLinked a a')).map (Lineage.link a a')).toFinset =
      (if isLinked a a' (l.left b) then {(l.left b).link a a'} else ∅) ∪
        (if isLinked a a' (l.right b) then {(l.right b).link a a'} else ∅) := by
    have hn : ∀ l' : Lineage X k, isLinked a a' l' → l'.sites.Nonempty := fun l' h => by
      simp only [isLinked, decide_eq_true_eq] at h
      exact ⟨a, h.1⟩
    by_cases i1 : isLinked a a' (l.left b) <;> by_cases i2 : isLinked a a' (l.right b) <;>
      by_cases n1 : (l.left b).sites.Nonempty <;> by_cases n2 : (l.right b).sites.Nonempty <;>
      simp_all
  have hlinkL : (l.left b).link a a' = l.link a a' := rfl
  have hlinkR : (l.right b).link a a' = l.link a a' := rfl
  simp only [pairView]
  rw [hf a, hf a', hL', hpart, hlinkL, hlinkR]
  by_cases hlk : isLinked a a' l
  · have hlk2 := hlk
    simp only [isLinked, decide_eq_true_eq] at hlk2
    by_cases hb : (a : ℕ) ≤ b ∧ b < a'
    · rw [ite_eq_left (show isLinked a a' l = true ∧ (a : ℕ) ≤ b ∧ b < a' from ⟨hlk, hb⟩)]
      have h1 : ¬ isLinked a a' (l.left b) := by
        simp [isLinked, Lineage.left]; omega
      have h2 : ¬ isLinked a a' (l.right b) := by
        simp [isLinked, Lineage.right]; omega
      simp only [PairView.unlink, hL, ite_eq_left hlk, Finset.erase_insert (hnot hlk),
        h1, h2, Bool.false_eq_true, ite_false, Finset.union_empty]
    · rw [ite_eq_right (show ¬ (isLinked a a' l = true ∧ (a : ℕ) ≤ b ∧ b < a') from
        fun h => hb h.2)]
      simp only [hL, ite_eq_left hlk]
      rw [not_and_or, not_le, not_lt] at hb
      rcases hb with hb | hb
      · have h1 : ¬ isLinked a a' (l.left b) := by
          simp [isLinked, Lineage.left]; omega
        have h2 : isLinked a a' (l.right b) := by
          simp [isLinked, Lineage.right, hlk2.1, hlk2.2]; omega
        simp only [h1, h2, Bool.false_eq_true, ite_false, ite_true, Finset.empty_union]
        rw [Finset.insert_eq, Finset.union_comm]
      · have h1 : isLinked a a' (l.left b) := by
          simp [isLinked, Lineage.left, hlk2.1, hlk2.2]; omega
        have h2 : ¬ isLinked a a' (l.right b) := by
          simp [isLinked, Lineage.right]; omega
        simp only [h1, h2, Bool.false_eq_true, ite_false, ite_true, Finset.union_empty]
        rw [Finset.insert_eq, Finset.union_comm]
  · rw [ite_eq_right (show ¬ (isLinked a a' l = true ∧ (a : ℕ) ≤ b ∧ b < a') from
      fun h => hlk h.1)]
    simp only [hL, ite_eq_right hlk]
    have h1 : ¬ isLinked a a' (l.left b) := by
      simp only [isLinked, decide_eq_true_eq, Lineage.left, Finset.mem_filter] at hlk ⊢
      tauto
    have h2 : ¬ isLinked a a' (l.right b) := by
      simp only [isLinked, decide_eq_true_eq, Lineage.right, Finset.mem_filter] at hlk ⊢
      tauto
    simp only [h1, h2, Bool.false_eq_true, ite_false, Finset.union_empty]

/-! ### Sums over the pairs of positions -/

/-- **Pairs of positions seen through labels**: a sum over the pairs of positions of a list, of a
function of the labels of the two entries when both are marked and constant otherwise, is the sum
over the pairs of labels of the marked entries, plus the constant for the other pairs. The labels
of the marked entries are distinct. -/
private theorem hudson_sum_pairs_label {α β M : Type*} [DecidableEq β] [AddCommMonoid M]
    (L : List α)
    (c : α → Bool) (φ : α → β) (hnd : ((L.filter c).map φ).Nodup) (f : ℕ × ℕ → M)
    (g : Finset β → M) (m : M)
    (hf : ∀ p q (hpq : p < q) (hq : q < L.length),
      f (p, q) = if c L[p] ∧ c L[q] then g {φ L[p], φ L[q]} else m) :
    ((lineagePairs L.length).map f).sum =
      ∑ P ∈ ((L.filter c).map φ).toFinset.powersetCard 2, g P +
        (L.length.choose 2 - (L.filter c).length.choose 2) • m := by
  classical
  by_cases hL : L = []
  · subst hL
    have he : (∅ : Finset β).powersetCard 2 = ∅ := Finset.powersetCard_eq_empty.2 (by simp)
    simp [lineagePairs, he]
  have d : α := L.head hL
  set i := L.length with hi
  let root : ℕ → β := fun a => φ (L.getD a d)
  let MI : Finset ℕ := (range i).filter fun a => c (L.getD a d)
  have hget : ∀ a (ha : a < i), L.getD a d = L[a] := fun a ha => by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha]
  -- distinct marked positions have distinct labels
  have hpos : ∀ a b (ha : a < i) (hb : b < i), a ≠ b → c L[a] → c L[b] → φ L[a] ≠ φ L[b] := by
    have h1 := List.pairwise_map.1 (List.nodup_iff_pairwise_ne.1 hnd)
    rw [List.pairwise_filter] at h1
    have h2 := List.pairwise_iff_getElem.1 h1
    intro a b ha hb hab hca hcb
    rcases lt_or_gt_of_ne hab with h | h
    · exact h2 a b ha hb h hca hcb
    · exact (h2 b a hb ha h hcb hca).symm
  let F : Finset ℕ → M := fun P => if P ⊆ MI then g (P.image root) else m
  have hpair : ∀ a b, a < b → b < i → f (a, b) = F {a, b} := by
    intro a b hab hb
    rw [hf a b hab hb]
    simp only [F]
    by_cases hm : c L[a] ∧ c L[b]
    · have hsub : ({a, b} : Finset ℕ) ⊆ MI := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [MI, Finset.mem_filter, Finset.mem_range]
        rcases hx with rfl | rfl
        · exact ⟨by omega, by rw [hget x (by omega)]; exact hm.1⟩
        · exact ⟨hb, by rw [hget x hb]; exact hm.2⟩
      rw [ite_eq_left hm, ite_eq_left hsub]
      simp only [root, Finset.image_insert, Finset.image_singleton, hget a (by omega), hget b hb]
    · have hsub : ¬ ({a, b} : Finset ℕ) ⊆ MI := by
        intro h
        apply hm
        have ha := h (Finset.mem_insert_self a _)
        have hb' := h (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
        simp only [MI, Finset.mem_filter, hget a (by omega), hget b hb] at ha hb'
        exact ⟨ha.2, hb'.2⟩
      rw [ite_eq_right hm, ite_eq_right hsub]
  have hL1 : ((lineagePairs i).map f).sum = ∑ P ∈ (range i).powersetCard 2, F P := by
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
  have himage : MI.image root = ((L.filter c).map φ).toFinset := by
    ext y
    simp only [Finset.mem_image, MI, Finset.mem_filter, Finset.mem_range, List.mem_toFinset,
      List.mem_map, List.mem_filter, root]
    constructor
    · rintro ⟨a, ⟨ha, hca⟩, rfl⟩
      rw [hget a ha] at hca ⊢
      exact ⟨L[a], ⟨List.getElem_mem ha, hca⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hcx⟩, rfl⟩
      obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hx
      exact ⟨a, ⟨ha, by rw [hget a ha]; exact hcx⟩, by rw [hget a ha]⟩
  have hinj : Set.InjOn root MI := by
    intro a ha b hb e
    simp only [MI, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at ha hb
    by_contra hab
    simp only [root, hget a ha.1, hget b hb.1] at e
    rw [hget a ha.1] at ha
    rw [hget b hb.1] at hb
    exact hpos a b ha.1 hb.1 hab ha.2 hb.2 e
  have hcard : MI.card = (L.filter c).length := by
    rw [← Finset.card_image_of_injOn hinj, himage, List.toFinset_card_of_nodup hnd,
      List.length_map]
  rw [hfilt, ← himage]
  congr 1
  · refine Finset.sum_nbij' (fun P => P.image root) (fun Q => MI.filter fun a => root a ∈ Q)
      ?_ ?_ ?_ ?_ ?_
    · intro P hP
      rw [Finset.mem_powersetCard] at hP ⊢
      exact ⟨Finset.image_subset_image hP.1,
        by rw [Finset.card_image_of_injOn (hinj.mono hP.1), hP.2]⟩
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
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (hQ.1 hC)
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
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (hQ.1 hC)
        exact ⟨a, ⟨ha, hC⟩, rfl⟩
    · intro P hP
      rw [Finset.mem_powersetCard] at hP
      simp only [F, ite_eq_left hP.1]
  · rw [Finset.sum_congr rfl fun P hP => (show F P = m from by
      simp only [F, ite_eq_right (Finset.mem_filter.1 hP).2]), Finset.sum_const]
    congr 1
    rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hfilt,
      Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_range, hcard]

/-! ### The events, seen by the pair view -/

/-- A coalescence with a lineage carrying neither site keeps the view. -/
theorem State.coal_of_not_carries {s : State X k} (hset : s.Settled)
    {p q : ℕ} (hpq : p < q) (hq : q < s.lins.length) (a a' : Fin k) (t : ℝ)
    (h : ¬ (carriesPair a a' s.lins[p] ∧ carriesPair a a' s.lins[q])) :
    (pairView a a' s).coal {s.lins[p].label a a', s.lins[q].label a a'} t = pairView a a' s := by
  -- one of the two lineages carries neither site; call the other `v`
  have key : ∀ (u v : Lineage X k), v ∈ s.lins → carriesPair a a' u = false →
      (pairView a a' s).coal {u.label a a', v.label a a'} t = pairView a a' s := by
    intro u v hv hu
    simp only [carriesPair, decide_eq_false_iff_not, not_or] at hu
    have hlu : u.label a a' = (none, none) := by
      simp [Lineage.label, Lineage.rootAt, hu.1, hu.2]
    have hf : PairView.fsts {u.label a a', v.label a a'} = (v.rootAt a).toFinset := by
      rw [PairView.fsts_pair, hlu]; simp [Lineage.label]
    have hs' : PairView.snds {u.label a a', v.label a a'} = (v.rootAt a').toFinset := by
      rw [PairView.snds_pair, hlu]; simp [Lineage.label]
    have hc1 : ∀ x : Option (Finset X), x.toFinset.card ≠ 2 := by
      intro x; cases x <;> simp
    simp only [PairView.coal, hf, hs', hc1, ite_false]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    simp only [pairView]
    by_cases hva : a ∈ v.sites <;> by_cases hva' : a' ∈ v.sites
    · have hmem : v.link a a' ∈ pairLinks a a' s := mem_pairLinks.2 ⟨v, hv, hva, hva', rfl⟩
      have hlv : v.label a a' = (some (v.link a a').1, some (v.link a a').2) := by
        simp [Lineage.label, Lineage.rootAt, Lineage.link, hva, hva']
      rw [ite_eq_left (by simp [Lineage.rootAt, hva, hva', State.root_ne_univ hset hv hva,
        State.root_ne_univ hset hv hva'])]
      simp only [Lineage.rootAt, hva, hva', ite_true, Option.toFinset_some, Finset.sup_singleton,
        id]
      ext ℓ
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        hlu, hlv, not_or]
      constructor
      · rintro (⟨h, -⟩ | rfl)
        · exact h
        · exact hmem
      · intro hℓ
        by_cases e : ℓ = v.link a a'
        · exact Or.inr (by rw [e]; rfl)
        · refine Or.inl ⟨hℓ, by simp, fun h => e ?_⟩
          simp only [Prod.mk.injEq, Option.some_inj] at h
          exact Prod.ext h.1 h.2
    all_goals
      rw [ite_eq_right (by simp [Lineage.rootAt, hva, hva'])]
      ext ℓ
      simp [Lineage.label, Lineage.rootAt, hva, hva', hu.1, hu.2]
  rw [not_and_or] at h
  rcases h with h | h
  · exact key _ _ (List.getElem_mem hq) (by simpa using h)
  · rw [Finset.pair_comm]
    exact key _ _ (List.getElem_mem (by omega)) (by simpa using h)

private theorem ofReal_sum_map {α : Type*} (l : List α) (g : α → ℝ) (hg : ∀ a ∈ l, 0 ≤ g a) :
    (l.map fun a => ENNReal.ofReal (g a)).sum = ENNReal.ofReal (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih fun b hb => hg b (List.mem_cons_of_mem _ hb),
      List.map_cons, List.sum_cons, ENNReal.ofReal_add (hg a List.mem_cons_self)
        (List.sum_nonneg fun x hx => by
          obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
          exact hg b (List.mem_cons_of_mem _ hb))]

theorem hudson_sum_map_filter_eq {α M : Type*} [AddCommMonoid M] (l : List α) (p : α → Bool)
    (g : α → M) :
    ((l.filter p).map g).sum = (l.map fun x => if p x then g x else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases p a <;> simp [ih]

/-- **The breakpoints between the sites** of a lineage carrying both add up to `R`. -/
private theorem Lineage.sum_breaks_between (r : ℕ → ℝ) {l : Lineage X k} {a a' : Fin k}
    (haa' : a < a')
    (ha : a ∈ l.sites) (ha' : a' ∈ l.sites) :
    ((l.breaks.filter fun b => decide ((a : ℕ) ≤ b ∧ b < a')).map r).sum = pairRate r a a' := by
  have hk : (a' : ℕ) ≤ k := a'.2.le
  have hab : (a : ℕ) < a' := haa'
  unfold Lineage.breaks
  have hfilt : ((List.range k).filter fun b =>
      decide (∃ i ∈ l.sites, (i : ℕ) ≤ b) && decide (∃ i ∈ l.sites, b < i)).filter
        (fun b => decide ((a : ℕ) ≤ b ∧ b < a')) =
      (List.range k).filter fun b => decide ((a : ℕ) ≤ b ∧ b < a') := by
    rw [List.filter_filter]
    refine List.filter_congr fun b _ => ?_
    by_cases h : (a : ℕ) ≤ b ∧ b < a'
    · have e1 : ∃ i ∈ l.sites, (i : ℕ) ≤ b := ⟨a, ha, h.1⟩
      have e2 : ∃ i ∈ l.sites, b < i := ⟨a', ha', h.2⟩
      simp [h, e1, e2]
    · simp [h]
  rw [hfilt, ← List.sum_toFinset _ (List.nodup_range.filter _), List.toFinset_filter,
    List.toFinset_range, pairRate]
  congr 1
  ext b
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, decide_eq_true_eq]
  omega

/-- The recombinations of one lineage, seen by the pair view. -/
private theorem sum_breaks_view {r : ℕ → ℝ} (hr : ∀ b, 0 ≤ r b) (l : Lineage X k) {a a' : Fin k}
    (haa' : a < a') (U O : PairView X) (Q : PairView X → ℝ≥0∞) :
    (l.breaks.map fun b => ENNReal.ofReal (r b) *
        Q (if isLinked a a' l ∧ (a : ℕ) ≤ b ∧ b < a' then U else O)).sum +
      (if isLinked a a' l then ENNReal.ofReal (pairRate r a a') * Q O else 0) =
    (if isLinked a a' l then ENNReal.ofReal (pairRate r a a') * Q U else 0) +
      ENNReal.ofReal (l.breaks.map r).sum * Q O := by
  by_cases hl : isLinked a a' l
  · have hl2 := hl
    simp only [isLinked, decide_eq_true_eq] at hl2
    simp only [hl, true_and, ite_true]
    have hsplit : ∀ b, ENNReal.ofReal (r b) * Q (if (a : ℕ) ≤ b ∧ b < a' then U else O) =
        (if decide ((a : ℕ) ≤ b ∧ b < a') then ENNReal.ofReal (r b) else 0) * Q U +
          (if decide ((a : ℕ) ≤ b ∧ b < a') then 0 else ENNReal.ofReal (r b)) * Q O := by
      intro b
      by_cases h : (a : ℕ) ≤ b ∧ b < a' <;> simp [h]
    rw [List.map_congr_left fun b _ => hsplit b, List.sum_map_add, List.sum_map_mul_right,
      List.sum_map_mul_right]
    have h1 : (l.breaks.map fun b => if decide ((a : ℕ) ≤ b ∧ b < a') then
        ENNReal.ofReal (r b) else 0).sum = ENNReal.ofReal (pairRate r a a') := by
      rw [← Lineage.sum_breaks_between r haa' hl2.1 hl2.2, ← ofReal_sum_map _ _ fun b _ => hr b,
        hudson_sum_map_filter_eq]
    have h2 : (l.breaks.map fun b => if decide ((a : ℕ) ≤ b ∧ b < a') then 0 else
        ENNReal.ofReal (r b)).sum + ENNReal.ofReal (pairRate r a a') =
        ENNReal.ofReal (l.breaks.map r).sum := by
      rw [← h1, ← List.sum_map_add, ← ofReal_sum_map _ _ fun b _ => hr b]
      congr 1
      refine List.map_congr_left fun b _ => ?_
      split_ifs <;> simp
    rw [h1, ← h2]
    ring
  · simp only [hl, Bool.false_eq_true, false_and, ite_false, add_zero, zero_add]
    rw [List.sum_map_mul_right, ofReal_sum_map _ _ fun b _ => hr b]

private theorem hudson_sum_flatMap_ennreal {α M : Type*} [AddCommMonoid M] (l : List α)
    (f : α → List M) : (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

/-- **The events, seen by the pair view**: over the events of a valid settled state, weighted by
their rates, a function of the view after the event, plus the rate of the moves of the view times
its value at the view, is the sum over the moves of the view (each pair of objects coalescing at
rate `1`, each link splitting at rate `R`) plus the total rate times its value at the view. -/
theorem sum_events_pairView {r : ℕ → ℝ} (hr : ∀ b, 0 ≤ r b) {s : State X k} (hs : s.Valid)
    (hset : s.Settled) {a a' : Fin k} (haa' : a < a') (t : ℝ) (Q : PairView X → ℝ≥0∞) :
    ((events r s).map fun p => ENNReal.ofReal p.2 *
        Q (pairView a a' ((s.apply p.1 t).settle))).sum +
      ENNReal.ofReal ((pairView a a' s).rate (pairRate r a a')) * Q (pairView a a' s) =
    ∑ P ∈ (pairView a a' s).objs.powersetCard 2, Q ((pairView a a' s).coal P t) +
      ENNReal.ofReal (pairRate r a a') *
        ∑ ℓ ∈ (pairView a a' s).2.2, Q ((pairView a a' s).unlink ℓ) +
      ENNReal.ofReal (rate r s) * Q (pairView a a' s) := by
  set o := pairView a a' s with ho
  set n := s.lins.length
  set m := (s.lins.filter (carriesPair a a')).length
  set R := pairRate r a a'
  have hR : 0 ≤ R := Finset.sum_nonneg fun b _ => hr b
  -- the coalescences
  have hcoal : ((lineagePairs n).map fun p : ℕ × ℕ => ENNReal.ofReal 1 *
      Q (pairView a a' ((s.apply (Sum.inl p) t).settle))).sum =
      ∑ P ∈ o.objs.powersetCard 2, Q (o.coal P t) + (n.choose 2 - m.choose 2) • Q o := by
    rw [State.objs_pairView hs hset]
    refine hudson_sum_pairs_label s.lins (carriesPair a a') (Lineage.label a a')
      (State.nodup_labels hs a a') _ (fun P => Q (o.coal P t)) (Q o) fun p q hpq hq => ?_
    simp only [ENNReal.ofReal_one, one_mul]
    rw [show (s.apply (Sum.inl (p, q)) t) = s.coalesce p q t from rfl,
      State.pairView_coalesce hs hset hpq hq t a a']
    split_ifs with h
    · rfl
    · rw [State.coal_of_not_carries hset hpq hq a a' t h]
  -- the recombinations
  have hrec : ((recombEvents r s).map fun p => ENNReal.ofReal p.2 *
      Q (pairView a a' ((s.apply p.1 t).settle))).sum =
      (s.lins.map fun l => (l.breaks.map fun b => ENNReal.ofReal (r b) *
        Q (if isLinked a a' l ∧ (a : ℕ) ≤ b ∧ b < a' then o.unlink (l.link a a') else o)).sum).sum
      := by
    unfold recombEvents
    rw [List.map_flatMap, hudson_sum_flatMap_ennreal]
    conv_rhs => rw [← List.zipIdx_map_fst 0 s.lins, List.map_map]
    congr 1
    refine List.map_congr_left fun la hla => ?_
    obtain ⟨hlt, hl⟩ := List.mem_zipIdx' hla
    simp only [Function.comp_apply, List.map_map]
    congr 1
    refine List.map_congr_left fun b _ => ?_
    simp only [Function.comp_apply]
    rw [show s.apply (Sum.inr (la.2, b)) t = s.recombine la.2 b from rfl,
      State.pairView_recombine hs hset hlt b haa', ← hl]
  have hrec2 : ((recombEvents r s).map fun p => ENNReal.ofReal p.2 *
      Q (pairView a a' ((s.apply p.1 t).settle))).sum +
      (s.lins.map fun l => if isLinked a a' l then ENNReal.ofReal R * Q o else 0).sum =
      ENNReal.ofReal R * ∑ ℓ ∈ o.2.2, Q (o.unlink ℓ) +
        ENNReal.ofReal ((recombEvents r s).map Prod.snd).sum * Q o := by
    rw [hrec, ← List.sum_map_add]
    rw [List.map_congr_left fun l _ => sum_breaks_view hr l haa' (o.unlink (l.link a a')) o Q,
      List.sum_map_add]
    congr 1
    · rw [ho, pairView, pairLinks, List.sum_toFinset _ (State.nodup_links hs a a'),
        ← List.sum_map_mul_left, List.map_map, ← hudson_sum_map_filter_eq]
      rfl
    · rw [List.sum_map_mul_right, ofReal_sum_map s.lins (fun l => (l.breaks.map r).sum)
        fun l _ => List.sum_nonneg fun x hx => by
          obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
          exact hr b]
      congr 2
      unfold recombEvents
      rw [List.map_flatMap, hudson_sum_flatMap]
      conv_lhs => rw [← List.zipIdx_map_fst 0 s.lins, List.map_map]
      congr 1
      refine List.map_congr_left fun la _ => ?_
      simp [List.map_map, Function.comp_def]
  have hite : (s.lins.map fun l => if isLinked a a' l then ENNReal.ofReal R * Q o else 0).sum =
      (o.2.2.card : ℝ≥0∞) * (ENNReal.ofReal R * Q o) := by
    rw [← hudson_sum_map_filter_eq, List.map_const', List.sum_replicate, nsmul_eq_mul, ho, pairView,
      State.card_pairLinks hs a a', State.nLinked]
  have hm : m ≤ n := List.length_filter_le _ _
  have hmn : m.choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 hm
  have hrate : ENNReal.ofReal (o.rate R) =
      ((m.choose 2 : ℕ) : ℝ≥0∞) + (o.2.2.card : ℝ≥0∞) * ENNReal.ofReal R := by
    rw [PairView.rate, ho, State.card_objs_pairView hs hset, ← ho,
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_natCast, mul_comm,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  have hrate' : ENNReal.ofReal (rate r s) = ((n.choose 2 : ℕ) : ℝ≥0∞) +
      ENNReal.ofReal ((recombEvents r s).map Prod.snd).sum := by
    rw [rate_eq_add, ENNReal.ofReal_add (by positivity) (recomb_sum_nonneg hr s),
      ENNReal.ofReal_natCast]
  rw [events_eq_append, List.map_append, List.sum_append, List.map_map]
  have hc : ((lineagePairs n).map ((fun p : Event × ℝ => ENNReal.ofReal p.2 *
      Q (pairView a a' ((s.apply p.1 t).settle))) ∘ fun p => (Sum.inl p, (1 : ℝ)))) =
      (lineagePairs n).map fun p : ℕ × ℕ => ENNReal.ofReal 1 *
        Q (pairView a a' ((s.apply (Sum.inl p) t).settle)) := rfl
  rw [hc, hcoal, hrate, hrate']
  have hsplit : ((n.choose 2 - m.choose 2) • Q o : ℝ≥0∞) + ((m.choose 2 : ℕ) : ℝ≥0∞) * Q o =
      ((n.choose 2 : ℕ) : ℝ≥0∞) * Q o := by
    rw [nsmul_eq_mul, ← add_mul, ← Nat.cast_add, Nat.sub_add_cancel hmn]
  calc ∑ P ∈ o.objs.powersetCard 2, Q (o.coal P t) + (n.choose 2 - m.choose 2) • Q o +
        ((recombEvents r s).map fun p => ENNReal.ofReal p.2 *
          Q (pairView a a' ((s.apply p.1 t).settle))).sum +
        (((m.choose 2 : ℕ) : ℝ≥0∞) + (o.2.2.card : ℝ≥0∞) * ENNReal.ofReal R) * Q o
      = ∑ P ∈ o.objs.powersetCard 2, Q (o.coal P t) +
          (((n.choose 2 - m.choose 2) • Q o : ℝ≥0∞) + ((m.choose 2 : ℕ) : ℝ≥0∞) * Q o) +
          (((recombEvents r s).map fun p => ENNReal.ofReal p.2 *
            Q (pairView a a' ((s.apply p.1 t).settle))).sum +
          (s.lins.map fun l => if isLinked a a' l then ENNReal.ofReal R * Q o else 0).sum) := by
        rw [hite]
        ring
    _ = _ := by
        rw [hsplit, hrec2]
        ring

/-! ### Measurability -/

/-- The links read from the discrete part of a state. -/
def linksOfSkel (a a' : Fin k) (b : List (Finset (Fin k)) × (Fin k → List (GeneTree X))) :
    Finset (Finset X × Finset X) :=
  (((b.1.zip ((b.2 a).zip (b.2 a'))).filter fun x => decide (a ∈ x.1 ∧ a' ∈ x.1)).map
    fun x => (x.2.1.leafSet, x.2.2.leafSet)).toFinset

private theorem pairLinks_eq_linksOfSkel (a a' : Fin k) (s : State X k) :
    pairLinks a a' s = linksOfSkel a a' (skel s) := by
  simp only [pairLinks, linksOfSkel, skel]
  congr 1
  induction s.lins with
  | nil => rfl
  | cons l L ih =>
    simp only [List.map_cons, List.zip_cons_cons]
    by_cases h : a ∈ l.sites ∧ a' ∈ l.sites
    · rw [List.filter_cons_of_pos (by simp [isLinked, h]),
        List.filter_cons_of_pos (by simpa using h), List.map_cons, List.map_cons, ih]
      rfl
    · rw [List.filter_cons_of_neg (by simp [isLinked, h]),
        List.filter_cons_of_neg (by simpa using h), ih]

/-- The pair view of a good state is measurable. -/
theorem GoodState.measurable_pairView [Nonempty X] {Ω : Type*} [MeasurableSpace Ω]
    {S : Ω → State X k × ℝ} (hS : GoodState S) (a a' : Fin k) :
    Measurable fun ω => pairView a a' (S ω).1 := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have hl : Measurable fun ω => pairLinks a a' (S ω).1 := by
    refine measurable_to_countable' fun L => ?_
    have : (fun ω => pairLinks a a' (S ω).1) ⁻¹' {L} =
        {ω | (fun b => linksOfSkel a a' b = L) (skel (S ω).1)} := by
      ext ω
      simp [pairLinks_eq_linksOfSkel]
    rw [this]
    exact hS.measurableSet_skel_preimage (fun b => linksOfSkel a a' b = L)
  exact (GoodForest.measurable_forestObs (hS.forest x a)).prodMk
    ((GoodForest.measurable_forestObs (hS.forest x a')).prodMk hl)

end Caster.Hudson
