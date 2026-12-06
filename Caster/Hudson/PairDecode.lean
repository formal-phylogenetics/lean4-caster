module

public import Caster.Hudson.PairCanon

/-!
# A genome of two sites with a given pair view

Every pair view of a valid settled state is the pair view of a valid settled state of a genome of
two sites: the lineages carrying `a` or `a'`, with their trees of `a` and of `a'`
(`State.pairProj`, `pairView_pairProj`). From the pair view alone, `pairDecode` builds such a
state, measurably: for each discrete part of the view (the taxa sets and clusters of the two
forests, and the links), it fixes the shapes of the trees of one such state, and it reads the
heights from the view (`pairDecode_spec`, `GoodState.pairDecode`).
-/

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

open Finset MeasureTheory ProbabilityTheory Phylogenetics Wastral
open scoped ENNReal

namespace Caster.Hudson

variable {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}

/-! ### The projection on two sites -/

/-- The sites `a` and `a'` as the two sites of a genome of two sites. -/
def pairSite (a a' : Fin k) (j : Fin 2) : Fin k := if j = 0 then a else a'

/-- The lineage of a genome of two sites made of the material of `l` at `a` and `a'`. -/
def Lineage.pairProj (a a' : Fin k) (l : Lineage X k) : Lineage X 2 :=
  ⟨univ.filter fun j => pairSite a a' j ∈ l.sites, fun j => l.tree (pairSite a a' j)⟩

@[simp] theorem Lineage.mem_pairProj_sites {a a' : Fin k} {l : Lineage X k} {j : Fin 2} :
    j ∈ (l.pairProj a a').sites ↔ pairSite a a' j ∈ l.sites := by
  simp [Lineage.pairProj]

/-- **The projection of a state on the sites `a` and `a'`**: the lineages carrying one of them,
with their trees of `a` and of `a'`. -/
def State.pairProj (a a' : Fin k) (s : State X k) : State X 2 :=
  ⟨(s.lins.filter (carriesPair a a')).map (Lineage.pairProj a a'),
    fun j => s.found (pairSite a a' j)⟩

private theorem State.forest_pairProj (a a' : Fin k) (s : State X k) (j : Fin 2) :
    (s.pairProj a a').forest j = s.forest (pairSite a a' j) := by
  simp only [State.forest_eq, State.pairProj]
  congr 1
  rw [List.filterMap_map]
  induction s.lins with
  | nil => rfl
  | cons l L ih =>
    rw [List.filter_cons, List.filterMap_cons]
    by_cases hc : carriesPair a a' l
    · rw [ite_eq_left hc, List.filterMap_cons, ih]
      simp [Lineage.siteTree, Lineage.pairProj]
    · rw [ite_eq_right hc, ih]
      simp only [carriesPair, decide_eq_true_eq, not_or] at hc
      have : l.siteTree (pairSite a a' j) = none := by
        simp only [Lineage.siteTree, pairSite]
        split_ifs <;> simp_all
      rw [this]

theorem State.pairView_pairProj (a a' : Fin k) (s : State X k) :
    pairView 0 1 (s.pairProj a a') = pairView a a' s := by
  simp only [pairView, State.forest_pairProj]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  simp only [pairLinks, State.pairProj, List.filter_map, List.map_map, List.filter_filter]
  congr 2
  refine List.filter_congr fun l _ => ?_
  by_cases ha : a ∈ l.sites <;> by_cases ha' : a' ∈ l.sites <;>
    simp [ha, ha', isLinked, pairSite, carriesPair]

private theorem State.valid_pairProj {s : State X k} (hs : s.Valid) (a a' : Fin k) :
    (s.pairProj a a').Valid where
  nonempty l hl := by
    obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.1 hl
    have hc := (List.mem_filter.1 hl₀).2
    simp only [carriesPair, decide_eq_true_eq] at hc
    rcases hc with h | h
    · exact ⟨0, by simp [pairSite, h]⟩
    · exact ⟨1, by simp [pairSite, h]⟩
  forest j := by rw [State.forest_pairProj]; exact hs.forest _
  found j T hT := hs.found _ T hT

private theorem State.settled_pairProj {s : State X k} (hset : s.Settled) (a a' : Fin k) :
    (s.pairProj a a').Settled := by
  intro l hl j hj
  obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.1 hl
  have hj' : pairSite a a' j ∈ l₀.sites := by
    simpa [Lineage.pairProj] using hj
  exact hset l₀ (List.mem_of_mem_filter hl₀) _ hj'

/-! ### Shapes and heights -/

/-- The shapes of a state of two sites: the materials and the shapes of the trees of its
lineages, and the shapes of the recorded trees. -/
def State.shapes (x : State X 2) :
    List (Finset (Fin 2) × (Fin 2 → GeneTree X)) × (Fin 2 → Option (GeneTree X)) :=
  (x.lins.map fun l => (l.sites, fun j => (l.tree j).tree), fun j => (x.found j).map TimedTree.tree)

/-- The state of two sites with the given shapes, the trees of the site `j` having the heights
`h j`. -/
def fillShapes (sh : List (Finset (Fin 2) × (Fin 2 → GeneTree X)) × (Fin 2 → Option (GeneTree X)))
    (h : Fin 2 → Finset X → ℝ) : State X 2 :=
  ⟨sh.1.map fun p => ⟨p.1, fun j => ⟨p.2 j, h j⟩⟩, fun j => (sh.2 j).map fun g => ⟨g, h j⟩⟩

private theorem forest_fillShapes (x : State X 2) (h : Fin 2 → Finset X → ℝ) (j : Fin 2) :
    (fillShapes x.shapes h).forest j = (x.forest j).map fun T => ⟨T.tree, h j⟩ := by
  simp only [State.forest_eq, fillShapes, State.shapes, List.map_append, List.map_map]
  congr 1
  · rw [List.map_filterMap]
    induction x.lins with
    | nil => rfl
    | cons l L ih =>
      rw [List.map_cons, List.filterMap_cons, List.filterMap_cons, ih]
      simp only [Lineage.siteTree, Function.comp_apply]
      split_ifs <;> simp
  · cases x.found j <;> rfl

/-- The discrete part of a pair view: the taxa sets and clusters of the two forests, and the
links. -/
def PairView.disc (o : PairView X) :
    (Finset (Finset X) × Finset (Finset X)) × (Finset (Finset X) × Finset (Finset X)) ×
      Finset (Finset X × Finset X) :=
  (o.1.1, o.2.1.1, o.2.2)

/-- The forest with the shapes of a valid forest and the heights of its clusters. -/
private theorem forestObs_map_height {L : List (TimedTree X)} (hL : ValidForest L)
    (g : Finset X → ℝ)
    (hg : ∀ C, C ∉ (forestObs L).1.2 → g C = 0) :
    forestObs (L.map fun T => (⟨T.tree, g⟩ : TimedTree X)) = ((forestObs L).1, g) := by
  have h1 : (forestObs (L.map fun T => (⟨T.tree, g⟩ : TimedTree X))).1 = (forestObs L).1 := by
    rw [forestObs_fst_eq_treesShape, forestObs_fst_eq_treesShape, List.map_map]
    rfl
  refine Prod.ext h1 (funext fun C => ?_)
  have hnd : ((L.map TimedTree.tree).flatMap GeneTree.leaves).Nodup := (validForest_iff L).1 hL
  have : (forestObs (L.map fun T => (⟨T.tree, g⟩ : TimedTree X))).2 C =
      ((L.map TimedTree.tree).map fun t => if C ∈ t.clusters then g C else 0).sum := by
    simp only [forestObs, List.map_map, Function.comp_def]
  rw [this, sum_ite_mem_clusters hnd]
  have h2 : ((L.map TimedTree.tree).map GeneTree.clusters).toFinset.sup id = (forestObs L).1.2 := by
    rw [forestObs_fst_eq_treesShape]
    rfl
  rw [h2]
  split_ifs with hC
  · rfl
  · exact (hg C hC).symm

/-- **The pair view of a state with given shapes**: the discrete part of its pair view is that of
the state the shapes come from. -/
private theorem pairView_fillShapes {x : State X 2} (hx : x.Valid) (o : PairView X)
    (hd : (pairView 0 1 x).disc = o.disc)
    (h0 : ∀ C, C ∉ o.1.1.2 → o.1.2 C = 0) (h1 : ∀ C, C ∉ o.2.1.1.2 → o.2.1.2 C = 0) :
    pairView 0 1 (fillShapes x.shapes fun j => if j = 0 then o.1.2 else o.2.1.2) = o := by
  simp only [PairView.disc, Prod.mk.injEq] at hd
  obtain ⟨hd0, hd1, hdl⟩ := hd
  simp only [pairView] at hd0 hd1 hdl ⊢
  rw [forest_fillShapes, forest_fillShapes]
  simp only [ite_true, show ((1 : Fin 2) = 0) = False from by decide, ite_false]
  rw [forestObs_map_height (hx.forest 0) _ (fun C hC => h0 C (hd0 ▸ hC)),
    forestObs_map_height (hx.forest 1) _ (fun C hC => h1 C (hd1 ▸ hC)), hd0, hd1]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  rw [← hdl]
  simp only [pairLinks, fillShapes, State.shapes, List.map_map, List.filter_map]
  rfl

private theorem valid_fillShapes {x : State X 2} (hx : x.Valid) (h : Fin 2 → Finset X → ℝ) :
    (fillShapes x.shapes h).Valid where
  nonempty l hl := by
    simp only [fillShapes, State.shapes, List.map_map, List.mem_map] at hl
    obtain ⟨l₀, hl₀, rfl⟩ := hl
    exact hx.nonempty l₀ hl₀
  forest j := by
    rw [forest_fillShapes, ValidForest, lineageTaxa, List.flatMap_map]
    exact hx.forest j
  found j T hT := by
    simp only [fillShapes, State.shapes, Option.map_map, Option.map_eq_some_iff] at hT
    obtain ⟨T₀, hT₀, rfl⟩ := hT
    exact hx.found j T₀ hT₀

private theorem settled_fillShapes {x : State X 2} (hx : x.Settled) (h : Fin 2 → Finset X → ℝ) :
    (fillShapes x.shapes h).Settled := by
  intro l hl j hj
  simp only [fillShapes, State.shapes, List.map_map, List.mem_map] at hl
  obtain ⟨l₀, hl₀, rfl⟩ := hl
  exact hx l₀ hl₀ j hj

/-! ### The decoding -/

open Classical in
/-- The shapes of a valid settled state of two sites with the given discrete pair view. -/
def discShapes (d : (Finset (Finset X) × Finset (Finset X)) ×
    (Finset (Finset X) × Finset (Finset X)) × Finset (Finset X × Finset X)) :
    List (Finset (Fin 2) × (Fin 2 → GeneTree X)) × (Fin 2 → Option (GeneTree X)) :=
  if h : ∃ x : State X 2, x.Valid ∧ x.Settled ∧ (pairView 0 1 x).disc = d then
    h.choose.shapes else ([], fun _ => none)

/-- **The decoding of a pair view**: a state of two sites with that view, when there is a valid
settled one. -/
def pairDecode (o : PairView X) : State X 2 :=
  fillShapes (discShapes o.disc) fun j => if j = 0 then o.1.2 else o.2.1.2

/-- A pair view of a valid settled state of two sites. -/
def PairView.Realizable (o : PairView X) : Prop :=
  ∃ x : State X 2, x.Valid ∧ x.Settled ∧ pairView 0 1 x = o

/-- The pair view of a valid settled state is realizable. -/
theorem State.realizable_pairView {s : State X k} (hs : s.Valid) (hset : s.Settled)
    (a a' : Fin k) : (pairView a a' s).Realizable :=
  ⟨s.pairProj a a', s.valid_pairProj hs a a', s.settled_pairProj hset a a',
    s.pairView_pairProj a a'⟩

/-- **The decoding has the pair view**, and is valid and settled. -/
theorem pairDecode_spec {o : PairView X} (ho : o.Realizable) :
    pairView 0 1 (pairDecode o) = o ∧ (pairDecode o).Valid ∧ (pairDecode o).Settled := by
  classical
  obtain ⟨x, hx, hxs, rfl⟩ := ho
  have hex : ∃ y : State X 2, y.Valid ∧ y.Settled ∧
      (pairView 0 1 y).disc = (pairView 0 1 x).disc := ⟨x, hx, hxs, rfl⟩
  have hsh : discShapes (pairView 0 1 x).disc = hex.choose.shapes := by
    unfold discShapes
    rw [dite_eq_left_of_eq_true (eq_true hex)]
  obtain ⟨hy, hys, hyd⟩ := hex.choose_spec
  unfold pairDecode
  rw [hsh]
  refine ⟨pairView_fillShapes hy _ hyd (fun C hC => forestObs_snd_of_notMem _ hC)
    (fun C hC => forestObs_snd_of_notMem _ hC), valid_fillShapes hy _, settled_fillShapes hys _⟩

/-! ### Measurability of the decoding -/

/-- Trees of fixed shapes with measurable heights form a good list. -/
private theorem goodForest_fixedShapes {Ω : Type*} [MeasurableSpace Ω] (gs : List (GeneTree X))
    {η : Ω → Finset X → ℝ} (hη : Measurable η) :
    GoodForest fun ω => gs.map fun g => (⟨g, η ω⟩ : TimedTree X) := by
  refine ⟨fun ts => ?_, fun i C => ?_⟩
  · have : {ω | (gs.map fun g => (⟨g, η ω⟩ : TimedTree X)).map TimedTree.tree = ts} =
        {_ω | gs = ts} := by
      ext ω
      simp [List.map_map, Function.comp_def]
    rw [this]
    exact MeasurableSet.const _
  · have : (fun ω => ((gs.map fun g => (⟨g, η ω⟩ : TimedTree X)).map fun T => T.height C).getD i
        0) = fun ω => if i < gs.length then η ω C else 0 := by
      funext ω
      simp only [List.map_map, Function.comp_def]
      by_cases hi : i < gs.length <;> simp [List.getD_eq_getElem?_getD, hi]
    rw [this]
    split_ifs
    · exact (measurable_pi_apply C).comp hη
    · exact measurable_const

/-- States of fixed shapes with measurable heights and times are good. -/
private theorem goodState_fillShapes {Ω : Type*} [MeasurableSpace Ω]
    (sh : List (Finset (Fin 2) × (Fin 2 → GeneTree X)) × (Fin 2 → Option (GeneTree X)))
    {h : Ω → Fin 2 → Finset X → ℝ} (hh : ∀ j, Measurable fun ω => h ω j) {τ : Ω → ℝ}
    (hτ : Measurable τ) : GoodState fun ω => (fillShapes sh (h ω), τ ω) := by
  refine ⟨fun ms => ?_, fun i => ?_, fun i => ?_, hτ⟩
  · have : {ω | (fillShapes sh (h ω)).lins.map Lineage.sites = ms} =
        {_ω | sh.1.map Prod.fst = ms} := by
      ext ω
      simp [fillShapes, List.map_map, Function.comp_def]
    rw [this]
    exact MeasurableSet.const _
  · have e : (fun ω => (fillShapes sh (h ω), τ ω).1.lins.map fun l => l.tree i) =
        fun ω => (sh.1.map fun p => p.2 i).map fun g => (⟨g, h ω i⟩ : TimedTree X) := by
      funext ω
      simp [fillShapes, List.map_map, Function.comp_def]
    rw [e]
    exact goodForest_fixedShapes _ (hh i)
  · have e : (fun ω => ((fillShapes sh (h ω), τ ω).1.found i).toList) =
        fun ω => (sh.2 i).toList.map fun g => (⟨g, h ω i⟩ : TimedTree X) := by
      funext ω
      simp only [fillShapes]
      cases sh.2 i <;> rfl
    rw [e]
    exact goodForest_fixedShapes _ (hh i)

/-- **The decoding of a measurable pair view is a good state.** -/
theorem GoodState.pairDecode {Ω : Type*} [MeasurableSpace Ω] {o : Ω → PairView X}
    (ho : Measurable o) {τ : Ω → ℝ} (hτ : Measurable τ) :
    GoodState fun ω => (pairDecode (o ω), τ ω) := by
  have hd : Measurable fun ω => (o ω).disc :=
    (measurable_fst.comp (measurable_fst.comp ho)).prodMk
      ((measurable_fst.comp (measurable_fst.comp (measurable_snd.comp ho))).prodMk
        (measurable_snd.comp (measurable_snd.comp ho)))
  exact GoodState.comp_countable (N := fun ω => (o ω).disc)
    (S := fun d ω => (fillShapes (discShapes d) fun j => if j = 0 then (o ω).1.2 else (o ω).2.1.2,
      τ ω))
    (fun b => hd (measurableSet_singleton b))
    fun d => goodState_fillShapes _ (fun j => by
      split_ifs
      · exact measurable_snd.comp (measurable_fst.comp ho)
      · exact measurable_snd.comp (measurable_fst.comp (measurable_snd.comp ho))) hτ

end Caster.Hudson
