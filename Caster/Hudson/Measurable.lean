module

public import Caster.Hudson.Valid

/-!
# Measurability of the coalescent with recombination

The process is built from the sources by countably many discrete choices (which events happen,
read from comparisons of the sources with finitely many thresholds) and by sums of waiting times.
A random state is *good* (`GoodState`) when its discrete part (the materials of its lineages and
the trees, without heights, of its sites) has measurable fibers and its heights are measurable, as
the random forests of `Phylogenetics` (`Phylogenetics.GoodForest`), site by site. Every step of a
population keeps states good (`GoodState.stepPop`, `GoodState.runPop`, `GoodState.outPop`), and the
forest of every site of a good state is a good forest (`GoodState.forest`).

* `measurable_genealogy`: the clusters and heights of the genealogies are a measurable function of
  the sources.

The framework of good states is adapted from `Wastral/Length/MSCTimes/GoodForest.lean` of
lean4-wastral (commit f3f51d3, Apache-2.0).
-/

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

open Finset MeasureTheory Phylogenetics Wastral

namespace Caster.Hudson

/-! ### Lists filtered by a mask -/

/-- The entries of `l` at the positions where `m` is `true`. -/
def maskF {α : Type*} : List Bool → List α → List α
  | b :: m, a :: l => if b then a :: maskF m l else maskF m l
  | _, _ => []

private theorem hudson_maskF_cons {α : Type*} (b : Bool) (m : List Bool) (L : List α) (d : α) :
    maskF (b :: m) L =
      if L = [] then [] else (if b then [L.getD 0 d] else []) ++ maskF m (L.eraseIdx 0) := by
  cases L with
  | nil => rfl
  | cons a l => cases b <;> simp [maskF]

private theorem hudson_filterMap_eq_maskF {α β : Type*} (L : List α) (p : α → Bool) (f : α → β) :
    L.filterMap (fun a => if p a then some (f a) else none) = maskF (L.map p) (L.map f) := by
  induction L with
  | nil => rfl
  | cons a l ih => cases h : p a <;> simp [maskF, h, ih]

private theorem hudson_filterMap_eq_maskF' {α β : Type*} (L : List α) (p : α → Prop)
    [DecidablePred p] (f : α → β) :
    L.filterMap (fun a => if p a then some (f a) else none) =
      maskF (L.map fun a => decide (p a)) (L.map f) := by
  induction L with
  | nil => rfl
  | cons a l ih => by_cases h : p a <;> simp [maskF, h, ih]

private theorem hudson_map_filter_eq_maskF {α β : Type*} (L : List α) (p : α → Bool) (f : α → β) :
    (L.filter p).map f = maskF (L.map p) (L.map f) := by
  induction L with
  | nil => rfl
  | cons a l ih => cases h : p a <;> simp [maskF, h, ih]

private theorem hudson_map_find? {α β : Type*} (L : List α) (p : α → Bool) (f : α → β) :
    (L.find? p).map f = (L.filterMap fun a => if p a then some (f a) else none).head? := by
  induction L with
  | nil => rfl
  | cons a l ih => cases h : p a <;> simp [h, ih]

variable {Ω : Type*} [MeasurableSpace Ω] {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}

private theorem hudson_goodForest_ite_nil {L : Ω → List (TimedTree X)} (hL : GoodForest L) :
    MeasurableSet {ω | L ω = []} := by
  have := hL.measurableSet_trees fun s => s = []
  simpa using this

/-- Filtering a good forest by a fixed mask keeps it good. -/
private theorem hudson_goodForest_maskF (x : X) :
    ∀ (m : List Bool) {L : Ω → List (TimedTree X)}, GoodForest L → GoodForest fun ω => maskF m (L ω)
  | [], L, _ => by
    simpa [maskF] using Phylogenetics.GoodForest.const (Ω := Ω) ([] : List (TimedTree X))
  | b :: m, L, hL => by
    simp_rw [hudson_maskF_cons b m _ (TimedTree.leaf x 0)]
    refine Phylogenetics.GoodForest.ite (p := fun ω => L ω = []) (hudson_goodForest_ite_nil hL)
      (Phylogenetics.GoodForest.const _)
      (Phylogenetics.GoodForest.append ?_ (hudson_goodForest_maskF x m (hL.eraseIdx 0)))
    cases b
    · simpa using Phylogenetics.GoodForest.const (Ω := Ω) ([] : List (TimedTree X))
    · simpa using (hL.getD 0 x).singleton

/-! ### Good states -/

/-- **A good random state**, at a random height: the materials of its lineages have measurable
fibers, the trees of each site of its lineages and its recorded trees form good forests, and its
height is measurable. -/
structure GoodState (S : Ω → State X k × ℝ) : Prop where
  sites : ∀ ms, MeasurableSet {ω | (S ω).1.lins.map Lineage.sites = ms}
  trees : ∀ i, GoodForest fun ω => (S ω).1.lins.map fun l => l.tree i
  found : ∀ i, GoodForest fun ω => ((S ω).1.found i).toList
  time : Measurable fun ω => (S ω).2

/-- The discrete part of a state: the materials of its lineages and the trees of each site. -/
def skel (s : State X k) : List (Finset (Fin k)) × (Fin k → List (GeneTree X)) :=
  (s.lins.map Lineage.sites, fun i => s.lins.map fun l => (l.tree i).tree)

namespace GoodState

variable {S : Ω → State X k × ℝ}

theorem measurableSet_skel (hS : GoodState S)
    (b : List (Finset (Fin k)) × (Fin k → List (GeneTree X))) :
    MeasurableSet {ω | skel (S ω).1 = b} := by
  have : {ω | skel (S ω).1 = b} = {ω | (S ω).1.lins.map Lineage.sites = b.1} ∩
      ⋂ i, {ω | ((S ω).1.lins.map fun l => l.tree i).map TimedTree.tree = b.2 i} := by
    ext ω
    simp only [skel, Prod.ext_iff, funext_iff, Set.mem_ofPred_eq, Set.mem_inter_iff,
      Set.mem_iInter, List.map_map, Function.comp_def]
  rw [this]
  exact (hS.sites _).inter (MeasurableSet.iInter fun i => (hS.trees i).tree _)

/-- Any property of the discrete part of a good state defines a measurable set. -/
theorem measurableSet_skel_preimage (hS : GoodState S)
    (P : List (Finset (Fin k)) × (Fin k → List (GeneTree X)) → Prop) :
    MeasurableSet {ω | P (skel (S ω).1)} :=
  measurableSet_preimage_of_countable_fibers hS.measurableSet_skel {b | P b}

/-- Any property of the materials of a good state defines a measurable set. -/
private theorem measurableSet_sites_preimage (hS : GoodState S) (P : List (Finset (Fin k)) → Prop) :
    MeasurableSet {ω | P ((S ω).1.lins.map Lineage.sites)} :=
  measurableSet_preimage_of_countable_fibers hS.sites {b | P b}

theorem const (st : State X k × ℝ) : GoodState fun _ : Ω => st :=
  ⟨fun _ => MeasurableSet.const _, fun _ => Phylogenetics.GoodForest.const _,
    fun _ => Phylogenetics.GoodForest.const _, measurable_const⟩

/-- A state chosen among countably many good states along measurable fibers is good. -/
theorem comp_countable {β : Type*} [Countable β] {N : Ω → β}
    (hN : ∀ b, MeasurableSet {ω | N ω = b}) {S : β → Ω → State X k × ℝ}
    (hS : ∀ b, GoodState (S b)) : GoodState fun ω => S (N ω) ω :=
  ⟨fun ms => measurableSet_of_countable_fibers hN fun b => (hS b).sites ms,
    fun i => Phylogenetics.GoodForest.comp_countable hN fun b => (hS b).trees i,
    fun i => Phylogenetics.GoodForest.comp_countable hN fun b => (hS b).found i,
    measurable_of_countable_fibers hN fun b => (hS b).time⟩

/-- An alternative along a measurable set between two good states is good. -/
theorem ite {p : Ω → Prop} [DecidablePred p] (hp : MeasurableSet {ω | p ω})
    {S₁ S₂ : Ω → State X k × ℝ} (h₁ : GoodState S₁) (h₂ : GoodState S₂) :
    GoodState fun ω => if p ω then S₁ ω else S₂ ω := by
  have hN : ∀ b : Bool, MeasurableSet {ω | decide (p ω) = b} := by
    intro b; cases b
    · convert hp.compl using 1; ext ω; simp
    · convert hp using 1; ext ω; simp
  have := comp_countable hN (S := fun b ω => if b then S₁ ω else S₂ ω)
    (fun b => by cases b <;> simpa)
  simpa using this

/-- A good state at another measurable height is good. -/
theorem withTime (hS : GoodState S) {τ : Ω → ℝ} (hτ : Measurable τ) :
    GoodState fun ω => ((S ω).1, τ ω) :=
  ⟨hS.sites, hS.trees, hS.found, hτ⟩

end GoodState

/-! ### Events -/

/-- A lineage carrying nothing, the default entry of a list of lineages. -/
def nilLineage (x : X) : Lineage X k := ⟨∅, fun _ => TimedTree.leaf x 0⟩

private theorem hudson_getD_tree (L : List (Lineage X k)) (a : ℕ) (x : X) (i : Fin k) :
    (L.getD a (nilLineage x)).tree i = (L.map fun l => l.tree i).getD a (TimedTree.leaf x 0) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases L[a]? <;> rfl

private theorem hudson_getD_sites (L : List (Lineage X k)) (a : ℕ) (x : X) :
    (L.getD a (nilLineage x)).sites = (L.map Lineage.sites).getD a ∅ := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases L[a]? <;> rfl

private theorem State.coalesce_eq_ite (s : State X k) (a b : ℕ) (t : ℝ) (x : X) :
    s.coalesce a b t = if a < s.lins.length ∧ b < s.lins.length then
      ⟨(s.lins.eraseIdx b).eraseIdx a ++
        [(s.lins.getD a (nilLineage x)).coalesce (s.lins.getD b (nilLineage x)) t], s.found⟩
      else s := by
  unfold State.coalesce
  split_ifs with h
  · rw [List.getElem?_eq_getElem h.1, List.getElem?_eq_getElem h.2, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem h.1, Option.getD_some, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem h.2, Option.getD_some]
  · rcases not_and_or.1 h with h | h
    · rw [List.getElem?_eq_none (not_lt.1 h)]
    · rw [List.getElem?_eq_none (not_lt.1 h)]
      cases s.lins[a]? <;> rfl

private theorem State.recombine_eq_ite (s : State X k) (a b : ℕ) (x : X) :
    s.recombine a b = if a < s.lins.length then
      ⟨s.lins.eraseIdx a ++ [(s.lins.getD a (nilLineage x)).left b,
        (s.lins.getD a (nilLineage x)).right b], s.found⟩ else s := by
  unfold State.recombine
  split_ifs with h
  · rw [List.getElem?_eq_getElem h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h,
      Option.getD_some]
  · rw [List.getElem?_eq_none (not_lt.1 h)]

namespace GoodState

variable {S : Ω → State X k × ℝ}

/-- The material of the lineage at a fixed position of a good state has measurable fibers. -/
private theorem measurableSet_mem_sites (hS : GoodState S) (a : ℕ) (x : X) (i : Fin k) :
    MeasurableSet {ω | i ∈ ((S ω).1.lins.getD a (nilLineage x)).sites} := by
  simp_rw [hudson_getD_sites]
  exact hS.measurableSet_sites_preimage fun ms => i ∈ ms.getD a ∅

/-- **A coalescence** of two fixed positions at a measurable height keeps states good. -/
theorem coalesce (hS : GoodState S) (x : X) (a b : ℕ) {τ : Ω → ℝ} (hτ : Measurable τ) :
    GoodState fun ω => ((S ω).1.coalesce a b (τ ω), (S ω).2) := by
  have e : ∀ ω, ((S ω).1.coalesce a b (τ ω), (S ω).2) =
      if a < (S ω).1.lins.length ∧ b < (S ω).1.lins.length then
        ((⟨((S ω).1.lins.eraseIdx b).eraseIdx a ++ [((S ω).1.lins.getD a (nilLineage x)).coalesce
          ((S ω).1.lins.getD b (nilLineage x)) (τ ω)], (S ω).1.found⟩ : State X k), (S ω).2)
      else S ω := by
    intro ω
    rw [State.coalesce_eq_ite _ a b _ x]
    split_ifs <;> rfl
  simp_rw [e]
  have hm := hS.measurableSet_sites_preimage fun ms => a < ms.length ∧ b < ms.length
  simp only [List.length_map] at hm
  refine GoodState.ite hm ?_ ⟨hS.sites, hS.trees, hS.found, hS.time⟩
  refine ⟨fun ms => ?_, fun i => ?_, hS.found, hS.time⟩
  · have := hS.measurableSet_sites_preimage fun ms' => (ms'.eraseIdx b).eraseIdx a ++
      [ms'.getD a ∅ ∪ ms'.getD b ∅] = ms
    convert this using 2 with ω
    simp only [List.map_append, List.map_cons, List.map_nil, ← List.eraseIdx_map,
      Lineage.coalesce, hudson_getD_sites]
  · simp only [List.map_append, List.map_cons, List.map_nil, ← List.eraseIdx_map]
    refine ((hS.trees i).eraseIdx b |>.eraseIdx a).append ?_
    have hj := ((hS.trees i).getD a x).join ((hS.trees i).getD b x) hτ
    have e : ∀ ω, [((S ω).1.lins.getD a (nilLineage x)).coalesce
        ((S ω).1.lins.getD b (nilLineage x)) (τ ω) |>.tree i] =
        if i ∈ ((S ω).1.lins.getD a (nilLineage x)).sites then
          (if i ∈ ((S ω).1.lins.getD b (nilLineage x)).sites then
            [(((S ω).1.lins.map fun l => l.tree i).getD a (TimedTree.leaf x 0)).join
              (((S ω).1.lins.map fun l => l.tree i).getD b (TimedTree.leaf x 0)) (τ ω)]
          else [((S ω).1.lins.map fun l => l.tree i).getD a (TimedTree.leaf x 0)])
        else [((S ω).1.lins.map fun l => l.tree i).getD b (TimedTree.leaf x 0)] := by
      intro ω
      simp only [Lineage.coalesce, hudson_getD_tree]
      split_ifs <;> rfl
    simp_rw [e]
    exact Phylogenetics.GoodForest.ite (hS.measurableSet_mem_sites a x i)
      (Phylogenetics.GoodForest.ite (hS.measurableSet_mem_sites b x i) hj.singleton
        ((hS.trees i).getD a x).singleton) ((hS.trees i).getD b x).singleton

/-- **A recombination** of a fixed position keeps states good. -/
theorem recombine (hS : GoodState S) (x : X) (a b : ℕ) :
    GoodState fun ω => ((S ω).1.recombine a b, (S ω).2) := by
  have e : ∀ ω, ((S ω).1.recombine a b, (S ω).2) =
      if a < (S ω).1.lins.length then
        ((⟨(S ω).1.lins.eraseIdx a ++ [((S ω).1.lins.getD a (nilLineage x)).left b,
          ((S ω).1.lins.getD a (nilLineage x)).right b], (S ω).1.found⟩ : State X k), (S ω).2)
      else S ω := by
    intro ω
    rw [State.recombine_eq_ite _ a b x]
    split_ifs <;> rfl
  simp_rw [e]
  have hm := hS.measurableSet_sites_preimage fun ms => a < ms.length
  simp only [List.length_map] at hm
  refine GoodState.ite hm ?_ ⟨hS.sites, hS.trees, hS.found, hS.time⟩
  refine ⟨fun ms => ?_, fun i => ?_, hS.found, hS.time⟩
  · have := hS.measurableSet_sites_preimage fun ms' => ms'.eraseIdx a ++
      [(ms'.getD a ∅).filter (fun i : Fin k => (i : ℕ) ≤ b),
        (ms'.getD a ∅).filter (fun i : Fin k => b < (i : ℕ))] = ms
    convert this using 2 with ω
    simp only [List.map_append, List.map_cons, List.map_nil, ← List.eraseIdx_map,
      Lineage.left, Lineage.right, hudson_getD_sites]
  · simp only [List.map_append, List.map_cons, List.map_nil, ← List.eraseIdx_map, Lineage.left,
      Lineage.right, hudson_getD_tree]
    exact ((hS.trees i).eraseIdx a).append (((hS.trees i).getD a x).singleton.append
      ((hS.trees i).getD a x).singleton)

/-- A fixed event keeps states good. -/
theorem apply (hS : GoodState S) (x : X) (e : Event) {τ : Ω → ℝ} (hτ : Measurable τ) :
    GoodState fun ω => ((S ω).1.apply e (τ ω), (S ω).2) := by
  rcases e with ⟨a, b⟩ | ⟨a, b⟩
  · exact hS.coalesce x a b hτ
  · exact hS.recombine x a b

end GoodState

/-! ### Settling -/

/-- The material and the trees, without heights, of the sites of a lineage. -/
def Lineage.shape (l : Lineage X k) : Finset (Fin k) × (Fin k → GeneTree X) :=
  (l.sites, fun i => (l.tree i).tree)

/-- The material and the shapes of a lineage after settling. -/
def settleShape (p : Finset (Fin k) × (Fin k → GeneTree X)) :
    Finset (Fin k) × (Fin k → GeneTree X) :=
  (p.1.filter fun i => ¬ (p.2 i).leafSet = univ, p.2)

private theorem hudson_eq_of_map (L : List (Lineage X k))
    (b : List (Finset (Fin k) × (Fin k → GeneTree X))) (h1 : L.map Lineage.sites = b.map Prod.fst)
    (h2 : ∀ i, (L.map fun l => (l.tree i).tree) = b.map fun p => p.2 i) :
    L.map Lineage.shape = b := by
  induction L generalizing b with
  | nil => cases b <;> simp_all
  | cons l L ih =>
    cases b with
    | nil => simp at h1
    | cons p b =>
      simp only [List.map_cons, List.cons.injEq] at h1 h2 ⊢
      refine ⟨?_, ih b h1.2 fun i => (h2 i).2⟩
      exact Prod.ext h1.1 (funext fun i => (h2 i).1)

namespace GoodState

variable {S : Ω → State X k × ℝ}

/-- The shapes of the lineages of a good state have measurable fibers. -/
private theorem measurableSet_shape (hS : GoodState S)
    (b : List (Finset (Fin k) × (Fin k → GeneTree X))) :
    MeasurableSet {ω | (S ω).1.lins.map Lineage.shape = b} := by
  have : {ω | (S ω).1.lins.map Lineage.shape = b} = {ω | (S ω).1.lins.map Lineage.sites =
      b.map Prod.fst} ∩ ⋂ i, {ω | ((S ω).1.lins.map fun l => l.tree i).map TimedTree.tree =
        b.map fun p => p.2 i} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, List.map_map,
      Function.comp_def]
    constructor
    · rintro rfl
      exact ⟨by simp [List.map_map, Function.comp_def, Lineage.shape],
        fun i => by simp [List.map_map, Function.comp_def, Lineage.shape]⟩
    · rintro ⟨h1, h2⟩
      exact hudson_eq_of_map _ b h1 h2
  rw [this]
  exact (hS.sites _).inter (MeasurableSet.iInter fun i => (hS.trees i).tree _)

/-- Any property of the shapes of the lineages of a good state defines a measurable set. -/
private theorem measurableSet_shape_preimage (hS : GoodState S)
    (P : List (Finset (Fin k) × (Fin k → GeneTree X)) → Prop) :
    MeasurableSet {ω | P ((S ω).1.lins.map Lineage.shape)} :=
  measurableSet_preimage_of_countable_fibers hS.measurableSet_shape {b | P b}

/-- **Settling keeps states good.** -/
theorem settle (hS : GoodState S) (x : X) : GoodState fun ω => ((S ω).1.settle, (S ω).2) := by
  have hsh : ∀ s : State X k, s.settle.lins.map Lineage.sites =
      (((s.lins.map Lineage.shape).map settleShape).filter fun p => p.1.Nonempty).map Prod.fst := by
    intro s
    simp only [State.settle, List.map_map, List.filter_map]
    rfl
  have hmask : ∀ (s : State X k) (i : Fin k), s.settle.lins.map (fun l => l.tree i) =
      maskF ((s.lins.map Lineage.shape).map fun p => decide (settleShape p).1.Nonempty)
        (s.lins.map fun l => l.tree i) := by
    intro s i
    simp only [State.settle, List.map_map]
    rw [List.filter_map, List.map_map, hudson_map_filter_eq_maskF]
    rfl
  have hfound : ∀ (s : State X k) (i : Fin k), (s.settle.found i).toList =
      if maskF ((s.lins.map Lineage.shape).map fun p => decide (i ∈ p.1 ∧ (p.2 i).leafSet = univ))
        (s.lins.map fun l => l.tree i) = [] then (s.found i).toList
      else [(maskF ((s.lins.map Lineage.shape).map fun p =>
        decide (i ∈ p.1 ∧ (p.2 i).leafSet = univ)) (s.lins.map fun l => l.tree i)).getD 0
          (TimedTree.leaf x 0)] := by
    intro s i
    have e := hudson_map_find? s.lins (fun l => decide (i ∈ l.sites ∧ l.Complete i))
      (fun l => l.tree i)
    rw [hudson_filterMap_eq_maskF] at e
    have e3 : (s.lins.map Lineage.shape).map (fun p => decide (i ∈ p.1 ∧ (p.2 i).leafSet = univ)) =
        s.lins.map fun l => decide (i ∈ l.sites ∧ l.Complete i) := by
      rw [List.map_map]
      rfl
    rw [e3]
    simp only [State.settle]
    rcases hf : s.lins.find? (fun l => decide (i ∈ l.sites ∧ l.Complete i)) with _ | l
    · rw [hf, Option.map_none] at e
      simp only [hf]
      rw [List.head?_eq_none_iff.1 e.symm, ite_eq_left rfl]
    · rw [hf, Option.map_some] at e
      obtain ⟨tl, htl⟩ := List.head?_eq_some_iff.1 e.symm
      simp only [hf]
      rw [htl]
      simp
  refine ⟨fun ms => ?_, fun i => ?_, fun i => ?_, hS.time⟩
  · simp_rw [hsh]
    exact hS.measurableSet_shape_preimage fun b =>
      ((b.map settleShape).filter fun p => p.1.Nonempty).map Prod.fst = ms
  · simp_rw [hmask]
    have hN : ∀ m : List Bool, MeasurableSet {ω | ((S ω).1.lins.map Lineage.shape).map
        (fun p => decide (settleShape p).1.Nonempty) = m} := fun m =>
      hS.measurableSet_shape_preimage fun b =>
        b.map (fun p => decide (settleShape p).1.Nonempty) = m
    exact Phylogenetics.GoodForest.comp_countable hN fun m =>
      hudson_goodForest_maskF x m (hS.trees i)
  · simp_rw [hfound]
    have hN : ∀ m : List Bool, MeasurableSet {ω | ((S ω).1.lins.map Lineage.shape).map
        (fun p => decide (i ∈ p.1 ∧ (p.2 i).leafSet = univ)) = m} := fun m =>
      hS.measurableSet_shape_preimage fun b =>
        b.map (fun p => decide (i ∈ p.1 ∧ (p.2 i).leafSet = univ)) = m
    refine Phylogenetics.GoodForest.comp_countable hN (L := fun m ω =>
      if maskF m ((S ω).1.lins.map fun l => l.tree i) = [] then ((S ω).1.found i).toList
      else [(maskF m ((S ω).1.lins.map fun l => l.tree i)).getD 0 (TimedTree.leaf x 0)])
      fun m => ?_
    have hm := hudson_goodForest_maskF x m (hS.trees i)
    exact Phylogenetics.GoodForest.ite (hudson_goodForest_ite_nil hm) (hS.found i)
      (hm.getD 0 x).singleton

end GoodState

/-! ### Steps -/

/-- The breakpoints strictly inside the span of the material `m`. -/
def breaksOf (m : Finset (Fin k)) : List ℕ :=
  (List.range k).filter fun b => decide (∃ i ∈ m, (i : ℕ) ≤ b) && decide (∃ i ∈ m, b < i)

/-- The events of a state with the materials `ms`, with their rates. -/
def eventsOf (r : ℕ → ℝ) (ms : List (Finset (Fin k))) : List (Event × ℝ) :=
  (lineagePairs ms.length).map (fun p => (Sum.inl p, 1)) ++
    ms.zipIdx.flatMap fun ma => (breaksOf ma.1).map fun b => (Sum.inr (ma.2, b), r b)

/-- The events of a state depend only on the materials of its lineages. -/
private theorem events_eq (r : ℕ → ℝ) (s : State X k) :
    events r s = eventsOf r (s.lins.map Lineage.sites) := by
  unfold events eventsOf
  rw [List.length_map, List.zipIdx_map, List.flatMap_map]
  rfl

/-- The total rate of a state depends only on the materials of its lineages. -/
private theorem rate_eq (r : ℕ → ℝ) (s : State X k) :
    rate r s = ((eventsOf r (s.lins.map Lineage.sites)).map Prod.snd).sum := by
  rw [rate, events_eq]

/-- The values `x` that pick a given event are a measurable set. -/
private theorem measurableSet_pickEvent {α : Type*} :
    ∀ (l : List (α × ℝ)) (oe : Option α), MeasurableSet {x : ℝ | pickEvent l x = oe}
  | [], oe => by
    simp only [pickEvent]
    exact MeasurableSet.const _
  | (e, w) :: rest, oe => by
    have h := measurableSet_pickEvent rest oe
    have : {x : ℝ | pickEvent ((e, w) :: rest) x = oe} =
        ({x | x < w} ∩ {_x | some e = oe}) ∪ ({x | ¬ x < w} ∩ (fun x => x - w) ⁻¹'
          {x | pickEvent rest x = oe}) := by
      ext x
      simp only [pickEvent, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff,
        Set.mem_preimage]
      split_ifs with hx <;> simp [hx]
    rw [this]
    exact ((measurableSet_lt measurable_id measurable_const).inter (MeasurableSet.const _)).union
      ((measurableSet_lt measurable_id measurable_const).compl.inter
        ((measurable_id.sub_const w) h))

namespace GoodState

variable {S : Ω → State X k × ℝ}

/-- A settled event at a measurable height, after a good state, is good. -/
theorem applySettle (hS : GoodState S) (x : X) (e : Event) {τ : Ω → ℝ} (hτ : Measurable τ) :
    GoodState fun ω => (((S ω).1.apply e (τ ω)).settle, τ ω) :=
  ((hS.apply x e hτ).settle x).withTime hτ

/-- **A step of a population keeps states good**: whether it happens is a measurable event, and
the state after it (or before it, if it does not happen) is good. -/
theorem stepPop (hS : GoodState S) (x : X) (r : ℕ → ℝ) (top : WithTop ℝ) {P : Ω → ℝ × ℝ}
    (hP : Measurable P) :
    MeasurableSet {ω | (Caster.Hudson.stepPop r top (P ω) (S ω)).isSome} ∧
      GoodState fun ω => (Caster.Hudson.stepPop r top (P ω) (S ω)).getD (S ω) := by
  set R : List (Finset (Fin k)) → ℝ := fun ms => ((eventsOf r ms).map Prod.snd).sum
  let N : Ω → List (Finset (Fin k)) × Option Event := fun ω =>
    ((S ω).1.lins.map Lineage.sites,
      pickEvent (eventsOf r ((S ω).1.lins.map Lineage.sites))
        ((P ω).2 * R ((S ω).1.lins.map Lineage.sites)))
  have hN : ∀ b, MeasurableSet {ω | N ω = b} := by
    intro b
    have : {ω | N ω = b} = {ω | (S ω).1.lins.map Lineage.sites = b.1} ∩
        {ω | pickEvent (eventsOf r b.1) ((P ω).2 * R b.1) = b.2} := by
      ext ω
      simp only [N, Prod.ext_iff, Set.mem_ofPred_eq, Set.mem_inter_iff]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, by rw [← h1]; exact h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, by rw [h1]; exact h2⟩
    rw [this]
    exact (hS.sites _).inter ((measurable_snd.comp hP).mul_const _
      (measurableSet_pickEvent _ b.2))
  have hstep : ∀ ω, Caster.Hudson.stepPop r top (P ω) (S ω) =
      if 0 < R (N ω).1 ∧ (((S ω).2 + (P ω).1 / R (N ω).1 : ℝ) : WithTop ℝ) < top then
        (N ω).2.map fun e => (((S ω).1.apply e ((S ω).2 + (P ω).1 / R (N ω).1)).settle,
          (S ω).2 + (P ω).1 / R (N ω).1)
      else none := by
    intro ω
    unfold Caster.Hudson.stepPop
    rw [rate_eq, events_eq]
  have hcond : ∀ ms : List (Finset (Fin k)), MeasurableSet {ω | 0 < R ms ∧
      (((S ω).2 + (P ω).1 / R ms : ℝ) : WithTop ℝ) < top} := fun ms =>
    (MeasurableSet.const _).inter (Measurable.measurableSet_coe_lt
      (hS.time.add ((measurable_fst.comp hP).div_const _)) top)
  constructor
  · simp_rw [hstep]
    refine measurableSet_of_countable_fibers hN (P := fun b ω => (if 0 < R b.1 ∧
      (((S ω).2 + (P ω).1 / R b.1 : ℝ) : WithTop ℝ) < top then b.2.map fun e =>
        (((S ω).1.apply e ((S ω).2 + (P ω).1 / R b.1)).settle, (S ω).2 + (P ω).1 / R b.1)
      else none).isSome) fun b => ?_
    rcases b with ⟨ms, _ | e⟩
    · convert MeasurableSet.empty using 1
      ext ω
      simp only [Option.map_none, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      split_ifs <;> simp
    · convert hcond ms using 1
      ext ω
      simp only [Option.map_some, Set.mem_ofPred_eq]
      split_ifs with h
      · exact iff_of_true rfl h
      · exact iff_of_false (by simp) h
  · simp_rw [hstep]
    refine comp_countable hN (S := fun b ω => (if 0 < R b.1 ∧
      (((S ω).2 + (P ω).1 / R b.1 : ℝ) : WithTop ℝ) < top then b.2.map fun e =>
        (((S ω).1.apply e ((S ω).2 + (P ω).1 / R b.1)).settle, (S ω).2 + (P ω).1 / R b.1)
      else none).getD (S ω)) fun b => ?_
    rcases b with ⟨ms, _ | e⟩
    · convert hS using 1
      funext ω
      simp only [Option.map_none]
      split_ifs <;> rfl
    · have hτ : Measurable fun ω => (S ω).2 + (P ω).1 / R ms :=
        hS.time.add ((measurable_fst.comp hP).div_const _)
      have := GoodState.ite (hcond ms) (hS.applySettle x e hτ) hS
      convert this using 2 with ω
      split_ifs <;> rfl

/-- **The steps of a population keep states good.** -/
theorem runPop (x : X) (r : ℕ → ℝ) (top : WithTop ℝ) :
    ∀ (n : ℕ) {S : Ω → State X k × ℝ} {W : Ω → ℕ → ℝ × ℝ}, GoodState S → Measurable W →
      GoodState fun ω => Caster.Hudson.runPop r top n (S ω) (W ω)
  | 0, S, W, hS, _ => by simpa [Caster.Hudson.runPop] using hS
  | n + 1, S, W, hS, hW => by
    have h0 : Measurable fun ω => W ω 0 := (measurable_pi_apply 0).comp hW
    have hst := hS.stepPop x r top h0
    have hsh : Measurable fun ω => fun m => W ω (m + 1) :=
      measurable_pi_iff.2 fun m => (measurable_pi_apply (m + 1)).comp hW
    have e : ∀ ω, Caster.Hudson.runPop r top (n + 1) (S ω) (W ω) =
        if (Caster.Hudson.stepPop r top (W ω 0) (S ω)).isSome then
          Caster.Hudson.runPop r top n ((Caster.Hudson.stepPop r top (W ω 0) (S ω)).getD (S ω))
            fun m => W ω (m + 1)
        else S ω := by
      intro ω
      rw [Caster.Hudson.runPop]
      rcases Caster.Hudson.stepPop r top (W ω 0) (S ω) <;> rfl
    simp_rw [e]
    exact GoodState.ite hst.1 (runPop x r top n hst.2 hsh) hS

/-- Whether the run leaves the population at the step `n` is a measurable event. -/
theorem measurableSet_stop (hS : GoodState S) (x : X) (r : ℕ → ℝ) (top : WithTop ℝ)
    {W : Ω → ℕ → ℝ × ℝ} (hW : Measurable W) (n : ℕ) :
    MeasurableSet {ω | Caster.Hudson.stepPop r top (W ω n)
      (Caster.Hudson.runPop r top n (S ω) (W ω)) = none} := by
  have h := ((GoodState.runPop x r top n hS hW).stepPop x r top
    ((measurable_pi_apply n).comp hW)).1.compl
  convert h using 1
  ext ω
  simp

/-- **The state leaving a population is good** (at any measurable height). -/
theorem outPop (hS : GoodState S) (x : X) (r : ℕ → ℝ) (top : WithTop ℝ) {W : Ω → ℕ → ℝ × ℝ}
    (hW : Measurable W) {τ : Ω → ℝ} (hτ : Measurable τ) :
    GoodState fun ω => (Caster.Hudson.outPop r top (S ω) (W ω), τ ω) := by
  classical
  let N : Ω → Option ℕ := fun ω =>
    if h : ∃ n, Caster.Hudson.stepPop r top (W ω n) (Caster.Hudson.runPop r top n (S ω) (W ω)) =
      none then some (Nat.find h) else none
  have hstop := hS.measurableSet_stop x r top hW
  have hN : ∀ b, MeasurableSet {ω | N ω = b} := by
    intro b
    rcases b with _ | n
    · have : {ω | N ω = none} = ⋂ n, {ω | Caster.Hudson.stepPop r top (W ω n)
          (Caster.Hudson.runPop r top n (S ω) (W ω)) = none}ᶜ := by
        ext ω
        simp only [N, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff]
        split_ifs with h
        · simpa using h
        · simp only [not_exists] at h
          simpa using h
      rw [this]
      exact MeasurableSet.iInter fun n => (hstop n).compl
    · have : {ω | N ω = some n} = {ω | Caster.Hudson.stepPop r top (W ω n)
          (Caster.Hudson.runPop r top n (S ω) (W ω)) = none} ∩
            ⋂ m ∈ Finset.range n, {ω | Caster.Hudson.stepPop r top (W ω m)
              (Caster.Hudson.runPop r top m (S ω) (W ω)) = none}ᶜ := by
        ext ω
        simp only [N, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff,
          Finset.mem_range]
        split_ifs with h
        · rw [Option.some_inj, Nat.find_eq_iff]
        · simp only [false_iff, not_and]
          simp only [not_exists] at h
          exact fun h' => absurd h' (h n)
      rw [this]
      exact (hstop n).inter (MeasurableSet.biInter (Set.to_countable _) fun m _ => (hstop m).compl)
  have e : ∀ ω, (Caster.Hudson.outPop r top (S ω) (W ω), τ ω) =
      match N ω with
      | some n => ((Caster.Hudson.runPop r top n (S ω) (W ω)).1, τ ω)
      | none => ((S ω).1, τ ω) := by
    intro ω
    simp only [Caster.Hudson.outPop, N]
    split_ifs <;> rfl
  simp_rw [e]
  refine comp_countable hN (S := fun b ω => match b with
    | some n => ((Caster.Hudson.runPop r top n (S ω) (W ω)).1, τ ω)
    | none => ((S ω).1, τ ω)) fun b => ?_
  rcases b with _ | n
  · exact hS.withTime hτ
  · exact (GoodState.runPop x r top n hS hW).withTime hτ

/-- **The forest of a site of a good state is good.** -/
theorem forest (hS : GoodState S) (x : X) (j : Fin k) :
    GoodForest fun ω => (S ω).1.forest j := by
  have e : ∀ s : State X k, s.forest j =
      maskF ((s.lins.map Lineage.sites).map fun m => decide (j ∈ m))
        (s.lins.map fun l => l.tree j) ++ (s.found j).toList := by
    intro s
    rw [State.forest_eq, List.map_map]
    exact congrArg (· ++ _) (hudson_filterMap_eq_maskF' s.lins (fun l => j ∈ l.sites) _)
  simp_rw [e]
  refine Phylogenetics.GoodForest.append ?_ (hS.found j)
  exact Phylogenetics.GoodForest.comp_countable (N := fun ω => ((S ω).1.lins.map Lineage.sites).map
    fun m => decide (j ∈ m)) (fun m => hS.measurableSet_sites_preimage fun ms =>
      ms.map (fun m => decide (j ∈ m)) = m) fun m => hudson_goodForest_maskF x m (hS.trees j)

/-- The union of two good states is good. -/
theorem append {S₁ S₂ : Ω → State X k × ℝ} (h₁ : GoodState S₁) (h₂ : GoodState S₂)
    {τ : Ω → ℝ} (hτ : Measurable τ) :
    GoodState fun ω => ((S₁ ω).1.append (S₂ ω).1, τ ω) := by
  refine ⟨fun ms => ?_, fun i => ?_, fun i => ?_, hτ⟩
  · have hN : ∀ b : List (Finset (Fin k)) × List (Finset (Fin k)), MeasurableSet
        {ω | ((S₁ ω).1.lins.map Lineage.sites, (S₂ ω).1.lins.map Lineage.sites) = b} := by
      intro b
      simp only [Prod.ext_iff, Set.ofPred_and]
      exact (h₁.sites _).inter (h₂.sites _)
    have := measurableSet_preimage_of_countable_fibers hN {b | b.1 ++ b.2 = ms}
    simpa [State.append, List.map_append] using this
  · simpa [State.append, List.map_append] using (h₁.trees i).append (h₂.trees i)
  · have e : ∀ ω, (((S₁ ω).1.append (S₂ ω).1).found i).toList =
        if ((S₁ ω).1.found i).toList = [] then ((S₂ ω).1.found i).toList
        else ((S₁ ω).1.found i).toList := by
      intro ω
      simp only [State.append]
      rcases (S₁ ω).1.found i <;> rfl
    simp_rw [e]
    exact Phylogenetics.GoodForest.ite (hudson_goodForest_ite_nil (h₁.found i)) (h₂.found i)
      (h₁.found i)

end GoodState

/-! ### The species tree -/

section SpeciesTree

variable (σ : SpeciesTree X) (r : ℕ → ℝ)

/-- **The states entering and leaving the populations are good** functions of the sources. -/
theorem goodState_enteringState_leavingState (x : X) :
    ∀ (n : ℕ) {A : Finset X}, A.card = n →
      GoodState (fun η : Finset X → ℕ → ℝ × ℝ => (enteringState (k := k) σ r η A, (0 : ℝ))) ∧
        GoodState (fun η : Finset X → ℕ → ℝ × ℝ => (leavingState (k := k) σ r η A, (0 : ℝ))) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A hn
  have hent : GoodState (fun η : Finset X → ℕ → ℝ × ℝ =>
      (enteringState (k := k) σ r η A, (0 : ℝ))) := by
    have hch : ∀ L : List (Finset X), (∀ B ∈ L, B.card < n) →
        GoodState (fun η : Finset X → ℕ → ℝ × ℝ => ((L.map fun B =>
          leavingState (k := k) σ r η B).foldr State.append State.empty, (0 : ℝ))) := by
      intro L hL
      induction L with
      | nil => exact GoodState.const (Ω := Finset X → ℕ → ℝ × ℝ) (State.empty, (0 : ℝ))
      | cons B L ihL =>
        simp only [List.map_cons, List.foldr_cons]
        exact GoodState.append (ih B.card (hL B List.mem_cons_self) rfl).2
          (ihL fun B' hB' => hL B' (List.mem_cons_of_mem _ hB')) measurable_const
    have hF := hch (childClusters σ.clusters A).toList fun B hB => by
      rw [← hn]
      exact Finset.card_lt_card (mem_childClusters.1 (Finset.mem_toList.1 hB)).2.1
    unfold enteringState
    exact ((GoodState.const ((⟨if A.card = 1 then A.toList.map fun x =>
      sample k x (speciesHeight σ A) else [], fun _ => none⟩ : State X k), (0 : ℝ))).append hF
      measurable_const).settle x
  refine ⟨hent, ?_⟩
  simp_rw [leavingState_eq]
  exact (hent.withTime (τ := fun _ => speciesHeight σ A) measurable_const).outPop x r _
    (measurable_pi_apply A) measurable_const

/-- The steps of the root population are good functions of the sources. -/
private theorem goodState_rootRun (x : X) (m : ℕ) :
    GoodState fun η : Finset X → ℕ → ℝ × ℝ => rootRun (k := k) σ r η m :=
  GoodState.runPop x r _ m ((goodState_enteringState_leavingState σ r x _ rfl).1.withTime
    measurable_const) (measurable_pi_apply univ)

/-- The clusters and heights of a timed tree, from the forest of that tree alone. -/
def profileOfObs (o : ForestObs X) : (Finset X × Finset (Finset X)) × (Finset X → ℝ) :=
  ((o.1.1.sup id, o.1.2), o.2)

theorem profileOfObs_forestObs (T : TimedTree X) :
    profileOfObs (forestObs [T]) = T.profile := by
  rw [forestObs_singleton]
  simp [profileOfObs, TimedTree.profile, TimedTree.shape]

theorem measurable_profileOfObs : Measurable (profileOfObs (X := X)) :=
  ((measurable_of_countable fun q : Finset (Finset X) × Finset (Finset X) => (q.1.sup id, q.2)).comp
    measurable_fst).prodMk measurable_snd

/-- **The genealogies are measurable**: their clusters and the heights of their clusters are a
measurable function of the sources. -/
theorem measurable_genealogy :
    Measurable fun η : Finset X → ℕ → ℝ × ℝ => fun j : Fin k => (genealogy σ r η j).profile := by
  classical
  obtain ⟨x, -⟩ := σ.nonempty_of_mem univ σ.univ_mem
  refine measurable_pi_iff.2 fun j => ?_
  let N : (Finset X → ℕ → ℝ × ℝ) → Option ℕ := fun η =>
    if h : ∃ n, ((rootRun (k := k) σ r η n).1.found j).isSome then some (Nat.find h) else none
  have hfs : ∀ m, MeasurableSet {η : Finset X → ℕ → ℝ × ℝ |
      ((rootRun (k := k) σ r η m).1.found j).isSome} := by
    intro m
    have := hudson_goodForest_ite_nil ((goodState_rootRun σ r x m).found j)
    convert this.compl using 1
    ext η
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
    rcases (rootRun (k := k) σ r η m).1.found j <;> simp
  have hN : ∀ b, MeasurableSet {η | N η = b} := by
    intro b
    rcases b with _ | n
    · have : {η | N η = none} = ⋂ n, {η | ((rootRun (k := k) σ r η n).1.found j).isSome}ᶜ := by
        ext η
        simp only [N, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff]
        by_cases h : ∃ n, ((rootRun (k := k) σ r η n).1.found j).isSome
        · rw [dite_eq_left h]
          simp only [reduceCtorEq, false_iff, not_forall, not_not]
          exact h
        · rw [dite_eq_right h]
          simp only [true_iff]
          exact fun n hn => h ⟨n, hn⟩
      rw [this]
      exact MeasurableSet.iInter fun n => (hfs n).compl
    · have : {η | N η = some n} = {η | ((rootRun (k := k) σ r η n).1.found j).isSome} ∩
          ⋂ m ∈ Finset.range n, {η | ((rootRun (k := k) σ r η m).1.found j).isSome}ᶜ := by
        ext η
        simp only [N, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff,
          Finset.mem_range]
        split_ifs with h
        · rw [Option.some_inj, Nat.find_eq_iff]
        · simp only [false_iff, not_and]
          simp only [not_exists] at h
          exact fun h' => absurd h' (h n)
      rw [this]
      exact (hfs n).inter (MeasurableSet.biInter (Set.to_countable _) fun m _ => (hfs m).compl)
  have e : ∀ η, (genealogy σ r η j).profile = profileOfObs (forestObs (match N η with
      | some n => [((rootRun (k := k) σ r η n).1.found j).getD (defaultTree σ)]
      | none => [defaultTree σ])) := by
    intro η
    simp only [genealogy, N]
    split_ifs <;> simp only [profileOfObs_forestObs]
  simp_rw [e]
  refine measurable_profileOfObs.comp (Phylogenetics.GoodForest.measurable_forestObs
    (Phylogenetics.GoodForest.comp_countable hN (L := fun b η => match b with
      | some n => [((rootRun (k := k) σ r η n).1.found j).getD (defaultTree σ)]
      | none => [defaultTree σ]) fun b => ?_))
  rcases b with _ | n
  · exact Phylogenetics.GoodForest.const _
  · have hf := (goodState_rootRun σ r x n).found j
    have e2 : ∀ η, [((rootRun (k := k) σ r η n).1.found j).getD (defaultTree σ)] =
        if ((rootRun (k := k) σ r η n).1.found j).toList = [] then [defaultTree σ]
        else ((rootRun (k := k) σ r η n).1.found j).toList := by
      intro η
      rcases (rootRun (k := k) σ r η n).1.found j <;> rfl
    simp_rw [e2]
    exact Phylogenetics.GoodForest.ite (hudson_goodForest_ite_nil hf)
      (Phylogenetics.GoodForest.const _) hf

end SpeciesTree

end Caster.Hudson
