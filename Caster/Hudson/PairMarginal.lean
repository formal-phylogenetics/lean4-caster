module

public import Caster.Hudson.PairLump

/-!
# The genealogies of two sites under the coalescent with recombination

The joint law of the clusters and heights of the genealogies of two sites `i < i'` depends only on
the species tree `σ` and on the total recombination rate `∑_{i ≤ b < i'} r b` between them: it is
the law `pairLaw σ R` of the genealogies of the two sites of a genome of two sites with rate `R`
between them (`hudson_pair_marginal`). The other sites and the rates outside `[i, i')` do not
change it.

## Proof

In each population, the law of the pair view of the state leaving it is a kernel of the pair view
of the state entering it, the same for every genome with the same rate `R` between the two sites
(`map_outPop_pairView`, from `pairLeaveP_eq`): the genome of two sites decoded from the view
(`pairDecode`). So is the law of the eventual forests of the two sites in the root population
(`map_evPair`, from `pairEvP_eq`). The pair view entering a population is made of the pair views
leaving its children (`pairView_enteringState`), which are independent, so by induction on the
clusters the laws of the pair views agree for any two genomes with the same `R`
(`map_pairView_leaving_eq`), as in `map_leaving_eq`. The genealogies are read from the eventual
forests in the root population (`profile_genealogy_of_card`).
-/

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

open Finset MeasureTheory ProbabilityTheory Phylogenetics Wastral
open scoped ENNReal

namespace Caster.Hudson

variable {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}

/-! ### The kernels of the genome of two sites -/

/-- The law of the pair view leaving a population of top `T`, from the genome of two sites with
rate `R` decoded from the view `o` at height `t`. -/
def leaveKernel (R T t : ℝ) (o : PairView X) : Measure (PairView X) :=
  popSourceLaw.map fun ω => pairView 0 1 (outPopD (fun _ => R) T (pairDecode o, t) ω)

/-- The law of the eventual forests of the two sites in a population of top `top`, from the
genome of two sites with rate `R` decoded from the view `o` at height `t`. -/
def evKernel (R : ℝ) (top : WithTop ℝ) (t : ℝ) (o : PairView X) :
    Measure (ForestObs X × ForestObs X) :=
  popSourceLaw.map (evPair (fun _ => R) top 0 1 (pairDecode o, t))

theorem pairRate_two (R : ℝ) : pairRate (fun _ => R) (0 : Fin 2) 1 = R := by
  simp [pairRate]

theorem measurable_leaveKernel [Nonempty X] (R T t : ℝ) :
    Measurable (leaveKernel (X := X) R T t) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  have hm : ∀ o : PairView X, Measurable fun ω =>
      pairView 0 1 (outPopD (fun _ => R) T (pairDecode o, t) ω) := fun o =>
    (GoodState.const (Ω := ℕ → ℝ × ℝ) (pairDecode o, t)).measurable_pairView_outPopD _ T
      measurable_id 0 1
  have e : (fun o => leaveKernel (X := X) R T t o B) =
      fun o => pairLeaveP (fun _ => R) T 0 1 B (pairDecode o, t) := by
    funext o
    rw [leaveKernel, Measure.map_apply (hm o) hB]
    rfl
  rw [e]
  exact (GoodState.pairDecode measurable_id measurable_const).measurable_pairLeaveP _ T 0 1 hB

theorem measurable_evKernel [Nonempty X] (R : ℝ) (top : WithTop ℝ) (t : ℝ) :
    Measurable (evKernel (X := X) R top t) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  have hm : ∀ o : PairView X, Measurable (evPair (fun _ => R) top 0 1 (pairDecode o, t)) :=
    fun o => (GoodState.const (Ω := ℕ → ℝ × ℝ) (pairDecode o, t)).measurable_evPair _ top 0 1
      measurable_id
  have e : (fun o => evKernel (X := X) R top t o B) =
      fun o => popSourceLaw (Prod.mk o ⁻¹' {q : PairView X × (ℕ → ℝ × ℝ) |
        evPair (fun _ => R) top 0 1 (pairDecode q.1, t) q.2 ∈ B}) := by
    funext o
    rw [evKernel, Measure.map_apply (hm o) hB]
    rfl
  rw [e]
  exact measurable_measure_prodMk_left
    (((GoodState.pairDecode measurable_fst measurable_const).measurable_evPair _ top 0 1
      measurable_snd) hB)

/-! ### The kernels give the laws of any genome -/

/-- **The pair view leaving a population of finite length** has the law `leaveKernel` of the pair
view entering it. -/
theorem map_outPop_pairView [Nonempty X] {r : ℕ → ℝ} (hr : ∀ b, 0 ≤ r b) {a a' : Fin k}
    (haa' : a < a') (T : ℝ) {s : State X k} (hv : s.Valid) (hset : s.Settled) (t : ℝ) :
    popSourceLaw.map (fun ω => pairView a a' (outPop r T (s, t) ω)) =
      leaveKernel (pairRate r a a') T t (pairView a a' s) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have hd := pairDecode_spec (State.realizable_pairView hv hset a a')
  ext B hB
  have hm₁ : Measurable fun ω => pairView a a' (outPop r T (s, t) ω) :=
    ((GoodState.const (Ω := ℕ → ℝ × ℝ) (s, t)).outPop x r T measurable_id
      (measurable_const (a := (0 : ℝ)))).measurable_pairView a a'
  have hm₂ : Measurable fun ω =>
      pairView 0 1 (outPopD (fun _ => pairRate r a a') T (pairDecode (pairView a a' s), t) ω) :=
    (GoodState.const (Ω := ℕ → ℝ × ℝ) _).measurable_pairView_outPopD _ T measurable_id 0 1
  rw [Measure.map_apply hm₁ hB, leaveKernel, Measure.map_apply hm₂ hB]
  have h1 : popSourceLaw ((fun ω => pairView a a' (outPop r T (s, t) ω)) ⁻¹' B) =
      pairLeaveP r T a a' B (s, t) := by
    refine measure_congr ((ae_outPopD_eq hr T (st := (s, t)) hv).mono fun ω h => ?_)
    show (ω ∈ {ω | pairView a a' (outPop r T (s, t) ω) ∈ B}) ↔
      (ω ∈ {ω | pairView a a' (outPopD r T (s, t) ω) ∈ B})
    simp only [Set.mem_ofPred_eq, h]
  rw [h1]
  exact pairLeaveP_eq hr (fun _ => (Finset.sum_nonneg fun b _ => hr b)) haa' (by decide)
    (pairRate_two _).symm T hB hv hset hd.2.1 hd.2.2 hd.1.symm t

/-- **The eventual forests of the two sites** have the law `evKernel` of the pair view. -/
theorem map_evPair [Nonempty X] {r : ℕ → ℝ} (hr : ∀ b, 0 ≤ r b) {a a' : Fin k}
    (haa' : a < a') (top : WithTop ℝ) {s : State X k} (hv : s.Valid) (hset : s.Settled)
    (t : ℝ) :
    popSourceLaw.map (evPair r top a a' (s, t)) =
      evKernel (pairRate r a a') top t (pairView a a' s) := by
  have hd := pairDecode_spec (State.realizable_pairView hv hset a a')
  ext B hB
  have hm₁ : Measurable (evPair r top a a' (s, t)) :=
    (GoodState.const (Ω := ℕ → ℝ × ℝ) (s, t)).measurable_evPair r top a a' measurable_id
  have hm₂ : Measurable (evPair (fun _ => pairRate r a a') top 0 1
      (pairDecode (pairView a a' s), t)) :=
    (GoodState.const (Ω := ℕ → ℝ × ℝ) _).measurable_evPair _ top 0 1 measurable_id
  rw [Measure.map_apply hm₁ hB, evKernel, Measure.map_apply hm₂ hB]
  exact pairEvP_eq hr (fun _ => (Finset.sum_nonneg fun b _ => hr b)) haa' (by decide)
    (pairRate_two _).symm top hB hv hset hd.2.1 hd.2.2 hd.1.symm t

/-! ### The pair view entering a population -/

/-- The union of two pair views. -/
def PairView.union (o o' : PairView X) : PairView X :=
  (o.1.union o'.1, o.2.1.union o'.2.1, o.2.2 ∪ o'.2.2)

/-- The pair view after settling: the links whose trees hold all the species are dropped. -/
def PairView.settle (o : PairView X) : PairView X :=
  (o.1, o.2.1, o.2.2.filter fun ℓ => ℓ.1 ≠ univ ∧ ℓ.2 ≠ univ)

/-- The pair view of the sampled lineages entering the population of the cluster `A`. -/
def sampleView (σ : SpeciesTree X) (A : Finset X) : PairView X :=
  (forestObs (if A.card = 1 then A.toList.map fun x => TimedTree.leaf x (speciesHeight σ A)
      else []),
    forestObs (if A.card = 1 then A.toList.map fun x => TimedTree.leaf x (speciesHeight σ A)
      else []),
    if A.card = 1 then A.image fun x => ({x}, {x}) else ∅)

/-- The empty pair view. -/
def PairView.empty : PairView X := (((∅, ∅), 0), ((∅, ∅), 0), ∅)

theorem measurable_pairView_union :
    Measurable fun p : PairView X × PairView X => p.1.union p.2 := by
  have hL : Measurable fun p : PairView X × PairView X => p.1.2.2 ∪ p.2.2.2 :=
    (measurable_of_countable fun q : Finset (Finset X × Finset X) ×
        Finset (Finset X × Finset X) => q.1 ∪ q.2).comp
      ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk
        (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  exact (hudson_measurable_union.comp ((measurable_fst.comp measurable_fst).prodMk
    (measurable_fst.comp measurable_snd))).prodMk
    ((hudson_measurable_union.comp
      ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
        (measurable_fst.comp (measurable_snd.comp measurable_snd)))).prodMk hL)

theorem measurable_pairView_settle : Measurable (PairView.settle (X := X)) :=
  measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
    ((measurable_of_countable fun L : Finset (Finset X × Finset X) =>
      L.filter fun ℓ => ℓ.1 ≠ univ ∧ ℓ.2 ≠ univ).comp (measurable_snd.comp measurable_snd)))

/-- The links after settling. -/
private theorem pairLinks_settle (a a' : Fin k) (s : State X k) :
    pairLinks a a' s.settle = (pairLinks a a' s).filter fun ℓ => ℓ.1 ≠ univ ∧ ℓ.2 ≠ univ := by
  ext ℓ
  simp only [Finset.mem_filter, mem_pairLinks, State.settle, List.mem_filter, List.mem_map]
  constructor
  · rintro ⟨l, ⟨⟨l₀, hl₀, rfl⟩, -⟩, ha, ha', rfl⟩
    have hmem : ∀ i, i ∈ l₀.settle.sites ↔ i ∈ l₀.sites ∧ ¬ l₀.Complete i :=
      fun i => Finset.mem_filter
    rw [hmem] at ha ha'
    exact ⟨⟨l₀, hl₀, ha.1, ha'.1, rfl⟩, ha.2, ha'.2⟩
  · rintro ⟨⟨l₀, hl₀, ha, ha', rfl⟩, h1, h2⟩
    have ha₂ : a ∈ l₀.settle.sites := Finset.mem_filter.2 ⟨ha, h1⟩
    have ha₂' : a' ∈ l₀.settle.sites := Finset.mem_filter.2 ⟨ha', h2⟩
    exact ⟨l₀.settle, ⟨⟨l₀, hl₀, rfl⟩, by simpa using ⟨a, ha₂⟩⟩, ha₂, ha₂', rfl⟩

/-- The links of a union of states. -/
private theorem pairLinks_append (a a' : Fin k) (s s' : State X k) :
    pairLinks a a' (s.append s') = pairLinks a a' s ∪ pairLinks a a' s' := by
  simp only [pairLinks, State.append, List.filter_append, List.map_append, List.toFinset_append]

/-- **The pair view entering a population**: the sampled lineages for a leaf, the pair views
leaving the children otherwise, settled. -/
theorem pairView_enteringState (σ : SpeciesTree X) (r : ℕ → ℝ) (η : Finset X → ℕ → ℝ × ℝ)
    {A : Finset X} (hA : A ∈ σ.clusters) (a a' : Fin k) :
    pairView a a' (enteringState σ r η A) = ((sampleView σ A).union
      ((childClusters σ.clusters A).toList.foldr
        (fun B o => (pairView a a' (leavingState σ r η B)).union o) PairView.empty)).settle := by
  -- the links
  have hlinks : pairLinks a a' (enteringState σ r η A) = (((if A.card = 1 then
      A.image fun x => ({x}, {x}) else ∅) ∪ (childClusters σ.clusters A).toList.foldr
        (fun B L => pairLinks a a' (leavingState σ r η B) ∪ L) ∅).filter
        fun ℓ => ℓ.1 ≠ univ ∧ ℓ.2 ≠ univ) := by
    rw [enteringState_eq_settle, pairLinks_settle, preEntering, pairLinks_append]
    congr 2
    · split_ifs with h
      · ext ℓ
        simp only [mem_pairLinks, List.mem_map, Finset.mem_toList, Finset.mem_image]
        constructor
        · rintro ⟨l, ⟨x, hx, rfl⟩, -, -, rfl⟩
          exact ⟨x, hx, by
            simp [Lineage.link, sample, TimedTree.leaf, GeneTree.leafSet, GeneTree.leaves]⟩
        · rintro ⟨x, hx, rfl⟩
          exact ⟨sample k x (speciesHeight σ A), ⟨x, hx, rfl⟩, by simp [sample],
            by simp [sample], by
              simp [Lineage.link, sample, TimedTree.leaf, GeneTree.leafSet, GeneTree.leaves]⟩
      · simp [pairLinks]
    · induction (childClusters σ.clusters A).toList with
      | nil => simp [pairLinks, State.empty]
      | cons B l ih => rw [List.map_cons, List.foldr_cons, List.foldr_cons, pairLinks_append, ih]
  have hfold : ∀ (l : List (Finset X)),
      l.foldr (fun B o => (pairView a a' (leavingState σ r η B)).union o) PairView.empty =
        (l.foldr (fun B o => (forestObs ((leavingState (k := k) σ r η B).forest a)).union o)
            ((∅, ∅), 0),
          l.foldr (fun B o => (forestObs ((leavingState (k := k) σ r η B).forest a')).union o)
            ((∅, ∅), 0),
          l.foldr (fun B L => pairLinks a a' (leavingState σ r η B) ∪ L) ∅) := by
    intro l
    induction l with
    | nil => rfl
    | cons B l ih => rw [List.foldr_cons, ih]; rfl
  rw [hfold]
  simp only [pairView, PairView.union, PairView.settle, sampleView]
  rw [forest_enteringState σ r η hA a, forest_enteringState σ r η hA a', forestObs_append,
    forestObs_append, hudson_forestObs_flatMap, hudson_forestObs_flatMap, hlinks]

/-! ### The species tree -/

section Tree

variable [Nonempty X] (σ : SpeciesTree X)

/-- The pair view of a good family is measurable along the leaving states. -/
theorem measurable_pairView_leaving (r : ℕ → ℝ) (a a' : Fin k) (A : Finset X) :
    Measurable fun η : Finset X → ℕ → ℝ × ℝ => pairView a a' (leavingState (k := k) σ r η A) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  exact (goodState_enteringState_leavingState σ r x _ rfl).2.measurable_pairView a a'

theorem measurable_pairView_entering (r : ℕ → ℝ) (a a' : Fin k) (A : Finset X) :
    Measurable fun η : Finset X → ℕ → ℝ × ℝ => pairView a a' (enteringState (k := k) σ r η A) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  exact (goodState_enteringState_leavingState σ r x _ rfl).1.measurable_pairView a a'

/-- **The law of the pair view entering a population** is that of the union of independent pair
views, one leaving each child. -/
theorem map_pairView_entering (r : ℕ → ℝ) (a a' : Fin k) {A : Finset X} (hA : A ∈ σ.clusters) :
    (hudsonLaw X).map (fun η => pairView a a' (enteringState (k := k) σ r η A)) =
      (foldLaw PairView.union PairView.empty ((childClusters σ.clusters A).toList.map
        fun B => (hudsonLaw X).map fun η => pairView a a' (leavingState (k := k) σ r η B))).map
        fun o => ((sampleView σ A).union o).settle := by
  set l := (childClusters σ.clusters A).toList
  have hcl : ∀ B ∈ l, B ∈ σ.clusters := fun B hB => (mem_childClusters.1 (Finset.mem_toList.1 hB)).1
  have hU : Measurable fun o : PairView X => ((sampleView σ A).union o).settle :=
    measurable_pairView_settle.comp (measurable_pairView_union.comp
      (measurable_const.prodMk measurable_id))
  let F : Finset X → (Finset X → ℕ → ℝ × ℝ) → PairView X := fun B η =>
    pairView a a' (leavingState (k := k) σ r η B)
  have hF : ∀ B ∈ l, Measurable (F B) := fun B _ => measurable_pairView_leaving σ r a a' B
  have e : (fun η => pairView a a' (enteringState (k := k) σ r η A)) =
      (fun o => ((sampleView σ A).union o).settle) ∘
        fun η => l.foldr (fun B o => (F B η).union o) PairView.empty := by
    funext η
    rw [Function.comp_apply, pairView_enteringState σ r η hA a a']
  rw [e, ← Measure.map_map hU (hudson_measurable_foldr measurable_pairView_union _ F l hF),
    hudsonLaw, pi_map_foldr (ν := fun _ : Finset X => popSourceLaw) σ measurable_pairView_union
      PairView.empty F l hcl (hudson_pairwise_children σ) hF fun B hB η η' h => by
        simp only [F]
        rw [(leavingState_congr σ r _ rfl (hcl B hB) h).2]]

/-- **The pair view leaving a population of finite length** is the pair view entering it
followed by `leaveKernel`. -/
theorem map_pairView_leaving {r : ℕ → ℝ} (hr : ∀ b, 0 ≤ r b) {a a' : Fin k} (haa' : a < a')
    {A : Finset X} (hA : A ∈ σ.clusters) (hAu : A ≠ univ) :
    (hudsonLaw X).map (fun η => pairView a a' (leavingState (k := k) σ r η A)) =
      ((hudsonLaw X).map fun η => pairView a a' (enteringState (k := k) σ r η A)).bind
        (leaveKernel (pairRate r a a') (speciesHeight σ A + σ.length A) (speciesHeight σ A)) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  set T := speciesHeight σ A + σ.length A
  have htop : populationTop σ A = (T : WithTop ℝ) := by rw [populationTop, ite_eq_right hAu]
  have e : (fun η => pairView a a' (leavingState (k := k) σ r η A)) =
      fun η => pairView a a' (outPop r T (enteringState (k := k) σ r η A, speciesHeight σ A)
        (η A)) := by
    funext η
    rw [leavingState_eq, htop]
  have hG : GoodState fun q : (ℕ → ℝ × ℝ) × (Finset X → ℕ → ℝ × ℝ) =>
      (enteringState (k := k) σ r q.2 A, speciesHeight σ A) :=
    ((goodState_enteringState_leavingState σ r x _ rfl).1.comp measurable_snd).withTime
      measurable_const
  have hm : Measurable fun q : (ℕ → ℝ × ℝ) × (Finset X → ℕ → ℝ × ℝ) =>
      pairView a a' (outPop r T (enteringState (k := k) σ r q.2 A, speciesHeight σ A) q.1) :=
    (hG.outPop x r T measurable_fst (measurable_const (a := (0 : ℝ)))).measurable_pairView a a'
  have hEm := measurable_pairView_entering σ r a a' A
  ext B hB
  have hk : Measurable fun o : PairView X =>
      leaveKernel (pairRate r a a') T (speciesHeight σ A) o B :=
    (Measure.measurable_coe hB).comp (measurable_leaveKernel _ _ _)
  rw [e, hudson_map_population_apply σ r A (speciesHeight σ A)
      (fun st ω => pairView a a' (outPop r T st ω)) hm hB,
    Measure.bind_apply hB (measurable_leaveKernel _ _ _).aemeasurable, lintegral_map hk hEm]
  refine lintegral_congr fun η => ?_
  have hv := (valid_covers (k := k) σ r η _ rfl hA).1.1
  have hset : (enteringState (k := k) σ r η A).Settled := by
    rw [enteringState_eq_settle]
    exact State.settled_settle _
  have hmo : Measurable fun ω => pairView a a'
      (outPop r T (enteringState (k := k) σ r η A, speciesHeight σ A) ω) :=
    ((GoodState.const (Ω := ℕ → ℝ × ℝ) _).outPop x r T measurable_id
      (measurable_const (a := (0 : ℝ)))).measurable_pairView a a'
  rw [← map_outPop_pairView hr haa' T hv hset, Measure.map_apply hmo hB]
  rfl

/-- **The eventual forests of the two sites in the root population** are the pair view entering it
followed by `evKernel`. -/
theorem map_rootPair {r : ℕ → ℝ} (hr : ∀ b, 0 ≤ r b) {a a' : Fin k} (haa' : a < a') :
    (hudsonLaw X).map (fun η => (rootObs σ r a η, rootObs σ r a' η)) =
      ((hudsonLaw X).map fun η => pairView a a' (enteringState (k := k) σ r η univ)).bind
        (evKernel (pairRate r a a') (populationTop σ univ) (speciesHeight σ univ)) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have hG : GoodState fun q : (ℕ → ℝ × ℝ) × (Finset X → ℕ → ℝ × ℝ) =>
      (enteringState (k := k) σ r q.2 univ, speciesHeight σ univ) :=
    ((goodState_enteringState_leavingState σ r x _ rfl).1.comp measurable_snd).withTime
      measurable_const
  have hm := hG.measurable_evPair r (populationTop σ univ) a a' measurable_fst
  have hEm := measurable_pairView_entering σ r a a' univ
  ext B hB
  have hk : Measurable fun o : PairView X =>
      evKernel (pairRate r a a') (populationTop σ univ) (speciesHeight σ univ) o B :=
    (Measure.measurable_coe hB).comp (measurable_evKernel _ _ _)
  rw [show (fun η => (rootObs σ r a η, rootObs σ r a' η)) = fun η =>
      evPair r (populationTop σ univ) a a' (enteringState (k := k) σ r η univ,
        speciesHeight σ univ) (η univ) from rfl,
    hudson_map_population_apply σ r univ (speciesHeight σ univ)
      (evPair r (populationTop σ univ) a a') hm hB,
    Measure.bind_apply hB (measurable_evKernel _ _ _).aemeasurable, lintegral_map hk hEm]
  refine lintegral_congr fun η => ?_
  have hv := (valid_covers (k := k) σ r η _ rfl σ.univ_mem).1.1
  have hset : (enteringState (k := k) σ r η univ).Settled := by
    rw [enteringState_eq_settle]
    exact State.settled_settle _
  have hme : Measurable (evPair r (populationTop σ univ) a a'
      (enteringState (k := k) σ r η univ, speciesHeight σ univ)) :=
    (GoodState.const (Ω := ℕ → ℝ × ℝ) _).measurable_evPair r _ a a' measurable_id
  rw [← map_evPair hr haa' _ hv hset, Measure.map_apply hme hB]
  rfl

/-- **Two genomes with the same rate between their pairs of sites**: the pair views leaving the
population of each cluster other than the root have the same law. -/
theorem map_pairView_leaving_eq {k₁ k₂ : ℕ} {r₁ r₂ : ℕ → ℝ} (hr₁ : ∀ b, 0 ≤ r₁ b)
    (hr₂ : ∀ b, 0 ≤ r₂ b) {a₁ a₁' : Fin k₁} {a₂ a₂' : Fin k₂} (h₁ : a₁ < a₁') (h₂ : a₂ < a₂')
    (hR : pairRate r₁ a₁ a₁' = pairRate r₂ a₂ a₂') :
    ∀ (n : ℕ) {A : Finset X}, A.card = n → A ∈ σ.clusters → A ≠ univ →
      (hudsonLaw X).map (fun η => pairView a₁ a₁' (leavingState (k := k₁) σ r₁ η A)) =
        (hudsonLaw X).map (fun η => pairView a₂ a₂' (leavingState (k := k₂) σ r₂ η A)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A hn hA hAu
  rw [map_pairView_leaving σ hr₁ h₁ hA hAu, map_pairView_leaving σ hr₂ h₂ hA hAu,
    map_pairView_entering σ r₁ a₁ a₁' hA, map_pairView_entering σ r₂ a₂ a₂' hA, hR]
  congr 3
  refine List.map_congr_left fun B hB => ?_
  have hBc := mem_childClusters.1 (Finset.mem_toList.1 hB)
  refine ih B.card (by rw [← hn]; exact Finset.card_lt_card hBc.2.1) rfl hBc.1 ?_
  rintro rfl
  exact absurd hBc.2.1 (not_ssubset_of_subset (subset_univ A))

/-- **Two genomes with the same rate between their pairs of sites**: the eventual forests of the
two sites in the root population have the same law. -/
theorem map_rootPair_eq {k₁ k₂ : ℕ} {r₁ r₂ : ℕ → ℝ} (hr₁ : ∀ b, 0 ≤ r₁ b)
    (hr₂ : ∀ b, 0 ≤ r₂ b) {a₁ a₁' : Fin k₁} {a₂ a₂' : Fin k₂} (h₁ : a₁ < a₁') (h₂ : a₂ < a₂')
    (hR : pairRate r₁ a₁ a₁' = pairRate r₂ a₂ a₂') :
    (hudsonLaw X).map (fun η => (rootObs σ r₁ a₁ η, rootObs σ r₁ a₁' η)) =
      (hudsonLaw X).map (fun η => (rootObs σ r₂ a₂ η, rootObs σ r₂ a₂' η)) := by
  rw [map_rootPair σ hr₁ h₁, map_rootPair σ hr₂ h₂, map_pairView_entering σ r₁ a₁ a₁' σ.univ_mem,
    map_pairView_entering σ r₂ a₂ a₂' σ.univ_mem, hR]
  congr 3
  refine List.map_congr_left fun B hB => ?_
  have hBc := mem_childClusters.1 (Finset.mem_toList.1 hB)
  refine map_pairView_leaving_eq σ hr₁ hr₂ h₁ h₂ hR _ rfl hBc.1 ?_
  rintro rfl
  exact absurd hBc.2.1 (lt_irrefl _)

/-- The clusters and heights of the genealogies of two sites, from their eventual forests in the
root population. -/
theorem map_profile_pair {r : ℕ → ℝ} (hr : ∀ b, 0 ≤ r b) (a a' : Fin k) :
    (hudsonLaw X).map (fun η => ((genealogy σ r η a).profile, (genealogy σ r η a').profile)) =
      ((hudsonLaw X).map fun η => (rootObs σ r a η, rootObs σ r a' η)).map
        (Prod.map profileOfObs profileOfObs) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have hG : GoodState fun η : Finset X → ℕ → ℝ × ℝ =>
      (enteringState (k := k) σ r η univ, speciesHeight σ univ) :=
    (goodState_enteringState_leavingState σ r x _ rfl).1.withTime measurable_const
  have hm : ∀ j : Fin k, Measurable (rootObs σ r j) := fun j =>
    hG.measurable_evObs r _ j (measurable_pi_apply univ)
  rw [Measure.map_map (measurable_profileOfObs.prodMap measurable_profileOfObs)
    ((hm a).prodMk (hm a'))]
  refine Measure.map_congr ?_
  filter_upwards [ae_card_rootObs σ hr a, ae_card_rootObs σ hr a'] with η h1 h2
  simp only [Function.comp_apply, Prod.map, (profile_genealogy_of_card σ r a η h1).2,
    (profile_genealogy_of_card σ r a' η h2).2]

end Tree

/-- The law of the clusters and heights of the genealogies of the two sites of a genome of two
sites with recombination rate `R` between them. -/
def pairLaw (σ : SpeciesTree X) (R : ℝ) :
    Measure (((Finset X × Finset (Finset X)) × (Finset X → ℝ)) ×
      ((Finset X × Finset (Finset X)) × (Finset X → ℝ))) :=
  (hudsonLaw X).map fun η => ((genealogy σ (fun _ => R) η (0 : Fin 2)).profile,
    (genealogy σ (fun _ => R) η (1 : Fin 2)).profile)

/-- **The genealogies of two sites**: under the multispecies coalescent with recombination on the
species tree `σ`, with recombination rates `r b ≥ 0`, the clusters and heights of the genealogies
of two sites `i < i'` have the law `pairLaw σ R`, with `R = ∑_{i ≤ b < i'} r b` the total rate
between them. -/
theorem hudson_pair_marginal (σ : SpeciesTree X) {k : ℕ} {r : ℕ → ℝ} (hr : ∀ b, 0 ≤ r b)
    {i i' : Fin k} (hii' : i < i') :
    (hudsonLaw X).map (fun η => ((genealogy σ r η i).profile, (genealogy σ r η i').profile)) =
      pairLaw σ (∑ b ∈ Finset.Ico (i : ℕ) i', r b) := by
  obtain ⟨x, -⟩ := σ.nonempty_of_mem univ σ.univ_mem
  have : Nonempty X := ⟨x⟩
  have hR0 : 0 ≤ ∑ b ∈ Finset.Ico (i : ℕ) i', r b := Finset.sum_nonneg fun b _ => hr b
  rw [pairLaw, map_profile_pair σ hr i i', map_profile_pair σ (fun _ => hR0) 0 1,
    map_rootPair_eq σ hr (fun _ => hR0) hii' (by decide) (pairRate_two _).symm]

end Caster.Hudson
