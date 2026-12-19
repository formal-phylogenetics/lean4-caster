module

public import Caster.Hudson.AtomFKChain
public import Caster.Hudson.PairUnit.Premise

/-!
# The quartet in the species tree

For a quartet `e 0, …, e 3` of species whose induced rooted quartet tree has the shape of the
`PairTree` `T` with the cherry `e 0, e 1` (`QuartetFit`), the clusters of the species tree hold
of the quartet (`quartetIn`) nothing, one species, the cherry, the species below the second node
(`secondSet`) or all four (`quartetIn_allowed`). The clusters holding the species of a node of the
quartet and not those of the next form a path of populations above the node (`qpath`), whose
lowest cluster is the node (`qnode`).

The configuration of the atoms entering a population is that leaving a child holding all its atoms
but those alone in their child (`cfg_entering_eq_leave`), the configuration with every atom alone
when each child holds at most one atom (`cfg_entering_eq_init`), and the least of the labels
leaving two children holding all its atoms (`cfg_entering_eq_min`).
-/

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

open Finset MeasureTheory ProbabilityTheory Phylogenetics Wastral
open Caster.Hudson.PairUnit

namespace Caster.Hudson

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### The quartet -/

/-- The height of the node of the cherry `e 0, e 1`. -/
def cherryHeight (σ : SpeciesTree X) (e : Fin 4 ↪ X) : ℝ := speciesHeight σ {e 0, e 1}

/-- The height of the second node of the quartet: `e 2, e 3` in the balanced tree, `e 0, e 1, e 2`
in the caterpillar. -/
def secondHeight (σ : SpeciesTree X) (e : Fin 4 ↪ X) (T : PairTree) : ℝ :=
  if T.balanced then speciesHeight σ {e 2, e 3} else speciesHeight σ {e 0, e 1, e 2}

/-- The height of the root of the quartet. -/
def quartetRootHeight (σ : SpeciesTree X) (e : Fin 4 ↪ X) : ℝ :=
  speciesHeight σ {e 0, e 1, e 2, e 3}

/-- The top of the population above the cherry: the root of the quartet in the balanced tree, the
second node in the caterpillar. -/
def cherryTop (σ : SpeciesTree X) (e : Fin 4 ↪ X) (T : PairTree) : ℝ :=
  if T.balanced then quartetRootHeight σ e else secondHeight σ e T

/-- The first node of the quartet above the leaf `e s`. -/
def pendantTop (σ : SpeciesTree X) (e : Fin 4 ↪ X) (T : PairTree) (s : Fin 4) : ℝ :=
  if (s : ℕ) < 2 then cherryHeight σ e
  else if s = 2 ∨ T.balanced then secondHeight σ e T else quartetRootHeight σ e

/-- **The quartet `e` of `σ` fits the `PairTree` `T` under the rate field `ρ`**: the induced rooted
quartet tree has the shape of `T`, with the cherry `e 0, e 1`, and the rates along the lineages
of the quartet are those of the segments of `T`. -/
structure QuartetFit (σ : SpeciesTree X) (ρ : MSCRateField X) (e : Fin 4 ↪ X) (T : PairTree) :
    Prop where
  valid : T.Valid
  cherry : ∃ C ∈ σ.clusters, e 0 ∈ C ∧ e 1 ∈ C ∧ e 2 ∉ C ∧ e 3 ∉ C
  second : if T.balanced then ∃ C ∈ σ.clusters, e 2 ∈ C ∧ e 3 ∈ C ∧ e 0 ∉ C ∧ e 1 ∉ C
    else ∃ C ∈ σ.clusters, e 0 ∈ C ∧ e 1 ∈ C ∧ e 2 ∈ C ∧ e 3 ∉ C
  length1 : segLength T.pop1 = cherryTop σ e T - cherryHeight σ e
  rate1 : ∀ h, cherryHeight σ e ≤ h → h < cherryTop σ e T →
    ρ (mscBranchAt σ {e 0} h) h = segRateD 0 T.pop1 (h - cherryHeight σ e)
  length2 : segLength T.pop2 = quartetRootHeight σ e - secondHeight σ e T
  rate2 : ∀ h, secondHeight σ e T ≤ h → h < quartetRootHeight σ e →
    ρ (mscBranchAt σ {e 2} h) h = segRateD 0 T.pop2 (h - secondHeight σ e T)
  rateRoot : ∀ h, quartetRootHeight σ e ≤ h →
    ρ (mscBranchAt σ {e 0} h) h = segRateD T.rootRate T.rootSegs (h - quartetRootHeight σ e)
  pend : ∀ s, T.pend s =
    ∫ h in speciesHeight σ {e s}..pendantTop σ e T s, ρ (mscBranchAt σ {e s} h) h

/-! ### The species of the quartet in a cluster -/

/-- The species of the quartet in `C` (`Wastral.quartetTrace`). -/
abbrev quartetIn (e : Fin 4 ↪ X) (C : Finset X) : Finset (Fin 4) := Wastral.quartetTrace e C

/-- The species below the second node: `2, 3` in the balanced tree, `0, 1, 2` in the
caterpillar. -/
def secondSet (bal : Bool) : Finset (Fin 4) := if bal then {2, 3} else {0, 1, 2}

/-- The sets of species of the quartet that a cluster of a species tree of the shape `bal` can
hold. -/
def AllowedQ (bal : Bool) (S : Finset (Fin 4)) : Prop :=
  S = ∅ ∨ S.card = 1 ∨ S = {0, 1} ∨ S = secondSet bal ∨ S = univ

instance (bal : Bool) (S : Finset (Fin 4)) : Decidable (AllowedQ bal S) := by
  unfold AllowedQ
  infer_instance

theorem mem_quartetIn {e : Fin 4 ↪ X} {C : Finset X} {s : Fin 4} :
    s ∈ quartetIn e C ↔ e s ∈ C := by
  simp [Wastral.quartetTrace]

theorem quartetIn_mono {e : Fin 4 ↪ X} {C C' : Finset X} (h : C ⊆ C') :
    quartetIn e C ⊆ quartetIn e C' := Wastral.quartetTrace_mono e h

private theorem quartetIn_compat {σ : SpeciesTree X} (e : Fin 4 ↪ X) {C C' : Finset X}
    (hC : C ∈ σ.clusters) (hC' : C' ∈ σ.clusters) :
    quartetIn e C ⊆ quartetIn e C' ∨ quartetIn e C' ⊆ quartetIn e C ∨
      Disjoint (quartetIn e C) (quartetIn e C') := by
  rcases σ.laminar C hC C' hC' with h | h | h
  · exact Or.inl (quartetIn_mono h)
  · exact Or.inr (Or.inl (quartetIn_mono h))
  · refine Or.inr (Or.inr (disjoint_left.2 fun _ hs hs' => ?_))
    exact disjoint_left.1 h (mem_quartetIn.1 hs) (mem_quartetIn.1 hs')

private theorem allowedQ_of_compat :
    ∀ (bal : Bool) (S : Finset (Fin 4)),
      (S ⊆ {0, 1} ∨ {0, 1} ⊆ S ∨ Disjoint S {0, 1}) →
      (S ⊆ secondSet bal ∨ secondSet bal ⊆ S ∨ Disjoint S (secondSet bal)) → AllowedQ bal S := by
  decide

variable {σ : SpeciesTree X} {ρ : MSCRateField X} {e : Fin 4 ↪ X} {T : PairTree}

theorem QuartetFit.quartetIn_cherry (hfit : QuartetFit σ ρ e T) :
    ∃ K ∈ σ.clusters, quartetIn e K = {0, 1} := by
  obtain ⟨K, hK, h0, h1, h2, h3⟩ := hfit.cherry
  refine ⟨K, hK, ?_⟩
  ext s
  fin_cases s <;> simp [mem_quartetIn, h0, h1, h2, h3]

theorem QuartetFit.quartetIn_second (hfit : QuartetFit σ ρ e T) :
    ∃ K ∈ σ.clusters, quartetIn e K = secondSet T.balanced := by
  have h := hfit.second
  cases hb : T.balanced
  · rw [hb] at h
    obtain ⟨K, hK, h0, h1, h2, h3⟩ := h
    refine ⟨K, hK, ?_⟩
    ext s
    fin_cases s <;> simp [mem_quartetIn, secondSet, h0, h1, h2, h3]
  · rw [hb] at h
    obtain ⟨K, hK, h2, h3, h0, h1⟩ := h
    refine ⟨K, hK, ?_⟩
    ext s
    fin_cases s <;> simp [mem_quartetIn, secondSet, h0, h1, h2, h3]

/-- **The species of the quartet in a cluster**: none, one, the cherry, the species below the
second node, or all four. -/
theorem QuartetFit.allowed (hfit : QuartetFit σ ρ e T) {C : Finset X} (hC : C ∈ σ.clusters) :
    AllowedQ T.balanced (quartetIn e C) := by
  obtain ⟨K1, hK1, h1⟩ := hfit.quartetIn_cherry
  obtain ⟨K2, hK2, h2⟩ := hfit.quartetIn_second
  have c1 := quartetIn_compat e hC hK1
  have c2 := quartetIn_compat e hC hK2
  rw [h1] at c1
  rw [h2] at c2
  exact allowedQ_of_compat _ _ (by rcases c1 with h | h | h <;> simp [h])
    (by rcases c2 with h | h | h <;> simp [h])

/-! ### The nodes and the paths of the quartet -/

/-- The node of the species `Q` of the quartet: the smallest cluster holding them. -/
def qnode (σ : SpeciesTree X) (e : Fin 4 ↪ X) (Q : Finset (Fin 4)) : Finset X :=
  lca σ.clusters (Q.map e)

/-- The path of populations above the node of `Q`: the clusters other than the root holding
exactly the species `Q` of the quartet. -/
def qpath (σ : SpeciesTree X) (e : Fin 4 ↪ X) (Q : Finset (Fin 4)) : Finset (Finset X) :=
  σ.clusters.filter fun D => quartetIn e D = Q ∧ D ≠ univ

theorem map_subset_iff {Q : Finset (Fin 4)} {C : Finset X} : Q.map e ⊆ C ↔ Q ⊆ quartetIn e C := by
  constructor
  · intro h s hs
    exact mem_quartetIn.2 (h (mem_map_of_mem e hs))
  · intro h x hx
    obtain ⟨s, hs, rfl⟩ := mem_map.1 hx
    exact mem_quartetIn.1 (h hs)

theorem qnode_mem {Q : Finset (Fin 4)} (hQ : Q.Nonempty) : qnode σ e Q ∈ σ.clusters :=
  σ.isHierarchy.lca_mem (hQ.map)

theorem qnode_subset {Q : Finset (Fin 4)} {C : Finset X} (hC : C ∈ σ.clusters)
    (h : Q ⊆ quartetIn e C) : qnode σ e Q ⊆ C :=
  (lca_subset_iff hC).2 (map_subset_iff.2 h)

theorem subset_quartetIn_qnode (Q : Finset (Fin 4)) : Q ⊆ quartetIn e (qnode σ e Q) :=
  map_subset_iff.1 (subset_lca _ _)

theorem speciesHeight_qnode (Q : Finset (Fin 4)) :
    speciesHeight σ (qnode σ e Q) = speciesHeight σ (Q.map e) :=
  speciesHeight_lca σ _

/-- A node of the quartet holds exactly its species when a cluster does. -/
theorem quartetIn_qnode {Q : Finset (Fin 4)} {K : Finset X} (hK : K ∈ σ.clusters)
    (hKQ : quartetIn e K = Q) : quartetIn e (qnode σ e Q) = Q :=
  Subset.antisymm (by
      have := quartetIn_mono (e := e) (qnode_subset (σ := σ) hK hKQ.symm.subset)
      rwa [hKQ] at this) (subset_quartetIn_qnode Q)

theorem quartetIn_univ : quartetIn e (univ : Finset X) = univ := Wastral.quartetTrace_univ e

/-- A cluster holding the species of `Q` but not those of `Q'` lies between the node of `Q` and
that of `Q'`. -/
theorem heights_between {Q Q' : Finset (Fin 4)} (hQ : Q.Nonempty) (hQQ' : Q ⊆ Q') {D : Finset X}
    (hD : D ∈ σ.clusters) (h1 : Q ⊆ quartetIn e D) (h2 : ¬ Q' ⊆ quartetIn e D) :
    D ≠ univ ∧ speciesHeight σ (Q.map e) ≤ speciesHeight σ D ∧
      speciesHeight σ D + σ.length D ≤ speciesHeight σ (Q'.map e) := by
  have hDu : D ≠ univ := by
    rintro rfl
    exact h2 (quartetIn_univ (e := e) ▸ subset_univ _)
  refine ⟨hDu, speciesHeight_mono σ (map_subset_iff.2 h1), ?_⟩
  have hL := qnode_mem (σ := σ) (e := e) (hQ.mono hQQ')
  obtain ⟨s, hs⟩ := hQ
  have hsD : e s ∈ D := mem_quartetIn.1 (h1 hs)
  have hsL : e s ∈ qnode σ e Q' := mem_quartetIn.1 (subset_quartetIn_qnode Q' (hQQ' hs))
  have hDL : D ⊂ qnode σ e Q' := by
    rcases σ.laminar D hD _ hL with h | h | h
    · refine ssubset_of_subset_of_ne h fun e' => h2 ?_
      rw [e']
      exact subset_quartetIn_qnode Q'
    · exact absurd ((subset_quartetIn_qnode Q').trans (quartetIn_mono h)) h2
    · exact absurd hsL (disjoint_left.1 h hsD)
  have hP := σ.isHierarchy.parentCluster_mem hD hDu
  have := speciesHeight_add_length σ hP (σ.isHierarchy.mem_childClusters_parentCluster hD hDu)
  rw [this, ← speciesHeight_qnode]
  exact speciesHeight_mono σ (parentCluster_subset hL hDL)

/-- **The step of a path**: a cluster of the path of `Q` above its node has a child on the path,
holding the node. -/
theorem qpath_step {Q : Finset (Fin 4)} (hQ : Q.Nonempty) {D : Finset X} (hD : D ∈ qpath σ e Q)
    (hDN : D ≠ qnode σ e Q) :
    ∃ B ∈ qpath σ e Q, B ∈ childClusters σ.clusters D ∧ qnode σ e Q ⊆ B := by
  rw [qpath, mem_filter] at hD
  obtain ⟨hDc, hDQ, hDu⟩ := hD
  have hN := qnode_mem (σ := σ) (e := e) hQ
  have hND : qnode σ e Q ⊂ D :=
    ssubset_of_subset_of_ne (qnode_subset hDc hDQ.symm.subset) (Ne.symm hDN)
  obtain ⟨y, hy⟩ := σ.nonempty_of_mem _ hN
  have h2 : 2 ≤ D.card := by
    have := card_lt_card hND
    have := card_pos.2 ⟨y, hy⟩
    omega
  obtain ⟨B, hB, hyB⟩ := σ.isHierarchy.exists_mem_childClusters h2 (hND.subset hy)
  have hBc := mem_childClusters.1 hB
  have hNB : qnode σ e Q ⊆ B := by
    rcases σ.laminar _ hN B hBc.1 with h | h | h
    · exact h
    · by_cases eB : B = qnode σ e Q
      · exact eB ▸ subset_rfl
      · exact absurd hND (hBc.2.2 _ hN (ssubset_of_subset_of_ne h eB))
    · exact absurd hyB (disjoint_left.1 h hy)
  refine ⟨B, ?_, hB, hNB⟩
  rw [qpath, mem_filter]
  refine ⟨hBc.1, Subset.antisymm (hDQ ▸ quartetIn_mono hBc.2.1.subset)
    ((subset_quartetIn_qnode Q).trans (quartetIn_mono hNB)), fun e' => ?_⟩
  exact not_subset_of_ssubset hBc.2.1 (e' ▸ subset_univ D)

theorem qnode_subset_of_mem_qpath {Q : Finset (Fin 4)} {D : Finset X} (hD : D ∈ qpath σ e Q) :
    qnode σ e Q ⊆ D := by
  rw [qpath, mem_filter] at hD
  exact qnode_subset hD.1 hD.2.1.symm.subset

/-! ### Atoms and configurations -/

variable (sp : Fin 4 → X)

/-- In a valid state covering `C`, the atoms together with an atom are in `C`. -/
private theorem State.together_mem {s : State X 2} {C : Finset X} (hcov : s.Covers C)
    {a a' : Fin 4} (h : s.Together sp a a') : sp a' ∈ C := by
  rcases h with ⟨l, hl, -, h2⟩ | ⟨-, -, T', hT', hx⟩
  · exact hcov.leafSet_subset (State.tree_mem_forest hl h2.1) h2.2
  · have hmem : T' ∈ s.forest (atomSite a') := by
      rw [State.forest_eq, hT']
      simp
    exact hcov.leafSet_subset hmem hx

/-- An atom together with no other atom is labelled by itself. -/
private theorem State.cfg_eq_self_of_alone {s : State X 2} {a : Fin 4}
    (h : ∀ a', s.Together sp a a' → a' = a) : s.cfg sp a = a := by
  unfold State.cfg
  have hb : s.block sp a = {a} := by
    ext a'
    simp only [State.block, mem_insert, mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun h' => h'.elim id (h a'), fun h' => Or.inl h'⟩
  simp only [hb, min'_singleton]

private theorem State.cfg_eq_self_of_not_mem {s : State X 2} {C : Finset X} (hcov : s.Covers C)
    {a : Fin 4} (ha : sp a ∉ C) : s.cfg sp a = a :=
  State.cfg_eq_self_of_alone sp fun _ h => absurd (State.together_mem sp hcov h.symm) ha

private theorem State.cfg_eq_self_of_only {s : State X 2} {C : Finset X} (hcov : s.Covers C)
    {a : Fin 4} (ha : ∀ a', sp a' ∈ C → a' = a) : s.cfg sp a = a :=
  State.cfg_eq_self_of_alone sp fun a' h => ha a' (State.together_mem sp hcov h)

variable [Nonempty X]

/-- **The configuration entering a population, from one child**: the configuration leaving a
child `K`, when the other atoms of the population are each alone in their child. -/
theorem cfg_entering_eq_leave (σ : SpeciesTree X) (R : ℝ) {D K : Finset X}
    (hD : D ∈ σ.clusters) (hK : K ∈ childClusters σ.clusters D)
    (halone : ∀ a, sp a ∈ D → sp a ∉ K → ∃ B ∈ childClusters σ.clusters D, sp a ∈ B ∧
      ∀ a', sp a' ∈ B → a' = a) (η : Finset X → ℕ → ℝ × ℝ) :
    (enteringState (k := 2) σ (fun _ => R) η D).cfg sp =
      (leavingState (k := 2) σ (fun _ => R) η K).cfg sp := by
  have hKc := (mem_childClusters.1 hK).1
  have hE := (valid_covers (k := 2) σ (fun _ => R) η _ rfl hD).1
  have hL := (valid_covers (k := 2) σ (fun _ => R) η _ rfl hKc).2
  funext a
  by_cases haK : sp a ∈ K
  · exact cfg_entering_child σ sp R hD hK η haK
  · rw [State.cfg_eq_self_of_not_mem sp hL.2 haK]
    by_cases haD : sp a ∈ D
    · obtain ⟨B, hB, haB, honly⟩ := halone a haD haK
      have hBL := (valid_covers (k := 2) σ (fun _ => R) η _ rfl (mem_childClusters.1 hB).1).2
      rw [cfg_entering_child σ sp R hD hB η haB, State.cfg_eq_self_of_only sp hBL.2 honly]
    · exact State.cfg_eq_self_of_not_mem sp hE.2 haD

/-- **The configuration entering a population with its atoms alone in their children**: every atom
on its own lineage. -/
theorem cfg_entering_eq_init (σ : SpeciesTree X) (R : ℝ) {D : Finset X} (hD : D ∈ σ.clusters)
    (halone : ∀ a, sp a ∈ D → ∃ B ∈ childClusters σ.clusters D, sp a ∈ B ∧
      ∀ a', sp a' ∈ B → a' = a) (η : Finset X → ℕ → ℝ × ℝ) :
    (enteringState (k := 2) σ (fun _ => R) η D).cfg sp = Cfg.init := by
  have hE := (valid_covers (k := 2) σ (fun _ => R) η _ rfl hD).1
  funext a
  by_cases haD : sp a ∈ D
  · obtain ⟨B, hB, haB, honly⟩ := halone a haD
    have hBL := (valid_covers (k := 2) σ (fun _ => R) η _ rfl (mem_childClusters.1 hB).1).2
    rw [cfg_entering_child σ sp R hD hB η haB, State.cfg_eq_self_of_only sp hBL.2 honly]
    rfl
  · exact State.cfg_eq_self_of_not_mem sp hE.2 haD

/-- The least of the labels of two configurations. -/
def cfgMin (b b' : Cfg) : Cfg := fun i => min (b i) (b' i)

/-- **The configuration entering a population from two children** holding all its atoms: the
least of the labels leaving them. -/
theorem cfg_entering_eq_min (σ : SpeciesTree X) (R : ℝ) {D K1 K2 : Finset X}
    (hD : D ∈ σ.clusters) (hK1 : K1 ∈ childClusters σ.clusters D)
    (hK2 : K2 ∈ childClusters σ.clusters D) (h12 : K1 ≠ K2)
    (hcov : ∀ a, sp a ∈ D → sp a ∈ K1 ∨ sp a ∈ K2) (η : Finset X → ℕ → ℝ × ℝ) :
    (enteringState (k := 2) σ (fun _ => R) η D).cfg sp =
      cfgMin ((leavingState (k := 2) σ (fun _ => R) η K1).cfg sp)
        ((leavingState (k := 2) σ (fun _ => R) η K2).cfg sp) := by
  have hE := (valid_covers (k := 2) σ (fun _ => R) η _ rfl hD).1
  have hL1 := (valid_covers (k := 2) σ (fun _ => R) η _ rfl (mem_childClusters.1 hK1).1).2
  have hL2 := (valid_covers (k := 2) σ (fun _ => R) η _ rfl (mem_childClusters.1 hK2).1).2
  have hdisj := σ.isHierarchy.disjoint_of_mem_childClusters hK1 hK2 h12
  have hle1 := fun i => ((State.cfg_canonical (sp := sp) hL1.1) i).1
  have hle2 := fun i => ((State.cfg_canonical (sp := sp) hL2.1) i).1
  funext a
  unfold cfgMin
  by_cases haD : sp a ∈ D
  · rcases hcov a haD with h | h
    · rw [cfg_entering_child σ sp R hD hK1 η h,
        State.cfg_eq_self_of_not_mem sp hL2.2 (disjoint_left.1 hdisj h)]
      exact (min_eq_left (hle1 a)).symm
    · rw [cfg_entering_child σ sp R hD hK2 η h,
        State.cfg_eq_self_of_not_mem sp hL1.2 (disjoint_right.1 hdisj h)]
      exact (min_eq_right (hle2 a)).symm
  · have hK1D := (mem_childClusters.1 hK1).2.1.subset
    have hK2D := (mem_childClusters.1 hK2).2.1.subset
    rw [State.cfg_eq_self_of_not_mem sp hE.2 haD,
      State.cfg_eq_self_of_not_mem sp hL1.2 (fun h => haD (hK1D h)),
      State.cfg_eq_self_of_not_mem sp hL2.2 (fun h => haD (hK2D h)), min_self]

end Caster.Hudson
