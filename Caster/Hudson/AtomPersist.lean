module

public import Caster.Hudson.AtomRoot
public import Caster.Hudson.AtomTree
public import Caster.Hudson.Marginal

/-!
# Merge heights through the species tree

With sources whose waiting times are nonnegative in every population (`AllGood`, almost surely),
the merge height of two species in the forests of a site (`mergeHt`) is settled once they are
together:

* `mergesLe_tree`: the merge heights of the state entering a population are at most its bottom,
  those of the state leaving it at most its top;
* `persist_entering`, `persist_leaving`: two species together in the state entering or leaving a
  population have that merge height in the eventual forest of the root population (`rootObs`); two
  species apart there, one of them in the cluster, merge in the root forest no lower than the
  bottom, or the top, of the population.

So the killed SU lengths of a population (`killSum`, `rootKill`) are the integrals of the rate
from its bottom to the merge heights in the root forest, clamped to the population
(`killSum_eq_clamp`, `rootKill_eq_clamp`).
-/

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

open Finset MeasureTheory Phylogenetics Wastral
open Caster.Hudson.PairUnit

namespace Caster.Hudson

variable {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}

/-! ### Forests of a union -/

private theorem togetherF_union_iff (F F' : ForestObs X) (x y : X) :
    TogetherF (F.union F') x y ↔ TogetherF F x y ∨ TogetherF F' x y := by
  unfold TogetherF ForestObs.union
  simp only [mem_union]
  constructor
  · rintro ⟨c, hc | hc, hx, hy⟩
    · exact Or.inl ⟨c, hc, hx, hy⟩
    · exact Or.inr ⟨c, hc, hx, hy⟩
  · rintro (⟨c, hc, hx, hy⟩ | ⟨c, hc, hx, hy⟩)
    · exact ⟨c, Or.inl hc, hx, hy⟩
    · exact ⟨c, Or.inr hc, hx, hy⟩

private theorem mem_lineageTaxa_of_togetherF {L : List (TimedTree X)} {x y : X}
    (h : TogetherF (forestObs L) x y) : x ∈ lineageTaxa L := by
  obtain ⟨c, hc, hx, -⟩ := h
  simp only [forestObs, List.mem_toFinset, List.mem_map] at hc
  obtain ⟨T, hT, rfl⟩ := hc
  exact List.mem_flatMap.2 ⟨T, hT, GeneTree.mem_leafSet.1 hx⟩

/-- A set holding a species that is not in a forest is not a cluster of it. -/
private theorem forestObs_clusters_of_notMem {L : List (TimedTree X)} {x : X}
    (hx : x ∉ lineageTaxa L) {C : Finset X} (hxC : x ∈ C) :
    C ∉ (forestObs L).1.2 ∧ (forestObs L).2 C = 0 := by
  have hT : ∀ T ∈ L, C ∉ T.tree.clusters := fun T hT hC =>
    hx (List.mem_flatMap.2 ⟨T, hT, GeneTree.mem_leafSet.1
      (GeneTree.subset_leafSet_of_mem_clusters hC hxC)⟩)
  refine ⟨fun hC => ?_, ?_⟩
  · simp only [forestObs, Finset.mem_sup, List.mem_toFinset, List.mem_map, id] at hC
    obtain ⟨_, ⟨T, hT', rfl⟩, hC⟩ := hC
    exact hT T hT' hC
  · simp only [forestObs]
    refine List.sum_eq_zero fun a ha => ?_
    obtain ⟨T, hT', rfl⟩ := List.mem_map.1 ha
    exact ite_eq_right (hT T hT')

private theorem not_mem_lineageTaxa_right {L L' : List (TimedTree X)} (hv : ValidForest (L ++ L'))
    {x : X} (hx : x ∈ lineageTaxa L) : x ∉ lineageTaxa L' := by
  unfold ValidForest lineageTaxa at hv
  rw [List.flatMap_append, List.nodup_append] at hv
  exact fun h => hv.2.2 x hx x h rfl

private theorem togetherF_append_left_iff {L L' : List (TimedTree X)} (hv : ValidForest (L ++ L'))
    {x y : X} (hx : x ∈ lineageTaxa L) :
    TogetherF (forestObs (L ++ L')) x y ↔ TogetherF (forestObs L) x y := by
  rw [forestObs_append, togetherF_union_iff]
  refine ⟨fun h => h.resolve_right fun h' => ?_, Or.inl⟩
  exact not_mem_lineageTaxa_right hv hx (mem_lineageTaxa_of_togetherF h')

private theorem mergeHt_append_left {L L' : List (TimedTree X)} (hv : ValidForest (L ++ L'))
    {x y : X} (h : TogetherF (forestObs L) x y) :
    mergeHt (forestObs (L ++ L')) x y = mergeHt (forestObs L) x y := by
  have hx := mem_lineageTaxa_of_togetherF h
  have hx' := not_mem_lineageTaxa_right hv hx
  have hT : TogetherF (forestObs (L ++ L')) x y := (togetherF_append_left_iff hv hx).2 h
  have hm : mrcaClus (forestObs (L ++ L')) {x, y} = mrcaClus (forestObs L) {x, y} := by
    unfold mrcaClus
    rw [forestObs_append]
    simp only [ForestObs.union]
    rw [filter_union, filter_eq_empty_iff.2 fun C hC hsub =>
      (forestObs_clusters_of_notMem hx' (hsub (mem_insert_self x {y}))).1 hC, union_empty]
  have hxm : x ∈ mrcaClus (forestObs L) {x, y} := by
    unfold mrcaClus
    rw [Finset.mem_inf]
    intro C hC
    exact (mem_filter.1 hC).2 (mem_insert_self x {y})
  unfold mergeHt
  rw [ite_eq_left hT, ite_eq_left h, hm, forestObs_append]
  simp only [ForestObs.union, Pi.add_apply]
  rw [(forestObs_clusters_of_notMem hx' hxm).2, add_zero]

/-! ### The forest entering a population -/

private theorem exists_perm_enteringState (σ : SpeciesTree X) (r : ℕ → ℝ) (η : Finset X → ℕ → ℝ × ℝ)
    {C B : Finset X} (hC : C ∈ σ.clusters) (hB : B ∈ childClusters σ.clusters C) (j : Fin k) :
    ∃ rest, ((enteringState (k := k) σ r η C).forest j).Perm
      ((leavingState (k := k) σ r η B).forest j ++ rest) := by
  rw [forest_enteringState σ r η hC j]
  have hp := (List.perm_cons_erase (mem_toList.2 hB)).flatMap_right
    (fun B => (leavingState (k := k) σ r η B).forest j)
  refine ⟨(if C.card = 1 then C.toList.map fun x => TimedTree.leaf x (speciesHeight σ C)
      else []) ++ ((childClusters σ.clusters C).toList.erase B).flatMap
        (fun B => (leavingState (k := k) σ r η B).forest j), ?_⟩
  refine (hp.append_left _).trans ?_
  rw [List.flatMap_cons]
  exact List.perm_append_comm_assoc _ _ _

/-- **The forest entering a population, on the species of a child**: two species, the first in the
child `B`, are together entering the population exactly when they are together leaving `B`, with
the same merge height. -/
private theorem togetherF_enteringState_child (σ : SpeciesTree X) (r : ℕ → ℝ)
    (η : Finset X → ℕ → ℝ × ℝ) {C B : Finset X} (hC : C ∈ σ.clusters)
    (hB : B ∈ childClusters σ.clusters C) (j : Fin k) {x : X} (hx : x ∈ B) (y : X) :
    (TogetherF (forestObs ((enteringState (k := k) σ r η C).forest j)) x y ↔
      TogetherF (forestObs ((leavingState (k := k) σ r η B).forest j)) x y) ∧
    (TogetherF (forestObs ((leavingState (k := k) σ r η B).forest j)) x y →
      mergeHt (forestObs ((enteringState (k := k) σ r η C).forest j)) x y =
        mergeHt (forestObs ((leavingState (k := k) σ r η B).forest j)) x y) := by
  obtain ⟨rest, hp⟩ := exists_perm_enteringState σ r η hC hB j
  have hv : ValidForest ((leavingState (k := k) σ r η B).forest j ++ rest) :=
    ((valid_covers (k := k) σ r η _ rfl hC).1.1.forest j).perm hp
  have hxB : x ∈ lineageTaxa ((leavingState (k := k) σ r η B).forest j) :=
    ((valid_covers (k := k) σ r η _ rfl (mem_childClusters.1 hB).1).2.2 j).mem_iff.2
      (mem_toList.2 hx)
  rw [forestObs_perm hp]
  exact ⟨togetherF_append_left_iff hv hxB, mergeHt_append_left hv⟩

/-- The forest entering the population of a leaf of the species tree. -/
theorem forest_enteringState_singleton (σ : SpeciesTree X) (r : ℕ → ℝ)
    (η : Finset X → ℕ → ℝ × ℝ) (z : X) (j : Fin k) :
    (enteringState (k := k) σ r η {z}).forest j = [TimedTree.leaf z (speciesHeight σ {z})] := by
  rw [forest_enteringState σ r η (σ.singleton_mem z) j, σ.isHierarchy.childClusters_singleton z]
  simp

theorem togetherF_leaf {z x y : X} {h : ℝ}
    (hT : TogetherF (forestObs [TimedTree.leaf z h]) x y) :
    x = z ∧ y = z ∧ mergeHt (forestObs [TimedTree.leaf z h]) x y = h := by
  obtain ⟨c, hc, hx, hy⟩ := hT
  simp only [forestObs_singleton, mem_singleton, Phylogenetics.TimedTree.tree_leaf,
    GeneTree.leafSet_leaf] at hc
  rw [hc, mem_singleton] at hx hy
  subst x y
  refine ⟨rfl, rfl, ?_⟩
  have hT' : TogetherF (forestObs [TimedTree.leaf z h]) z z :=
    ⟨{z}, by simp [forestObs_singleton, GeneTree.leafSet_leaf], mem_singleton_self z,
      mem_singleton_self z⟩
  unfold mergeHt mrcaClus
  rw [ite_eq_left hT']
  simp [forestObs_singleton, GeneTree.clusters, Finset.filter_singleton]

/-! ### Good sources -/

/-- Sources with nonnegative waiting times in every population. -/
def AllGood (η : Finset X → ℕ → ℝ × ℝ) : Prop := ∀ C, GoodSrc (η C)

theorem ae_allGood : ∀ᵐ η ∂hudsonLaw X, AllGood η := by
  unfold AllGood
  rw [ae_all_iff]
  intro C
  have hmap : (hudsonLaw X).map (fun η => η C) = popSourceLaw := by
    unfold hudsonLaw
    exact (measurePreserving_eval (fun _ : Finset X => popSourceLaw) C).map_eq
  have h := ae_goodSrc
  rw [← hmap] at h
  exact ae_of_ae_map (measurable_pi_apply C).aemeasurable h

/-! ### Merge heights below the current height -/

/-- The merge heights of the forests of a state are at most `t`. -/
def MergesLe (s : State X k) (t : ℝ) : Prop :=
  ∀ j x y, TogetherF (forestObs (s.forest j)) x y →
    mergeHt (forestObs (s.forest j)) x y ≤ (t : WithTop ℝ)

theorem MergesLe.mono {s : State X k} {t t' : ℝ} (h : MergesLe s t) (htt : t ≤ t') :
    MergesLe s t' :=
  fun j x y hT => (h j x y hT).trans (WithTop.coe_le_coe.2 htt)

theorem MergesLe.apply_settle {s : State X k} (hs : s.Valid) {T t : ℝ} (h : MergesLe s T)
    (ht : t ≤ T) {e : Event} (he : s.IsEvent e) : MergesLe ((s.apply e t).settle) T := by
  intro j x y hT
  rw [State.mergeHt_apply_settle hs he t j x y]
  split_ifs with h1
  · exact h j x y h1
  · exact WithTop.coe_le_coe.2 ht

private theorem mergesLe_outPop {r : ℕ → ℝ} {T : ℝ} {st : State X k × ℝ} (hs : st.1.Valid)
    (h : MergesLe st.1 T) {ω : ℕ → ℝ × ℝ} (hω : GoodSrc ω) :
    MergesLe (outPop r (T : WithTop ℝ) st ω) T := by
  have hstep : ∀ (st st' : State X k × ℝ) (p : ℝ × ℝ), (st.1.Valid ∧ MergesLe st.1 T) →
      0 ≤ p.1 → stepPop r (T : WithTop ℝ) p st = some st' → st'.1.Valid ∧ MergesLe st'.1 T := by
    intro st st' p hP _ hst
    obtain ⟨-, -, hlt⟩ := stepPop_eq_some_spec hst
    obtain ⟨e, he, hs'⟩ := exists_of_stepPop_eq_some hst
    rw [hs']
    exact ⟨hP.1.apply_settle he _, hP.2.apply_settle hP.1 (WithTop.coe_lt_coe.1 hlt).le he⟩
  obtain ⟨t', -, h'⟩ := outPop_good_inv (fun st => st.1.Valid ∧ MergesLe st.1 T) hstep st hω
    ⟨hs, h⟩
  exact h'

theorem two_le_card_of_ne {σ : SpeciesTree X} {C : Finset X} (hC : C ∈ σ.clusters)
    (h1 : C.card ≠ 1) : 2 ≤ C.card := by
  have := card_pos.2 (σ.nonempty_of_mem C hC)
  omega

/-- **The merge heights entering and leaving a population** are at most its bottom and its
top. -/
theorem mergesLe_tree (σ : SpeciesTree X) (r : ℕ → ℝ) {η : Finset X → ℕ → ℝ × ℝ}
    (hη : AllGood η) : ∀ (n : ℕ) {C : Finset X}, C.card = n → C ∈ σ.clusters →
      MergesLe (enteringState (k := k) σ r η C) (speciesHeight σ C) ∧
      (C ≠ univ → MergesLe (leavingState (k := k) σ r η C) (speciesHeight σ C + σ.length C)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro C hn hC
  have hcov := (valid_covers (k := k) σ r η _ rfl hC).1
  have hent : MergesLe (enteringState (k := k) σ r η C) (speciesHeight σ C) := by
    intro j x y hT
    have hxC : x ∈ C := mem_toList.1 ((hcov.2 j).mem_iff.1 (mem_lineageTaxa_of_togetherF hT))
    by_cases h1 : C.card = 1
    · obtain ⟨z, rfl⟩ := card_eq_one.1 h1
      rw [forest_enteringState_singleton] at hT ⊢
      rw [(togetherF_leaf hT).2.2]
    · obtain ⟨B, hB, hxB⟩ := σ.isHierarchy.exists_mem_childClusters (two_le_card_of_ne hC h1) hxC
      have hBc := mem_childClusters.1 hB
      obtain ⟨h1', h2'⟩ := togetherF_enteringState_child σ r η hC hB j hxB y
      have hTB := h1'.1 hT
      have hBu : B ≠ univ := fun e => not_subset_of_ssubset hBc.2.1 (e ▸ subset_univ C)
      rw [h2' hTB]
      have := (ih B.card (hn ▸ card_lt_card hBc.2.1) rfl hBc.1).2 hBu j x y hTB
      rwa [speciesHeight_add_length σ hC hB] at this
  refine ⟨hent, fun hCu => ?_⟩
  rw [leavingState_eq, populationTop, ite_eq_right hCu]
  exact mergesLe_outPop (st := (enteringState (k := k) σ r η C, speciesHeight σ C)) hcov.1
    (hent.mono (le_add_of_nonneg_right (σ.length_pos C hC hCu).le)) (hη C)

/-! ### Persistence up to the root -/

variable [Nonempty X]

/-- **The merge heights entering a population persist to the root**: two species together in the
state entering the population of `C`, the first in `C`, have that merge height in the eventual
forest of the root; two species apart there merge in it no lower than the bottom of `C`, if at
all. -/
theorem persist_entering (σ : SpeciesTree X) (r : ℕ → ℝ) {η : Finset X → ℕ → ℝ × ℝ}
    (hη : AllGood η) : ∀ (n : ℕ) {C : Finset X}, Fintype.card X - C.card = n →
      C ∈ σ.clusters → ∀ (j : Fin k) (x y : X), x ∈ C →
      (TogetherF (forestObs ((enteringState (k := k) σ r η C).forest j)) x y →
        mergeHt (rootObs σ r j η) x y =
          mergeHt (forestObs ((enteringState (k := k) σ r η C).forest j)) x y) ∧
      (¬ TogetherF (forestObs ((enteringState (k := k) σ r η C).forest j)) x y →
        mergeHt (rootObs σ r j η) x y = ⊤ ∨
          ∃ h : ℝ, mergeHt (rootObs σ r j η) x y = h ∧ speciesHeight σ C ≤ h) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro C hn hC j x y hxC
  have hs := (valid_covers (k := k) σ r η _ rfl hC).1.1
  by_cases hCu : C = univ
  · subst hCu
    exact runPop_mergeHt (r := r) (top := populationTop σ univ) hs (speciesHeight σ univ)
      (hη univ) (evIdx r (populationTop σ univ) j (enteringState σ r η univ,
        speciesHeight σ univ) (η univ)) j x y
  · have hP := σ.isHierarchy.parentCluster_mem hC hCu
    have hCP := σ.isHierarchy.mem_childClusters_parentCluster hC hCu
    have hss := σ.isHierarchy.ssubset_parentCluster hC hCu
    have hlt : Fintype.card X - (parentCluster σ.clusters C).card < n := by
      have h1 := card_lt_card hss
      have h2 := card_le_univ (parentCluster σ.clusters C)
      omega
    have ihP := ih _ hlt rfl hP j x y (hss.subset hxC)
    obtain ⟨hch1, hch2⟩ := togetherF_enteringState_child σ r η hP hCP j hxC y
    have hrun := outPop_mergeHt (r := r) (top := populationTop σ C) hs (speciesHeight σ C)
      (hη C) j x y
    rw [← leavingState_eq] at hrun
    have htop := speciesHeight_add_length σ hP hCP
    have hlen := σ.length_pos C hC hCu
    constructor
    · intro hT
      have hL := hrun.1 hT
      have hTL : TogetherF (forestObs ((leavingState (k := k) σ r η C).forest j)) x y := by
        by_contra hn'
        have := (mergeHt_eq_top_iff _ _ _).2 hn'
        rw [hL] at this
        exact (mergeHt_eq_top_iff _ _ _).1 this hT
      rw [ihP.1 (hch1.2 hTL), hch2 hTL, hL]
    · intro hT
      rcases hrun.2 hT with h | ⟨h, hh, hle⟩
      · have hTL := (mergeHt_eq_top_iff _ _ _).1 h
        rcases ihP.2 (fun h' => hTL (hch1.1 h')) with h' | ⟨h', hh', hle'⟩
        · exact Or.inl h'
        · exact Or.inr ⟨h', hh', by linarith⟩
      · have hTL : TogetherF (forestObs ((leavingState (k := k) σ r η C).forest j)) x y := by
          by_contra hn'
          rw [(mergeHt_eq_top_iff _ _ _).2 hn'] at hh
          exact WithTop.top_ne_coe hh
        exact Or.inr ⟨h, by rw [ihP.1 (hch1.2 hTL), hch2 hTL, hh], hle⟩

/-- **The merge heights leaving a population persist to the root**, as `persist_entering`, with
the top of the population for the species apart. -/
theorem persist_leaving (σ : SpeciesTree X) (r : ℕ → ℝ) {η : Finset X → ℕ → ℝ × ℝ}
    (hη : AllGood η) {C : Finset X} (hC : C ∈ σ.clusters) (hCu : C ≠ univ) (j : Fin k)
    {x : X} (hxC : x ∈ C) (y : X) :
    (TogetherF (forestObs ((leavingState (k := k) σ r η C).forest j)) x y →
      mergeHt (rootObs σ r j η) x y =
        mergeHt (forestObs ((leavingState (k := k) σ r η C).forest j)) x y) ∧
    (¬ TogetherF (forestObs ((leavingState (k := k) σ r η C).forest j)) x y →
      mergeHt (rootObs σ r j η) x y = ⊤ ∨
        ∃ h : ℝ, mergeHt (rootObs σ r j η) x y = h ∧ speciesHeight σ C + σ.length C ≤ h) := by
  have hP := σ.isHierarchy.parentCluster_mem hC hCu
  have hCP := σ.isHierarchy.mem_childClusters_parentCluster hC hCu
  have hss := σ.isHierarchy.ssubset_parentCluster hC hCu
  have ihP := persist_entering (k := k) σ r hη _ rfl hP j x y (hss.subset hxC)
  obtain ⟨hch1, hch2⟩ := togetherF_enteringState_child σ r η hP hCP j hxC y
  rw [speciesHeight_add_length σ hP hCP]
  exact ⟨fun hT => by rw [ihP.1 (hch1.2 hT), hch2 hT], fun hT => ihP.2 fun h => hT (hch1.1 h)⟩

/-! ### The killed lengths from the root merge heights -/

/-- A height clamped to the population of `C`: between its bottom and its top. -/
def clampPop (σ : SpeciesTree X) (C : Finset X) (m : ℝ) : ℝ :=
  if C = univ then max (speciesHeight σ C) m
  else max (speciesHeight σ C) (min m (speciesHeight σ C + σ.length C))

variable (sp : Fin 4 → X)

/-- **The killed lengths of a population from the root merge heights**: when every atom of `A` (in
`C`) merges with its partner at the height `m a` in the root forest, the SU lengths killed in the
population of `C` are the integrals of the rate from its bottom to `m a` clamped to it. -/
theorem killSum_eq_clamp (σ : SpeciesTree X) {R : ℝ} {η : Finset X → ℕ → ℝ × ℝ}
    (hη : AllGood η) {C : Finset X} (hC : C ∈ σ.clusters) (hCu : C ≠ univ)
    {A : Finset (Fin 4)} (hA : ∀ a ∈ A, sp a ∈ C) (ρ' : ℝ → ℝ) {m : Fin 4 → ℝ}
    (hm : ∀ a ∈ A, mergeHt (rootObs (k := 2) σ (fun _ => R) (atomSite a) η) (sp a)
      (sp (partner a)) = m a) :
    killSum sp A ρ' ((enteringState (k := 2) σ (fun _ => R) η C).cfg sp) (speciesHeight σ C)
        (speciesHeight σ C + σ.length C)
        (pairView 0 1 (leavingState (k := 2) σ (fun _ => R) η C)) =
      ∑ a ∈ A, ∫ h in speciesHeight σ C..clampPop σ C (m a), ρ' h := by
  have hs := (valid_covers (k := 2) σ (fun _ => R) η _ rfl hC).1.1
  have hlen := σ.length_pos C hC hCu
  have hmle := mergesLe_tree (k := 2) σ (fun _ => R) hη _ rfl hC
  unfold killSum
  rw [Finset.sum_filter]
  refine sum_congr rfl fun a ha => ?_
  have hpe := persist_entering (k := 2) σ (fun _ => R) hη _ rfl hC (atomSite a) (sp a)
    (sp (partner a)) (hA a ha)
  have hpl := persist_leaving (k := 2) σ (fun _ => R) hη hC hCu (atomSite a) (hA a ha)
    (sp (partner a))
  rw [hm a ha] at hpe hpl
  unfold clampPop
  rw [ite_eq_right hCu]
  split_ifs with hab
  · have hTe : ¬ TogetherF (forestObs ((enteringState (k := 2) σ (fun _ => R) η C).forest
        (atomSite a))) (sp a) (sp (partner a)) := fun h => hab ((State.cfg_partner_iff hs a).2 h)
    have hbot : speciesHeight σ C ≤ m a := by
      rcases hpe.2 hTe with h | ⟨h, hh, hle⟩
      · exact absurd h WithTop.coe_ne_top
      · rw [WithTop.coe_inj.1 hh]; exact hle
    unfold atomMerge
    rw [viewForest_pairView]
    by_cases hTL : TogetherF (forestObs ((leavingState (k := 2) σ (fun _ => R) η C).forest
        (atomSite a))) (sp a) (sp (partner a))
    · have h1 := hpl.1 hTL
      have h2 := (hmle.2 hCu) (atomSite a) _ _ hTL
      rw [← h1] at h2 ⊢
      have h2' : m a ≤ speciesHeight σ C + σ.length C := WithTop.coe_le_coe.1 h2
      rw [capTop_coe, min_eq_left h2', max_eq_right hbot]
    · rw [(mergeHt_eq_top_iff _ _ _).2 hTL, capTop_top]
      rcases hpl.2 hTL with h | ⟨h, hh, hle⟩
      · exact absurd h WithTop.coe_ne_top
      · rw [← WithTop.coe_inj.1 hh] at hle
        rw [min_eq_right hle]
  · have hTe : TogetherF (forestObs ((enteringState (k := 2) σ (fun _ => R) η C).forest
        (atomSite a))) (sp a) (sp (partner a)) := (State.cfg_partner_iff hs a).1 (not_not.1 hab)
    have h1 := hpe.1 hTe
    have h2 := hmle.1 (atomSite a) _ _ hTe
    rw [← h1] at h2
    have h2' : m a ≤ speciesHeight σ C := WithTop.coe_le_coe.1 h2
    rw [max_eq_left ((min_le_left _ _).trans h2'), intervalIntegral.integral_same]

/-- **The killed lengths of the root population from the root merge heights**, as
`killSum_eq_clamp`. -/
theorem rootKill_eq_clamp (σ : SpeciesTree X) {R : ℝ} {η : Finset X → ℕ → ℝ × ℝ}
    (hη : AllGood η) (A : Finset (Fin 4)) (ρ' : ℝ → ℝ) {m : Fin 4 → ℝ}
    (hm : ∀ a ∈ A, mergeHt (rootObs (k := 2) σ (fun _ => R) (atomSite a) η) (sp a)
      (sp (partner a)) = m a) :
    rootKill sp A ρ' ((enteringState (k := 2) σ (fun _ => R) η univ).cfg sp)
        (speciesHeight σ univ)
        (evPair (fun _ => R) ⊤ 0 1 (enteringState (k := 2) σ (fun _ => R) η univ,
          speciesHeight σ univ) (η univ)) =
      ∑ a ∈ A, ∫ h in speciesHeight σ univ..clampPop σ univ (m a), ρ' h := by
  have hs := (valid_covers (k := 2) σ (fun _ => R) η _ rfl σ.univ_mem).1.1
  have hmle := mergesLe_tree (k := 2) σ (fun _ => R) hη _ rfl σ.univ_mem
  have hroot : ∀ j : Fin 2, pairForest (evPair (fun _ => R) ⊤ 0 1
      (enteringState (k := 2) σ (fun _ => R) η univ, speciesHeight σ univ) (η univ)) j =
      rootObs (k := 2) σ (fun _ => R) j η := by
    intro j
    rw [pairForest_evPair, rootObs, populationTop, ite_eq_left rfl]
  unfold rootKill
  rw [Finset.sum_filter]
  refine sum_congr rfl fun a ha => ?_
  have hpe := persist_entering (k := 2) σ (fun _ => R) hη _ rfl σ.univ_mem (atomSite a) (sp a)
    (sp (partner a)) (mem_univ _)
  rw [hm a ha] at hpe
  unfold clampPop
  rw [ite_eq_left rfl, hroot, hm a ha]
  split_ifs with hab
  · rfl
  · have hTe : TogetherF (forestObs ((enteringState (k := 2) σ (fun _ => R) η univ).forest
        (atomSite a))) (sp a) (sp (partner a)) := (State.cfg_partner_iff hs a).1 (not_not.1 hab)
    have h1 := hpe.1 hTe
    have h2 := hmle.1 (atomSite a) _ _ hTe
    rw [← h1] at h2
    rw [max_eq_left (WithTop.coe_le_coe.1 h2), intervalIntegral.integral_same]

end Caster.Hudson
