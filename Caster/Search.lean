module

public import Caster.Scoring
public import Caster.Consistency
public import Caster.SearchAux
public import Wastral.Algorithm.Place

/-!
# CASTER's search: Algorithms 1 and 2, and Theorem 2

Zhang, Nielsen, Mirarab (2025), Materials and methods (Theorem 2), supplementary "Optimization
algorithm and Tripartition Scoring" (Algorithms 1 and 2) and "Proof of Theorem 2".

**Algorithm 1** grows a tree by placing the species one by one, in a given order, starting from
the tree on the first three. To place `a` on the current tree `S*`, it reroots `S*` at a leaf and
records, by a post-order traversal (`WeightRecursion`), the total weight `W(P₁|P₂|P₃)` (eq. S6) of
the tripartitions of every placement of `a`: at a leaf `w`, `L_w|{a}|L - L_w`; at a node `w` with
children `u`, `v`, the four tripartitions of lines 20-23. These are the tripartitions that
weighted ASTRAL's `ColorNode` records (`Wastral.placeEntries`, Zhang and Mirarab 2022, Algorithm
S1). The new tree is the optimal tree of `OptimalTopology` (Algorithm 2) over these tripartitions.
**Algorithm 2** is the dynamic program of weighted ASTRAL (`Wastral.optimalTreeDP`): it finds a
tree of largest total weight whose tripartitions are in the table, under any rule for breaking
ties (`Wastral.IsDPTraceback`). CASTER runs Algorithm 1 in several orders and synthesizes the trees
with Algorithm 2 over all their tripartitions.

* `casterTable w M R L_S a`: the table of `WeightRecursion` for placing `a` on the rooted tree `R`.
* `IsGreedyRun w M l L R`: `R` is a tree that Algorithm 1 can build on the species `L` of the list
  `l`, placing them in the order of `l`.
* `IsCasterOutput w M ls T`: `T` is a tree that the search can return from greedy runs in the
  orders `ls i`.
* `greedy_placement` (`supp:alg1`): each step returns a placement of `a` of largest score among the
  placements.
* `alg2_optimal` (`main:alg2`): the final tree, rooted at a leaf as in Algorithm 2, has the largest
  score among the trees drawing their tripartitions from the greedy trees; `exists_alg2_output`:
  it exists, on at least two species.
* `placement_tripartitions` (`supp:alg1`): the categories (a), (b) of p. S6 and their number.
* `order_matters` (`main:greedy-infinite`): with finitely many sites the order of the species can
  change the tree.
* `theorem2_site`, `theorem2_pair` (`thm2`, `main:greedy-infinite`): in every order, the tree
  built by Algorithm 1, and the tree the search returns, is the species tree with probability
  tending to one.

## Proofs

* `greedy_placement`: the table holds the tripartition weights of the summed quartet weights
  (`tripWeight_eq_tripartitionWeight`), so the value of a tree of the dynamic program's search space
  is twice its score (the anchor identity, `Wastral.IsTableTree.value_eq`), and that search space is
  the set of placements (`Wastral.mem_placements_of_isTableTree`,
  `Wastral.isTableTree_of_mem_placements`): weighted ASTRAL's Theorem 3 with CASTER's table.
* `alg2_optimal`: a binary tree rooted at the leaf `a` is a rooted binary tree on the other
  species joined to `a` (`search_exists_rootedAt`); when the node tripartitions of the tree are
  those of greedy trees, it is in the search space of the final dynamic program
  (`search_isTableTree_finalTable`), whose value is twice the score
  (`search_two_mul_quartetSupport_join`).
* `order_matters`: the alignment `ACCGC`, `GCGGG`, `TGGTC`, `AACTC` on the species `0, …, 4` with
  the JC69 weights. In the order `0, 1, 2, 3, 4` the run builds `((1, 2), 3, (0, 4))`, in the order
  `4, 3, 2, 1, 0` it builds `((2, 3), 4, (0, 1))`, every step having a unique placement of largest
  score. The scores are sums of the weights of the quartet trees displayed (`om_bridge`), computed
  by `decide`.
* `theorem2_site`, `theorem2_pair`: the proof of Theorem 2, by induction on the species placed.
  Theorem 1 (`consistent_of_quartetGaps`, with premise 3, `premise3_site`, `premise3_pair`) holds
  on the species of each step: on every set `L` of species, every rooted binary tree on `L` that
  does not agree with the species tree `S` scores less than `S` restricted to `L`
  (`search_exists_agrees`). Its events are measurable and finitely many, so they hold together
  with probability tending to one (`search_tendsto_thm1`). On that event, `S` restricted to the
  species placed so far, with `a`, is a placement of `a` (`Wastral.exists_place_agrees`); the
  output of the step scores at least as much (`greedy_placement`), so by Theorem 1 it agrees with
  `S` (`search_isGreedyRun_agrees`). All greedy trees are then `S`, and the output of Algorithm 2
  scores at least as much as `S` (`alg2_optimal`), so by Theorem 1 on all the species it is `S`
  (`search_eq_of_thm1`).
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory Filter Topology Phylogenetics Phylogenetics.Nucleotide Wastral
open scoped Classical

namespace Caster

variable {X : Type*} [Fintype X] [DecidableEq X] {α : Type*}

/-- **The table of `WeightRecursion`** (Algorithm 1, lines 11-24) for placing `a` on the rooted
binary tree `R` on the species `L_S`: each tripartition that it records, with its total weight
`W(P₁|P₂|P₃)` (eq. S6). -/
def casterTable {ι : Type*} [Fintype ι] (w : ι → α → α → α → α → ℝ) (M : ι → X → α)
    (R : Finset (Finset X)) (LS : Finset X) (a : X) : Table X :=
  fun t => if t ∈ placeEntries R LS {a} then some (tripWeight w M t.1 t.2.1 t.2.2) else none

/-- **A run of Algorithm 1** placing the species of the list `l` in its order: `IsGreedyRun w M l
L R` when `R` is a rooted binary tree on the species `L` of `l` that the run can reach. It starts
from a tree on the first three species (line 3); each placement (lines 4-9) reroots the current
tree at a leaf (any rooted binary tree on the same species `L_S` with the same quartet trees on
`L_S`, `Wastral.Agrees`, so with the same unrooted tree on `L_S`, whose root has a leaf as a
child), fills the table, and takes a tree that the dynamic program returns under some rule for
breaking ties. -/
inductive IsGreedyRun {ι : Type*} [Fintype ι] (w : ι → α → α → α → α → ℝ) (M : ι → X → α) :
    List X → Finset X → Finset (Finset X) → Prop
  | start {x y z : X} {R : Finset (Finset X)} (hd : [x, y, z].Nodup)
      (hR : IsBinaryClusterTree univ {x, y, z} R) : IsGreedyRun w M [x, y, z] {x, y, z} R
  | step {l : List X} {LS : Finset X} {R R' O : Finset (Finset X)} {a : X}
      (h : IsGreedyRun w M l LS R) (ha : a ∉ LS) (hR' : IsBinaryClusterTree univ LS R')
      (hsame : Agrees R LS R') (hleaf : ∃ x ∈ LS, {x} ∈ childClusters R' LS)
      (hO : IsDPTraceback (casterTable w M R' LS a) (LS ∪ {a}) (LS ∪ {a}) O) :
      IsGreedyRun w M (l ++ [a]) (LS ∪ {a}) O

/-- The tripartition `(A, B, C)` is that of an internal node of the unrooted binary tree `T`, given
by the sides of its splits. -/
def IsNodeTripartition (T : Finset (Finset X)) (t : Tripartition X) : Prop :=
  t.1 ∈ T ∧ t.2.1 ∈ T ∧ t.2.2 ∈ T ∧ t.1.Nonempty ∧ t.2.1.Nonempty ∧ t.2.2.Nonempty ∧
    Disjoint t.1 t.2.1 ∧ Disjoint t.1 t.2.2 ∧ Disjoint t.2.1 t.2.2 ∧ t.1 ∪ t.2.1 ∪ t.2.2 = univ

/-- **The table of the final dynamic program**: the tripartitions of the internal nodes of the
greedy trees `𝒯 i`, with their total weights. -/
def finalTable {ι : Type*} [Fintype ι] (w : ι → α → α → α → α → ℝ) (M : ι → X → α) {r : ℕ}
    (𝒯 : Fin r → Finset (Finset X)) : Table X :=
  fun t => if ∃ i, IsNodeTripartition (𝒯 i) t then some (tripWeight w M t.1 t.2.1 t.2.2) else none

/-- **An output of CASTER's search**: greedy runs in the orders `ls i`, each a list of all the
species, then the dynamic program of Algorithm 2 over the tripartitions of their trees, rooted at a
leaf `a` (line 2, `OptimalTopologyDP(L_{S*} - {a})`): a rooted tree `O` on the other species, all of
whose tripartitions `(P₁|P₂|L - P)` are in the table, joined to `a` at the root. -/
def IsCasterOutput {ι : Type*} [Fintype ι] (w : ι → α → α → α → α → ℝ) (M : ι → X → α) {r : ℕ}
    (ls : Fin r → List X) (T : Finset (Finset X)) : Prop :=
  ∃ 𝒯 : Fin r → Finset (Finset X), (∀ i, ∃ R, IsGreedyRun w M (ls i) univ R ∧ 𝒯 i = unroot R) ∧
    ∃ (a : X) (O : Finset (Finset X)),
      IsDPTraceback (finalTable w M 𝒯) univ (univ.erase a) O ∧
        T = unroot (insert univ (insert {a} O))

/-- The score of a rooted tree on the species `L`: CASTER's score over the quartets on `L`. -/
def rootedScore {ι : Type*} [Fintype ι] (w : ι → α → α → α → α → ℝ) (M : ι → X → α)
    (L : Finset X) (R : Finset (Finset X)) : ℝ :=
  ∑ j, quartetSupport (restrictWeight L fun s => quartetWeight (w j) s (M j)) R

/-- The score of a rooted tree on `L` is the quartet score of the summed weights restricted to the
quartet trees on `L`. -/
theorem search_rootedScore_eq {ι : Type*} [Fintype ι] (w : ι → α → α → α → α → ℝ)
    (M : ι → X → α) (L : Finset X) (R : Finset (Finset X)) :
    rootedScore w M L R =
      quartetSupport (restrictWeight L fun s => ∑ j, quartetWeight (w j) s (M j)) R := by
  rw [rootedScore, search_sum_quartetSupport, search_restrictWeight_sum]

/-- The table of `WeightRecursion` has an entry exactly at the tripartitions of `placeEntries`. -/
theorem search_casterTable_isSome {ι : Type*} [Fintype ι] {w : ι → α → α → α → α → ℝ}
    {M : ι → X → α} {R : Finset (Finset X)} {LS : Finset X} {a : X} (t : Tripartition X) :
    (casterTable w M R LS a t).isSome ↔ t ∈ placeEntries R LS {a} := by
  unfold casterTable
  split_ifs with h <;> simp [h]

/-- The table of `WeightRecursion` holds the true tripartition weights of the summed quartet
weights on `L_S ∪ {a}` (eq. S6). -/
theorem search_isWeightTable_casterTable {ι : Type*} [Fintype ι] {w : ι → α → α → α → α → ℝ}
    (hw : ∀ j, IsQuartetSymmetric (w j)) (M : ι → X → α) {R : Finset (Finset X)}
    {LS : Finset X} (hR : IsBinaryClusterTree univ LS R) {a : X} (ha : a ∉ LS) :
    IsWeightTable (fun s => ∑ j, quartetWeight (w j) s (M j)) (LS ∪ {a})
      (casterTable w M R LS a) := by
  intro t v ht
  unfold casterTable at ht
  split_ifs at ht with hmem
  · obtain ⟨h12, h13, h23, hsub⟩ := search_placeEntries_disjoint hR ha hmem
    rw [← Option.some.inj ht, tripWeight_eq_tripartitionWeight hw M h12 h13 h23]
    have := tripartitionWeight_inter_eq (fun s => ∑ j, quartetWeight (w j) s (M j)) (M := univ)
      (fun s hs => absurd (subset_univ _) hs) hsub
    simpa only [inter_univ] using this

/-- **Each placement is optimal** (`supp:alg1`): a step of Algorithm 1 returns a placement of `a`
on the rerooted tree, of largest score among all the placements (the table holds the true weights
of eq. S6 for the tripartitions of the placements, and the dynamic program's search space is the
set of placements). -/
theorem greedy_placement {ι : Type*} [Fintype ι] {w : ι → α → α → α → α → ℝ}
    (hw : ∀ j, IsQuartetSymmetric (w j)) (M : ι → X → α) {LS : Finset X}
    {R O : Finset (Finset X)} {a : X} (hR : IsBinaryClusterTree univ LS R) (ha : a ∉ LS)
    (hO : IsDPTraceback (casterTable w M R LS a) (LS ∪ {a}) (LS ∪ {a}) O) :
    O ∈ placements R a ∧ ∀ P ∈ placements R a, rootedScore w M (LS ∪ {a}) P ≤
      rootedScore w M (LS ∪ {a}) O := by
  have hdom : ∀ t, (casterTable w M R LS a t).isSome ↔ t ∈ placeEntries R LS {a} :=
    search_casterTable_isSome
  obtain ⟨v, hT, -, hmax⟩ := hO.spec
  refine ⟨mem_placements_of_isTableTree hR ha (fun t ht => (hdom t).1 ht) hT, fun P hP => ?_⟩
  obtain ⟨v', hP'⟩ := isTableTree_of_mem_placements hR ha (fun t ht => (hdom t).2 ht) hP
  have hW := search_isWeightTable_casterTable hw M hR ha
  have h1 := hP'.value_eq hW
  have h2 := hT.value_eq hW
  have h3 := hmax P v' hP'
  rw [search_rootedScore_eq, search_rootedScore_eq]
  linarith

/-- The table of the final dynamic program holds the true tripartition weights of the summed
quartet weights (eq. S6). -/
theorem search_isWeightTable_finalTable {ι : Type*} [Fintype ι] {w : ι → α → α → α → α → ℝ}
    (hw : ∀ j, IsQuartetSymmetric (w j)) (M : ι → X → α) {r : ℕ}
    (𝒯 : Fin r → Finset (Finset X)) :
    IsWeightTable (fun s => ∑ j, quartetWeight (w j) s (M j)) univ (finalTable w M 𝒯) := by
  intro t v ht
  unfold finalTable at ht
  split_ifs at ht with h
  · obtain ⟨i, -, -, -, -, -, -, h12, h13, h23, -⟩ := h
    rw [← Option.some.inj ht, tripWeight_eq_tripartitionWeight hw M h12 h13 h23,
      search_restrictWeight_univ]

/-- A node `U` with child `A` of a rooted binary tree `O` on all the species but `a`, whose
clusters are sides of splits of `T`, gives the node tripartition `(A|U - A|Uᶜ)` of `T`. -/
theorem search_isNodeTripartition {T O : Finset (Finset X)} {a : X}
    (hO : IsBinaryClusterTree univ (univ.erase a) O) (hOT : ∀ U ∈ O, U ∈ T)
    (hTc : ∀ U ∈ T, Uᶜ ∈ T) {U A : Finset X} (hU : U ∈ O) (hA : A ∈ childClusters O U) :
    IsNodeTripartition T (A, U \ A, univ \ U) := by
  obtain ⟨hAO, hAU, -⟩ := mem_childClusters.1 hA
  have hAne := hO.nonempty A hAO
  have h2 : 2 ≤ U.card := by
    have h1 := card_lt_card hAU
    have h0 := card_pos.2 hAne
    omega
  obtain ⟨B, hB, D, hD, hBD, rfl⟩ := IsBinaryClusterTree.exists_split hO _ hU h2
  rw [childClusters_eq_pair_of_laminar hO.laminar hO.nonempty hB hD hBD] at hA
  have hrest : (B ∪ D) \ A ∈ O := by
    rcases mem_insert.1 hA with rfl | hA
    · rw [union_sdiff_cancel_left hBD]; exact hD
    · rw [mem_singleton] at hA
      subst hA
      rw [union_sdiff_cancel_right hBD]; exact hB
  have haU : a ∉ B ∪ D := fun h => notMem_erase a univ (hO.subset _ hU h)
  refine ⟨hOT A hAO, hOT _ hrest, ?_, hAne, hO.nonempty _ hrest, ⟨a, by simpa using haU⟩,
    disjoint_sdiff, Disjoint.mono_left hAU.subset disjoint_sdiff,
    Disjoint.mono_left sdiff_subset disjoint_sdiff, ?_⟩
  · rw [← compl_eq_univ_sdiff]
    exact hTc _ (hOT _ hU)
  · rw [union_sdiff_of_subset hAU.subset, union_sdiff_of_subset (subset_univ _)]

/-- A binary tree whose node tripartitions are in the final table, rooted at the leaf `a`, is in the
search space of the final dynamic program on the other species. -/
theorem search_isTableTree_finalTable {ι : Type*} [Fintype ι] {w : ι → α → α → α → α → ℝ}
    {M : ι → X → α} {r : ℕ} {𝒯 : Fin r → Finset (Finset X)} {a : X} {O : Finset (Finset X)}
    (hO : IsBinaryClusterTree univ (univ.erase a) O)
    (hT : ∀ t, IsNodeTripartition (unroot (insert univ (insert {a} O))) t →
      ∃ i, IsNodeTripartition (𝒯 i) t) :
    ∃ v, IsTableTree (finalTable w M 𝒯) univ (univ.erase a) O v := by
  refine isTableTree_of_forall hO fun U hU A hA => Or.inl ?_
  have hOT : ∀ U ∈ O, U ∈ unroot (insert univ (insert {a} O)) := fun U hU =>
    mem_unroot.2 (Or.inl ⟨mem_insert_of_mem (mem_insert_of_mem hU), fun h =>
      notMem_erase a univ (hO.subset U hU (h ▸ mem_univ a))⟩)
  have h := hT _ (search_isNodeTripartition hO hOT (fun U hU => compl_mem_unroot.2 hU) hU hA)
  unfold finalTable
  rw [ite_eq_left h]
  rfl

/-- **Algorithm 2 is optimal** (`main:alg2`): rooted at a leaf `a`, the dynamic program returns a
binary tree whose score is the largest among the binary trees all of whose internal nodes have
tripartitions of the greedy trees. -/
theorem alg2_optimal {ι : Type*} [Fintype ι] {w : ι → α → α → α → α → ℝ}
    (hw : ∀ j, IsQuartetSymmetric (w j)) (M : ι → X → α) {r : ℕ} (𝒯 : Fin r → Finset (Finset X))
    {a : X} {O : Finset (Finset X)}
    (hO : IsDPTraceback (finalTable w M 𝒯) univ (univ.erase a) O) :
    IsBinaryTree (unroot (insert univ (insert {a} O))) ∧
      ∀ T, IsBinaryTree T →
        (∀ t, IsNodeTripartition T t → ∃ i, IsNodeTripartition (𝒯 i) t) →
          casterScore w M T ≤ casterScore w M (unroot (insert univ (insert {a} O))) := by
  have hW := search_isWeightTable_finalTable hw M 𝒯
  obtain ⟨v, hT, -, hmax⟩ := hO.spec
  have hbinO := hT.isBinaryClusterTree
  refine ⟨(search_isBinaryClusterTree_join hbinO).isBinaryTree_unroot, fun T hTb hTt => ?_⟩
  have hX : 2 ≤ Fintype.card X := by
    obtain ⟨b, hb⟩ := hbinO.nonempty _ hbinO.self_mem
    have : 1 < Fintype.card X := Fintype.one_lt_card_iff.2 ⟨a, b, (ne_of_mem_erase hb).symm⟩
    omega
  obtain ⟨O', hO', -, rfl⟩ := search_exists_rootedAt hTb hX a
  obtain ⟨v', hv'⟩ := search_isTableTree_finalTable (w := w) (M := M) hO' hTt
  have h1 := hv'.value_eq_treeWeight hW
  have h2 := hT.value_eq_treeWeight hW
  have h3 := hmax _ _ hv'
  rw [search_restrictWeight_univ] at h1 h2
  have e1 := search_two_mul_quartetSupport_join (fun s => ∑ j, quartetWeight (w j) s (M j)) hO'
  have e2 := search_two_mul_quartetSupport_join (fun s => ∑ j, quartetWeight (w j) s (M j)) hbinO
  rw [search_casterScore_eq, search_casterScore_eq]
  linarith

/-- **The final dynamic program has an output** (`main:alg2`) on at least two species, whenever
some greedy tree is a binary tree on all of them: rooted at `a`, that tree is in the search
space. -/
theorem exists_alg2_output {ι : Type*} [Fintype ι] (w : ι → α → α → α → α → ℝ) (M : ι → X → α)
    {r : ℕ} (𝒯 : Fin r → Finset (Finset X)) (i : Fin r) (hT : IsBinaryTree (𝒯 i))
    (hX : 2 ≤ Fintype.card X) (a : X) :
    ∃ O, IsDPTraceback (finalTable w M 𝒯) univ (univ.erase a) O := by
  obtain ⟨O', hO', -, he⟩ := search_exists_rootedAt hT hX a
  obtain ⟨v, hv⟩ := search_isTableTree_finalTable (w := w) (M := M) hO'
    fun t ht => ⟨i, he ▸ ht⟩
  exact ⟨_, isDPTraceback_optimalTreeDP _ _ (dpScore_ne_bot_iff.2 ⟨O', v, hv⟩)⟩

/-- **The tripartitions of a placement** (`supp:alg1`, p. S6): placing `a` on the rooted binary tree
`R` on the species `L_S`, every tripartition that the table records is, up to the order of its
parts, either that of a node `U` of `R` with children `A`, `B` with `a` added to one part,
`(A ∪ {a}|B|L_S - U)`, `(A|B ∪ {a}|L_S - U)`, `(A|B|(L_S - U) ∪ {a})` (category (a)), or that of the
new node above a node `V`, `(V|{a}|L_S - V)` (category (b), which the paper writes `(P₁ ∪ P₂|{a}|P₃)`
and `(P₁|{a}|P₂ ∪ P₃)`); "there are only `O(n)` such tripartitions": at most `5 |L_S|`. -/
theorem placement_tripartitions {LS : Finset X} {R : Finset (Finset X)}
    (hR : IsBinaryClusterTree univ LS R) (a : X) :
    (∀ t ∈ placeEntries R LS {a},
      (∃ U ∈ R, ∃ A ∈ childClusters R U, ∃ B ∈ childClusters R U, A ≠ B ∧
        ({t.1, t.2.1, t.2.2} : Finset (Finset X)) ∈
          ({{A ∪ {a}, B, LS \ U}, {A, B ∪ {a}, LS \ U}, {A, B, (LS \ U) ∪ {a}}} :
            Finset (Finset (Finset X)))) ∨
      ∃ V ∈ R, ({t.1, t.2.1, t.2.2} : Finset (Finset X)) = {V, {a}, LS \ V}) ∧
    (placeEntries R LS {a}).card ≤ 5 * LS.card := by
  refine ⟨fun t ht => ?_, search_card_placeEntries_le hR {a}⟩
  obtain ⟨w, hw, c, hc, rfl⟩ := mem_placeEntries_iff.1 ht
  by_cases h : HasChildPair R w
  · obtain ⟨hu, hv, huv, -⟩ := childPair_spec h
    rw [nodeCalls_of_hasChildPair h] at hc
    simp only [mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · refine Or.inl ⟨w, hw, _, hu, _, hv, huv, ?_⟩
      rw [union_comm {a}]
      simp
    · refine Or.inl ⟨w, hw, _, hu, _, hv, huv, ?_⟩
      rw [union_comm {a}]
      simp
    · refine Or.inl ⟨w, hw, _, hu, _, hv, huv, ?_⟩
      rw [union_comm {a}]
      simp
    · exact Or.inr ⟨w, hw, rfl⟩
  · rw [nodeCalls_of_not_hasChildPair h, mem_singleton] at hc
    subst hc
    exact Or.inr ⟨w, hw, rfl⟩

/-! ### Two orders that build different trees -/

/-- A step of Algorithm 1 always has an output: the placements are in the search space of the
dynamic program. -/
theorem search_exists_traceback {ι : Type*} [Fintype ι] (w : ι → α → α → α → α → ℝ)
    (M : ι → X → α) {R : Finset (Finset X)} {LS : Finset X} (hR : IsBinaryClusterTree univ LS R)
    {a : X} (ha : a ∉ LS) :
    ∃ O, IsDPTraceback (casterTable w M R LS a) (LS ∪ {a}) (LS ∪ {a}) O := by
  have hdom : ∀ t, (casterTable w M R LS a t).isSome ↔ t ∈ placeEntries R LS {a} :=
    search_casterTable_isSome
  obtain ⟨v, hv⟩ := isTableTree_of_mem_placements hR ha (fun t ht => (hdom t).2 ht)
    (mem_image_of_mem _ hR.self_mem)
  exact ⟨_, isDPTraceback_optimalTreeDP _ _ (dpScore_ne_bot_iff.2 ⟨_, v, hv⟩)⟩

/-- Twice the JC69 weight of Fig. 1C, as an integer. -/
private def omJC (xa xb xc xd : Nucleotide) : ℤ :=
  if xa = xb ∧ xc = xd ∧ xa ≠ xc then 2
  else if (xa = xb ∧ xc ≠ xd ∧ xc ≠ xa ∧ xd ≠ xa) ∨ (xc = xd ∧ xa ≠ xb ∧ xa ≠ xc ∧ xb ≠ xc) then
    -1
  else 0

/-- `omJC` is twice the JC69 weight. -/
private theorem two_mul_jcWeight (xa xb xc xd : Nucleotide) :
    2 * jcWeight xa xb xc xd = omJC xa xb xc xd := by
  unfold jcWeight omJC
  split_ifs <;> norm_num

/-- The alignment of `order_matters`: the columns `ACCGC`, `GCGGG`, `TGGTC`, `AACTC` on the
species `0, …, 4`. -/
private def omM : Fin 4 → Fin 5 → Nucleotide :=
  ![![A, C, C, G, C], ![G, C, G, G, G], ![T, G, G, T, C], ![A, A, C, T, C]]

/-- Twice the summed JC69 weight of the quartet tree `ab|cd` on the alignment `omM`. -/
private def omW (a b c d : Fin 5) : ℤ := ∑ j : Fin 4, omJC (omM j a) (omM j b) (omM j c) (omM j d)

/-- `omW a b c d` is twice the summed JC69 weight of the quartet tree `ab|cd`. -/
private theorem two_mul_omWeight (a b c d : Fin 5) (h : ({a, b, c, d} : Finset (Fin 5)).card = 4) :
    2 * ∑ j, quartetWeight jcWeight (quartetTree a b c d h) (omM j) = (omW a b c d : ℝ) := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := ne_of_card_four h
  have hnd : [a, b, c, d].Nodup := by simp [hab, hac, had, hbc, hbd, hcd]
  rw [mul_sum, omW]
  push_cast
  refine sum_congr rfl fun j _ => ?_
  rw [quartetWeight_eq isQuartetSymmetric_jcWeight (by simp) (by simp) hnd, two_mul_jcWeight]

/-- Twice what the family `P` contributes to the score on the species `a, b, c, d`. -/
private def omPart (P : Finset (Finset (Fin 5))) (a b c d : Fin 5) : ℤ :=
  (if geneTreeDisplays P a b c d = true then omW a b c d else 0) +
    (if geneTreeDisplays P a c b d = true then omW a c b d else 0) +
    (if geneTreeDisplays P a d b c = true then omW a d b c else 0)

/-- Twice the score of the family `P` on the species `Y`, for the alignment `omM`. -/
private def omScore (Y : Finset (Fin 5)) (P : Finset (Finset (Fin 5))) : ℤ :=
  (if ({0, 1, 2, 3} : Finset (Fin 5)) ⊆ Y then omPart P 0 1 2 3 else 0) +
    ((if ({0, 1, 2, 4} : Finset (Fin 5)) ⊆ Y then omPart P 0 1 2 4 else 0) +
    ((if ({0, 1, 3, 4} : Finset (Fin 5)) ⊆ Y then omPart P 0 1 3 4 else 0) +
    ((if ({0, 2, 3, 4} : Finset (Fin 5)) ⊆ Y then omPart P 0 2 3 4 else 0) +
    (if ({1, 2, 3, 4} : Finset (Fin 5)) ⊆ Y then omPart P 1 2 3 4 else 0))))

/-- The sets of four of the five species. -/
private theorem om_powersetCard :
    powersetCard 4 (univ : Finset (Fin 5)) =
      {{0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 3, 4}, {0, 2, 3, 4}, {1, 2, 3, 4}} := by
  decide

/-- Twice the score of a family on the species `Y` is `omScore`: the score is the sum, over the
sets of four species in `Y`, of the weights of the quartet trees on them that the family displays
(`Phylogenetics.geneTreeDisplays`). -/
private theorem om_bridge (Y : Finset (Fin 5)) (P : Finset (Finset (Fin 5))) :
    2 * rootedScore (fun _ : Fin 4 => jcWeight) omM Y P = omScore Y P := by
  rw [search_rootedScore_eq, quartetSupport_restrictWeight_eq, om_powersetCard,
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_pair (by decide),
    search_quartetPart_eq _ _ (by decide) (by decide) (by decide),
    search_quartetPart_eq _ _ (by decide) (by decide) (by decide),
    search_quartetPart_eq _ _ (by decide) (by decide) (by decide),
    search_quartetPart_eq _ _ (by decide) (by decide) (by decide),
    search_quartetPart_eq _ _ (by decide) (by decide) (by decide)]
  simp only [search_displays_quartetTree_iff, mul_add, mul_ite, mul_zero, two_mul_omWeight]
  simp only [omScore, omPart]
  push_cast
  rfl

/-- In the example, a step whose best placement (by the doubled score `omScore`) is unique returns
it. -/
private theorem om_step {R : Finset (Finset (Fin 5))} {LS : Finset (Fin 5)} {a : Fin 5}
    {U₀ : Finset (Fin 5)} (hR : IsBinaryClusterTree univ LS R) (ha : a ∉ LS) (hU₀ : U₀ ∈ R)
    (hbest : ∀ U ∈ R, U ≠ U₀ →
      omScore (LS ∪ {a}) (place R U a) < omScore (LS ∪ {a}) (place R U₀ a))
    {O : Finset (Finset (Fin 5))}
    (hO : IsDPTraceback (casterTable (fun _ : Fin 4 => jcWeight) omM R LS a) (LS ∪ {a})
      (LS ∪ {a}) O) :
    O = place R U₀ a := by
  obtain ⟨hmem, hopt⟩ := greedy_placement (fun _ => isQuartetSymmetric_jcWeight) omM hR ha hO
  obtain ⟨U, hU, rfl⟩ := mem_image.1 hmem
  by_contra hne
  have hlt := hbest U hU fun h => hne (h ▸ rfl)
  have hle := hopt _ (mem_image_of_mem _ hU₀)
  have e1 := om_bridge (LS ∪ {a}) (place R U a)
  have e2 := om_bridge (LS ∪ {a}) (place R U₀ a)
  have : (omScore (LS ∪ {a}) (place R U a) : ℝ) < omScore (LS ∪ {a}) (place R U₀ a) := by
    exact_mod_cast hlt
  linarith

/-- The run in the order `0, 1, 2, 3, 4` from `((0, 1), 2)`: `3` goes above `0`, then `4` above
`0`, which gives the unrooted tree `((1, 2), 3, (0, 4))`. -/
private theorem om_run₁ : ∃ R, IsGreedyRun (fun _ : Fin 4 => jcWeight) omM [0, 1, 2, 3, 4] univ R ∧
    R = place (place (threeLeafTree 0 1 2) {0} 3) {0} 4 := by
  have hR₀ : IsBinaryClusterTree univ {0, 1, 2} (threeLeafTree (0 : Fin 5) 1 2) :=
    threeLeafTree_isBinaryClusterTree (by decide) (by decide) (by decide)
  have h₀ : IsGreedyRun (fun _ : Fin 4 => jcWeight) omM [0, 1, 2] {0, 1, 2}
      (threeLeafTree 0 1 2) := .start (by decide) hR₀
  have ha₁ : (3 : Fin 5) ∉ ({0, 1, 2} : Finset (Fin 5)) := by decide
  obtain ⟨O₁, hO₁⟩ := search_exists_traceback (fun _ : Fin 4 => jcWeight) omM hR₀ ha₁
  have e₁ : O₁ = place (threeLeafTree 0 1 2) {0} 3 :=
    om_step hR₀ ha₁ (by decide) (by decide) hO₁
  have h₁ := IsGreedyRun.step h₀ ha₁ hR₀ (fun _ _ => Iff.rfl) ⟨2, by decide, by decide⟩ hO₁
  have hR₁ : IsBinaryClusterTree univ ({0, 1, 2} ∪ {3}) O₁ := by
    rw [e₁, union_singleton]
    exact isBinaryClusterTree_place_insert hR₀ (by decide) ha₁
  have ha₂ : (4 : Fin 5) ∉ ({0, 1, 2} ∪ {3} : Finset (Fin 5)) := by decide
  obtain ⟨O₂, hO₂⟩ := search_exists_traceback (fun _ : Fin 4 => jcWeight) omM hR₁ ha₂
  have e₂ : O₂ = place O₁ {0} 4 :=
    om_step hR₁ ha₂ (by rw [e₁]; decide) (by rw [e₁]; decide) hO₂
  have h₂ := IsGreedyRun.step h₁ ha₂ hR₁ (fun _ _ => Iff.rfl) ⟨2, by decide, by rw [e₁]; decide⟩ hO₂
  have hu : ({0, 1, 2} ∪ {3} ∪ {4} : Finset (Fin 5)) = univ := by decide
  rw [hu] at h₂
  exact ⟨O₂, h₂, by rw [e₂, e₁]⟩

/-- The run in the order `4, 3, 2, 1, 0` from `((4, 2), 3)`: `1` goes above `4`, then `0` above
`1`, which gives the unrooted tree `((2, 3), 4, (0, 1))`. -/
private theorem om_run₂ : ∃ R, IsGreedyRun (fun _ : Fin 4 => jcWeight) omM [4, 3, 2, 1, 0] univ R ∧
    R = place (place (threeLeafTree 4 2 3) {4} 1) {1} 0 := by
  have e₀ : ({4, 3, 2} : Finset (Fin 5)) = {4, 2, 3} := by decide
  have hR₀ : IsBinaryClusterTree univ {4, 3, 2} (threeLeafTree (4 : Fin 5) 2 3) :=
    e₀ ▸ threeLeafTree_isBinaryClusterTree (by decide) (by decide) (by decide)
  have h₀ : IsGreedyRun (fun _ : Fin 4 => jcWeight) omM [4, 3, 2] {4, 3, 2}
      (threeLeafTree 4 2 3) := .start (by decide) hR₀
  have ha₁ : (1 : Fin 5) ∉ ({4, 3, 2} : Finset (Fin 5)) := by decide
  obtain ⟨O₁, hO₁⟩ := search_exists_traceback (fun _ : Fin 4 => jcWeight) omM hR₀ ha₁
  have e₁ : O₁ = place (threeLeafTree 4 2 3) {4} 1 :=
    om_step hR₀ ha₁ (by decide) (by decide) hO₁
  have h₁ := IsGreedyRun.step h₀ ha₁ hR₀ (fun _ _ => Iff.rfl) ⟨3, by decide, by decide⟩ hO₁
  have hR₁ : IsBinaryClusterTree univ ({4, 3, 2} ∪ {1}) O₁ := by
    rw [e₁, union_singleton]
    exact isBinaryClusterTree_place_insert hR₀ (by decide) ha₁
  have ha₂ : (0 : Fin 5) ∉ ({4, 3, 2} ∪ {1} : Finset (Fin 5)) := by decide
  obtain ⟨O₂, hO₂⟩ := search_exists_traceback (fun _ : Fin 4 => jcWeight) omM hR₁ ha₂
  have e₂ : O₂ = place O₁ {1} 0 :=
    om_step hR₁ ha₂ (by rw [e₁]; decide) (by rw [e₁]; decide) hO₂
  have h₂ := IsGreedyRun.step h₁ ha₂ hR₁ (fun _ _ => Iff.rfl) ⟨3, by decide, by rw [e₁]; decide⟩ hO₂
  have hu : ({4, 3, 2} ∪ {1} ∪ {0} : Finset (Fin 5)) = univ := by decide
  rw [hu] at h₂
  exact ⟨O₂, h₂, by rw [e₂, e₁]⟩

/-- **With finitely many sites the order matters** (`main:greedy-infinite`, main text p. 8: "with a finite number of sites,
different orders can produce different suboptimal topologies"): there are columns, weights and two
orders of the species for which Algorithm 1 builds trees with different unrooted topologies. -/
theorem order_matters :
    ∃ (L : ℕ) (M : Fin L → Fin 5 → Nucleotide) (l₁ l₂ : List (Fin 5)) (R₁ R₂ : Finset (Finset (Fin 5))),
      IsGreedyRun (fun _ => jcWeight) M l₁ univ R₁ ∧ IsGreedyRun (fun _ => jcWeight) M l₂ univ R₂ ∧
        unroot R₁ ≠ unroot R₂ := by
  obtain ⟨R₁, h₁, rfl⟩ := om_run₁
  obtain ⟨R₂, h₂, rfl⟩ := om_run₂
  exact ⟨4, omM, _, _, _, _, h₁, h₂, by decide⟩

/-! ### Theorem 2 -/

/-- **The induction of the proof of Theorem 2.** Suppose that the conclusion of Theorem 1 holds on
every set `L` of species: every rooted binary tree on `L` that does not agree with the binary tree
`S*` on `L` scores less than the trees agreeing with it (`hthm1`). Then every tree that
Algorithm 1 can reach is a rooted binary tree on its species agreeing with `S*` on them. At a step
placing `a` on the current tree, `S*` restricted to `L_S ∪ {a}` is a placement of `a`
(`Wastral.exists_place_agrees`), and the output, a placement of largest score
(`greedy_placement`), scores at least as much; if the output did not agree with `S*`, Theorem 1
on `L_S ∪ {a}` would make it score less. -/
theorem search_isGreedyRun_agrees {ι : Type*} [Fintype ι] {w : ι → α → α → α → α → ℝ}
    (hw : ∀ j, IsQuartetSymmetric (w j)) {M : ι → X → α} {Sstar : Finset (Finset X)}
    (hS : IsBinaryTree Sstar)
    (hthm1 : ∀ L R P, IsBinaryClusterTree univ L R → Agrees P L Sstar → ¬ Agrees R L Sstar →
      rootedScore w M L R < rootedScore w M L P)
    {l : List X} {L : Finset X} {R : Finset (Finset X)} (h : IsGreedyRun w M l L R) :
    IsBinaryClusterTree univ L R ∧ Agrees R L Sstar := by
  induction h with
  | @start x y z R hd hR =>
    refine ⟨hR, fun s hs => absurd (card_le_card hs) ?_⟩
    rw [s.card_taxa]
    have : ({x, y, z} : Finset X).card ≤ 3 := card_le_three
    omega
  | @step l LS R R' O a h ha hR' hsame hleaf hO ih =>
    obtain ⟨-, hRS⟩ := ih
    have hR'S : Agrees R' LS Sstar := fun s hs => (hsame s hs).symm.trans (hRS s hs)
    obtain ⟨hmem, hopt⟩ := greedy_placement hw M hR' ha hO
    have hY : LS ∪ {a} = insert a LS := union_singleton a LS
    obtain ⟨U, hUR, hU⟩ := exists_place_agrees hS hR' ha hR'S
    obtain ⟨U', hU'R, rfl⟩ := mem_image.1 hmem
    have hbin : IsBinaryClusterTree univ (LS ∪ {a}) (place R' U' a) :=
      hY ▸ isBinaryClusterTree_place_insert hR' hU'R ha
    refine ⟨hbin, ?_⟩
    by_contra hnot
    have hlt := hthm1 _ _ _ hbin (hY ▸ hU) hnot
    have hle := hopt _ (mem_image_of_mem _ hUR)
    linarith

/-- A rooted binary tree on all the species agreeing with the binary tree `S*` has unrooted tree
`S*`. -/
theorem search_unroot_eq_of_agrees {R Sstar : Finset (Finset X)}
    (hR : IsBinaryClusterTree univ univ R) (hS : IsBinaryTree Sstar) (h : Agrees R univ Sstar) :
    unroot R = Sstar := by
  have hO : IsUnrootedTree (unroot R) := ⟨_, hR.isHierarchy, rfl⟩
  have hd : ∀ s, Displays (unroot R) s ↔ Displays Sstar s :=
    fun s => displays_unroot_iff.trans (h s (subset_univ _))
  exact Subset.antisymm (subset_of_forall_displays hS.isUnrootedTree hO fun s h => (hd s).1 h)
    (subset_of_forall_displays hO hS.isUnrootedTree fun s h => (hd s).2 h)

/-- CASTER's score of the unrooted tree of a rooted tree is its score on all the species. -/
theorem search_casterScore_unroot {ι : Type*} [Fintype ι] (w : ι → α → α → α → α → ℝ)
    (M : ι → X → α) (H : Finset (Finset X)) :
    casterScore w M (unroot H) = rootedScore w M univ H := by
  simp only [casterScore, rootedScore, search_restrictWeight_univ, quartetSupport_unroot]

/-- **The search on the event of Theorem 1** (the deterministic part of Theorem 2): under the
hypothesis of `search_isGreedyRun_agrees`, every greedy run on all the species builds `S*`, and
the final dynamic program returns `S*`. The greedy trees are all `S*`, so `S*` is in the search
space of Algorithm 2 and its output scores at least as much as `S*` (`alg2_optimal`); if the
output were another tree, Theorem 1 on all the species would make it score less. -/
theorem search_eq_of_thm1 {ι : Type*} [Fintype ι] {w : ι → α → α → α → α → ℝ}
    (hw : ∀ j, IsQuartetSymmetric (w j)) {M : ι → X → α} {Sstar : Finset (Finset X)}
    (hS : IsBinaryTree Sstar)
    (hthm1 : ∀ L R P, IsBinaryClusterTree univ L R → Agrees P L Sstar → ¬ Agrees R L Sstar →
      rootedScore w M L R < rootedScore w M L P)
    {r : ℕ} (hr : 0 < r) (ls : Fin r → List X) :
    (∀ i R, IsGreedyRun w M (ls i) univ R → unroot R = Sstar) ∧
      ∀ T, IsCasterOutput w M ls T → T = Sstar := by
  have hrun : ∀ i R, IsGreedyRun w M (ls i) univ R → unroot R = Sstar := fun i R hR => by
    obtain ⟨hbin, hagr⟩ := search_isGreedyRun_agrees hw hS hthm1 hR
    exact search_unroot_eq_of_agrees hbin hS hagr
  refine ⟨hrun, fun T hT => ?_⟩
  obtain ⟨𝒯, h𝒯, a, O, hO, rfl⟩ := hT
  have h𝒯S : ∀ i, 𝒯 i = Sstar := fun i => by
    obtain ⟨R, hR, he⟩ := h𝒯 i
    rw [he, hrun i R hR]
  obtain ⟨-, hopt⟩ := alg2_optimal hw M 𝒯 hO
  have hle := hopt Sstar hS fun t ht => ⟨⟨0, hr⟩, (h𝒯S _).symm ▸ ht⟩
  obtain ⟨v, hT, -⟩ := hO.spec
  have hH := search_isBinaryClusterTree_join hT.isBinaryClusterTree
  obtain ⟨H₀, hH₀, he₀⟩ := hS.exists_isBinaryClusterTree (𝒞 := univ) (subset_univ _)
  have hag₀ : Agrees H₀ univ Sstar := fun s _ => by rw [← he₀, displays_unroot_iff]
  by_contra hne
  have hlt := hthm1 univ _ H₀ hH hag₀ fun h => hne (search_unroot_eq_of_agrees hH hS h)
  rw [← he₀, search_casterScore_unroot, search_casterScore_unroot] at hle
  linarith

/-- The unrooted tree of a binary species tree is a binary tree. -/
theorem search_isBinaryTree_unroot {σ : SpeciesTree X} (hσ : σ.IsBinary) :
    IsBinaryTree (unroot σ.clusters) :=
  ⟨σ.clusters, σ.isHierarchy, rfl, σ.isBinary_iff_card_childClusters.1 hσ⟩

/-- The weights of CASTER-site's schemes are symmetric. -/
theorem search_isQuartetSymmetric_site {s : SiteScheme} (hs : s.IsCaster) :
    IsQuartetSymmetric s.w := by
  rcases hs with ⟨-, -, he⟩ | ⟨κ, -, -, -, he⟩
  · rw [he]; exact isQuartetSymmetric_jcWeight
  · rw [he]; exact isQuartetSymmetric_f84Weight _

/-- The weights of CASTER-pair's schemes are symmetric. -/
theorem search_isQuartetSymmetric_pair {s : PairScheme} (hs : s.IsCaster) :
    IsQuartetSymmetric s.w := by
  obtain ⟨α, β, γ, δ, ⟨-, -, he⟩ | ⟨-, -, he⟩ | ⟨-, -, he⟩⟩ := hs <;> rw [he] <;>
    exact isQuartetSymmetric_lmWeight _ _

/-- A sum over the four nucleotides, term by term. -/
private theorem search_sum_nucleotide (f : Nucleotide → ℝ) :
    ∑ x, f x = f A + f G + f C + f T := by
  rw [show (univ : Finset Nucleotide) = {A, G, C, T} by ext x; cases x <;> simp]
  simp [add_assoc]

/-- Positive frequencies summing to one are at most one. -/
private theorem search_le_one {π : Nucleotide → ℝ} (hπ : IsPosDistribution π) (x : Nucleotide) :
    0 ≤ π x ∧ π x ≤ 1 :=
  ⟨(hπ.1 x).le, hπ.2 ▸ single_le_sum (fun y _ => (hπ.1 y).le) (mem_univ x)⟩

/-- The weights of CASTER-site's schemes are bounded by `8`. -/
theorem search_abs_siteWeight_le {s : SiteScheme} (hs : s.IsCaster)
    (xa xb xc xd : Nucleotide) : |s.w xa xb xc xd| ≤ 8 := by
  rcases hs with ⟨-, -, he⟩ | ⟨κ, -, hπ, -, he⟩
  · rw [he]
    unfold jcWeight
    split_ifs <;> norm_num
  · rw [he, f84Weight_eq_phi]
    obtain ⟨hA0, hA1⟩ := search_le_one hπ A
    obtain ⟨hG0, hG1⟩ := search_le_one hπ G
    obtain ⟨hC0, hC1⟩ := search_le_one hπ C
    obtain ⟨hT0, hT1⟩ := search_le_one hπ T
    have hR : ∀ x y, |phiR s.π x y| ≤ 2 := fun x y => by
      unfold phiR
      split_ifs
      · rw [abs_le]
        constructor <;> nlinarith [mul_nonneg hA0 hG0, mul_le_mul_of_nonneg_left hG1 hA0]
      · rw [abs_le]; constructor <;> nlinarith
      · simp
    have hY : ∀ x y, |phiY s.π x y| ≤ 2 := fun x y => by
      unfold phiY
      split_ifs
      · rw [abs_le]
        constructor <;> nlinarith [mul_nonneg hC0 hT0, mul_le_mul_of_nonneg_left hT1 hC0]
      · rw [abs_le]; constructor <;> nlinarith
      · simp
    calc |phiR s.π xa xb * phiY s.π xc xd + phiY s.π xa xb * phiR s.π xc xd|
        ≤ |phiR s.π xa xb| * |phiY s.π xc xd| + |phiY s.π xa xb| * |phiR s.π xc xd| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ 2 * 2 + 2 * 2 := by
          gcongr
          · exact hR _ _
          · exact hY _ _
          · exact hY _ _
          · exact hR _ _
      _ = 8 := by norm_num

/-- The weights of CASTER-pair (fig. S2) are bounded by `10` when `0 ≤ p ≤ 1`. -/
private theorem search_abs_lmWeight_le {β : Type*} (κ : β → Bool) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (xa xb xc xd : β × β) : |lmWeight κ p xa xb xc xd| ≤ 10 := by
  unfold lmWeight differFst differSnd
  split_ifs <;> rw [abs_le] <;> constructor <;> nlinarith

/-- The product of the frequencies of two complementary pairs of bases is in `[0, 1]`. -/
private theorem search_mul_mem {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : a + b + c + d = 1) : 0 ≤ (a + b) * (c + d) ∧ (a + b) * (c + d) ≤ 1 := by
  constructor <;> nlinarith

/-- The weights of CASTER-pair's schemes are bounded by `10`. -/
theorem search_abs_pairWeight_le {s : PairScheme} (hs : s.IsCaster)
    (xa xb xc xd : Nucleotide × Nucleotide) : |s.w xa xb xc xd| ≤ 10 := by
  obtain ⟨α, β, γ, δ, ⟨⟨hπ, -⟩, -, he⟩ | ⟨⟨hπ, -⟩, -, he⟩ | ⟨⟨hπ, -⟩, -, he⟩⟩ := hs
  · rw [he]
    have hs := hπ.2
    rw [search_sum_nucleotide] at hs
    obtain ⟨h0, h1⟩ := search_mul_mem (hπ.1 A).le (hπ.1 G).le (hπ.1 C).le (hπ.1 T).le
      (by linarith)
    exact search_abs_lmWeight_le _ h0 h1 _ _ _ _
  · rw [he]
    have hs := hπ.2
    rw [search_sum_nucleotide] at hs
    have h0 := hπ.1
    simp only [Function.comp, swapGT] at hs h0
    obtain ⟨h0', h1'⟩ := search_mul_mem (h0 A).le (h0 G).le (h0 C).le (h0 T).le (by linarith)
    exact search_abs_lmWeight_le _ h0' h1' _ _ _ _
  · rw [he]
    have hs := hπ.2
    rw [search_sum_nucleotide] at hs
    have h0 := hπ.1
    simp only [Function.comp, swapGC] at hs h0
    obtain ⟨h0', h1'⟩ := search_mul_mem (h0 A).le (h0 G).le (h0 C).le (h0 T).le (by linarith)
    exact search_abs_lmWeight_le _ h0' h1' _ _ _ _

/-- **Theorem 1 on every set of species** (`thm1`, `consistent_of_quartetGaps`). Let the units
of data be independent with law `μ`, unit `e` weighting the quartet tree `q` by `w e q`,
measurable in `e` and bounded, and let every quartet tree of the binary tree `S*` have a larger
expected weight than each of its alternatives. Then the probability that, after `k` units, on
every set `L` of species, every rooted binary tree on `L` that does not agree with `S*` on `L`
scores less than the trees agreeing with it tends to one. On each nonempty `L`, Theorem 1 applies
to `S*` restricted to `L` (`search_exists_agrees`); its events are measurable
(`search_measurableSet_thm1Event`), and there are finitely many sets of species
(`search_tendsto_measure_biInter`). -/
theorem search_tendsto_thm1 {E : Type*} [MeasurableSpace E] {μ : Measure E}
    [IsProbabilityMeasure μ] {w : E → QuartetTree X → ℝ} (hw : ∀ q, Measurable fun e => w e q)
    {C : ℝ} (hC : ∀ e q, |w e q| ≤ C) {Sstar : Finset (Finset X)} (hS : IsBinaryTree Sstar)
    (hgap : ∀ q, Displays Sstar q → ∀ r ∈ q.alternatives, ∫ e, w e r ∂μ < ∫ e, w e q ∂μ) :
    Tendsto (fun k => Measure.infinitePi (fun _ : ℕ => μ)
      {g | ∀ L R P, IsBinaryClusterTree univ L R → Agrees P L Sstar → ¬ Agrees R L Sstar →
        ∑ i ∈ range k, quartetSupport (restrictWeight L (w (g i))) R <
          ∑ i ∈ range k, quartetSupport (restrictWeight L (w (g i))) P}) atTop (𝓝 1) := by
  have hex : ∀ L : Finset X, ∃ S, L.Nonempty →
      IsBinaryClusterTree univ L S ∧ Agrees S L Sstar := by
    intro L
    by_cases hL : L.Nonempty
    · obtain ⟨S, h⟩ := search_exists_agrees hS hL
      exact ⟨S, fun _ => h⟩
    · exact ⟨∅, fun h => absurd h hL⟩
  choose S hSL using hex
  set A : Finset X → ℕ → Set (ℕ → E) := fun L k => {g | ∀ R, IsBinaryClusterTree univ L R →
      (∃ q : QuartetTree X, q.taxa ⊆ L ∧ (Displays R q ↔ ¬ Displays (S L) q)) →
      ∑ i ∈ range k, quartetSupport (restrictWeight L (w (g i))) R <
        ∑ i ∈ range k, quartetSupport (restrictWeight L (w (g i))) (S L)} with hA
  have hI := search_tendsto_measure_biInter (P := Measure.infinitePi fun _ : ℕ => μ)
    (univ.filter fun L : Finset X => L.Nonempty) (A := A)
    (fun L _ k => search_measurableSet_thm1Event hw L (S L) k)
    fun L hL => consistent_of_quartetGaps hw hC (hSL L (mem_filter.1 hL).2).1
      fun q hq hD r hr => hgap q (((hSL L (mem_filter.1 hL).2).2 q hq).1 hD) r hr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hI tendsto_const_nhds
    (fun k => measure_mono fun g hg => ?_) fun k => prob_le_one
  intro L R P hR hP hn
  have hL : L.Nonempty := hR.nonempty _ hR.self_mem
  obtain ⟨-, hSa⟩ := hSL L hL
  have hg' : g ∈ A L k := Set.mem_iInter₂.1 hg L (mem_filter.2 ⟨mem_univ _, hL⟩)
  simp only [Agrees, not_forall] at hn
  obtain ⟨q, hq, hnq⟩ := hn
  have hlt := hg' R hR ⟨q, hq, by rw [hSa q hq]; tauto⟩
  have heq : ∀ i ∈ range k, quartetSupport (restrictWeight L (w (g i))) (S L) =
      quartetSupport (restrictWeight L (w (g i))) P := fun i _ =>
    quartetSupport_restrictWeight_congr fun s hs => (hSa s hs).trans (hP s hs).symm
  rwa [sum_congr rfl heq] at hlt

omit [Fintype X] in
/-- The score of a rooted tree after the first `k` genes, over `Fin k`, as a sum over
`range k`. -/
private theorem search_rootedScore_fin {β : Type*} [Fintype X] (W : β → α → α → α → α → ℝ)
    (m : β → X → α) (g : ℕ → β) (k : ℕ) (L : Finset X) (R : Finset (Finset X)) :
    rootedScore (fun j : Fin k => W (g j)) (fun j => m (g j)) L R =
      ∑ i ∈ range k,
        quartetSupport (restrictWeight L fun q => quartetWeight (W (g i)) q (m (g i))) R :=
  Fin.sum_univ_eq_sum_range
    (fun i => quartetSupport (restrictWeight L fun q => quartetWeight (W (g i)) q (m (g i))) R) k

/-- **Theorem 2** (`thm2`, `main:greedy-infinite`), for CASTER-site. Under the model of Theorem 1,
for every finite family of orders of the species, with probability tending to one as the number
of genes grows, every tree that Algorithm 1 can build in one of these orders is the species tree,
and so is every tree that the search returns. The proof is the induction of the paper: Theorem 1
(`consistent_of_quartetGaps`) on the species of each step, with premise 3 (`premise3_site`), holds
on all of them at once with probability tending to one (`search_tendsto_thm1`), and on that event
each step and the final dynamic program return the species tree (`search_eq_of_thm1`). -/
theorem theorem2_site {σ : SpeciesTree X} (hσ : σ.IsBinary)
    {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} {ρ : Ω' → MSCRateField X}
    {s : Ω' → SiteScheme} (hρ : IsRateLaw ν ρ) (hs : IsSiteSchemeLaw s)
    {r : ℕ} (hr : 0 < r) (ls : Fin r → List X) :
    Tendsto (fun k => Measure.infinitePi (fun _ : ℕ => siteGeneLaw σ ν ρ s)
        {g | (∀ i R, IsGreedyRun (fun j : Fin k => (s (g j).1.2).w) (fun j => (g j).2) (ls i)
              univ R → unroot R = unroot σ.clusters) ∧
            ∀ T, IsCasterOutput (fun j : Fin k => (s (g j).1.2).w) (fun j => (g j).2) ls T →
              T = unroot σ.clusters}) atTop (𝓝 1) := by
  have := isProbabilityMeasure_siteGeneLaw (σ := σ) hρ hs
  have hm : ∀ q, Measurable fun e : (MSCSources X × Ω') × (X → Nucleotide) =>
      quartetWeight (s e.1.2).w q e.2 := fun q =>
    search_measurable_quartetWeight (w := fun ω => (s ω).w) hs.measurable_w q
  have hb : ∀ (e : (MSCSources X × Ω') × (X → Nucleotide)) q,
      |quartetWeight (s e.1.2).w q e.2| ≤ Fintype.card (X × X × X × X) * 8 := fun e q =>
    search_abs_quartetWeight_le (by norm_num) (search_abs_siteWeight_le (hs.caster _)) q e.2
  have hS := search_isBinaryTree_unroot hσ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (search_tendsto_thm1 hm hb hS fun q hq r hr => premise3_site hσ hρ hs hq hr)
    tendsto_const_nhds (fun k => measure_mono fun g hg => ?_) fun k => prob_le_one
  refine search_eq_of_thm1 (fun j => search_isQuartetSymmetric_site (hs.caster _)) hS
    (fun L R P hR hP hn => ?_) hr ls
  have h := hg L R P hR hP hn
  have e1 := search_rootedScore_fin
    (fun e : (MSCSources X × Ω') × (X → Nucleotide) => (s e.1.2).w) (fun e => e.2) g k L R
  have e2 := search_rootedScore_fin
    (fun e : (MSCSources X × Ω') × (X → Nucleotide) => (s e.1.2).w) (fun e => e.2) g k L P
  rw [e1, e2]
  exact h

/-- **Theorem 2** (`thm2`), for CASTER-pair, with premise 3 for pairs of sites
(`premise3_pair`). -/
theorem theorem2_pair {σ : SpeciesTree X} (hσ : σ.IsBinary)
    {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} {ρ : Ω' → MSCRateField X}
    {s : Ω' → PairScheme} (hρ : IsRateLaw ν ρ) (hs : IsPairSchemeLaw s)
    {r : ℕ} (hr : 0 < r) (ls : Fin r → List X) :
    Tendsto (fun k => Measure.infinitePi (fun _ : ℕ => pairGeneLaw σ ν ρ s)
        {g | (∀ i R, IsGreedyRun (fun j : Fin k => (s (g j).1.2).w) (fun j => (g j).2) (ls i)
              univ R → unroot R = unroot σ.clusters) ∧
            ∀ T, IsCasterOutput (fun j : Fin k => (s (g j).1.2).w) (fun j => (g j).2) ls T →
              T = unroot σ.clusters}) atTop (𝓝 1) := by
  have := isProbabilityMeasure_pairGeneLaw (σ := σ) hρ hs
  have hm : ∀ q, Measurable fun e : (MSCSources X × Ω') × (X → Nucleotide × Nucleotide) =>
      quartetWeight (s e.1.2).w q e.2 := fun q =>
    search_measurable_quartetWeight (w := fun ω => (s ω).w) hs.measurable_w q
  have hb : ∀ (e : (MSCSources X × Ω') × (X → Nucleotide × Nucleotide)) q,
      |quartetWeight (s e.1.2).w q e.2| ≤ Fintype.card (X × X × X × X) * 10 := fun e q =>
    search_abs_quartetWeight_le (by norm_num) (search_abs_pairWeight_le (hs.caster _)) q e.2
  have hS := search_isBinaryTree_unroot hσ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (search_tendsto_thm1 hm hb hS fun q hq r hr => premise3_pair hσ hρ hs hq hr)
    tendsto_const_nhds (fun k => measure_mono fun g hg => ?_) fun k => prob_le_one
  refine search_eq_of_thm1 (fun j => search_isQuartetSymmetric_pair (hs.caster _)) hS
    (fun L R P hR hP hn => ?_) hr ls
  have h := hg L R P hR hP hn
  have e1 := search_rootedScore_fin (fun e : (MSCSources X × Ω') × (X → Nucleotide × Nucleotide) =>
    (s e.1.2).w) (fun e => e.2) g k L R
  have e2 := search_rootedScore_fin (fun e : (MSCSources X × Ω') × (X → Nucleotide × Nucleotide) =>
    (s e.1.2).w) (fun e => e.2) g k L P
  rw [e1, e2]
  exact h

end Caster
