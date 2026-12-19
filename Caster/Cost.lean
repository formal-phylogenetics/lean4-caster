module

public import Caster.Search
public import Phylogenetics.Tree.GeneTree.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Running time and memory of CASTER's search (the cost model)

Zhang, Nielsen, Mirarab (2025), main text p. 2 and p. 8, supplementary p. S6 and p. S10-S11: "For
a fixed tree with `n` leaves, computing Eq. 1 would take `Θ(n⁴)` time if we naively iterate through
all quartets"; "The time complexity of Algorithm 1 is `O(n² k)` and memory consumption is linear";
"In Algorithm 1, we compute the total weights for all tripartitions in `O(nk)` time using a
post-order traversal"; "It requires memory allocation for storing the matrix `Σ_u` in each layer of
the recursion, which can lead to a stack of size `O(k log n)`. To reduce the memory consumption, we
avoid saving `Σ_u` and `Σ_v` onto the stack; instead, we swap the order of lines 18 and 19, and
recompute `Σ_v` by simply re-counting site patterns. Thus, we reduce the memory to `O(k)` at the
cost of slightly increasing the time complexity to `O(n² k log n)`."

## The cost model

`WeightRecursion` (Algorithm 1, lines 11-24) runs on the current tree rerooted at a leaf, a rooted
binary tree (`Phylogenetics.GeneTree`); line 17 takes `u`, `v` "the children of `w` with higher and
lower subtree height" (`heightOrder`, `heightFirst`; ties to the first child). The counters `Σ` are
`k × 4` matrices (`k` sites or pairs); every operation on them (forming `1_w`, adding or subtracting
two, evaluating the weight of a tripartition from three of them by eq. S8-S10) costs one unit per
site. `wrEntries` are the tripartitions that the recursion records, `wrCost` its operations,
`wrHeld` the number of counter matrices that the stack holds at once (`Σ_u` while the recursion
visits `v`), and `lowMemCost` the operations of the variant that recomputes `Σ_v` by recounting the
`|L_v|` leaves of `v`. The dynamic program of line 9 is charged one unit per table entry
(`Wastral.dpCost`).

`sizeFirst` takes the children by number of leaves instead; `wrHeldBy`, `lowMemCostBy` are the same
counts for any rule of ordering the children.

## The claims

* `naive_score_cost` (`main:complexity`, naive): evaluating Eq. 1 by iterating through the quartets
  takes `C(n, 4) k` weight evaluations, `Θ(n⁴ k)`.
* `wrEntries_eq` (`supp:alg1`): the recursion records exactly the tripartitions of every placement
  (`Wastral.placeEntries`).
* `wrCost_le` (`supp:alg1`): one placement takes `O(nk)` operations; `greedyCost_le`
  (`main:complexity`): Algorithm 1 takes `O(n² k)`.
* `wrHeld_not_log` (`supp:stack`): the stack is not `O(log n)` matrices: with the height order of
  line 17, the trees `stackTree m` with about `m²` leaves make it hold `m` at once;
  `wrHeld_le_sqrt`: at most `√(2n)` always.
* `lowMemCost_not_nlogn` (`supp:lowmem`): the variant's recounting is not `O(nk log n)` per
  placement: on the same trees it is of order `n^{3/2} k`, so that the bound `O(n² k log n)` for
  Algorithm 1 does not follow from a bound per placement; `lowMemCost_le`: `O(n^{3/2} k)` always.
* `sizeOrder_held_le`: with the children ordered by size, the stack holds at most `log₂ n + 1`
  matrices and the variant takes `O(nk log n)` per placement, the bounds that the paper states.
-/

@[expose] public noncomputable section

open Finset Phylogenetics Wastral
open PhyloAstral (place placements mem_place)
open scoped Classical

namespace Caster

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### Trees -/

/-- The height of a rooted binary tree: `0` for a leaf. -/
def treeHeight' : GeneTree X → ℕ
  | .leaf _ => 0
  | .node t₁ t₂ => max (treeHeight' t₁) (treeHeight' t₂) + 1

/-- The number of leaves. -/
def numLeaves : GeneTree X → ℕ
  | .leaf _ => 1
  | .node t₁ t₂ => numLeaves t₁ + numLeaves t₂

/-- Line 17 of Algorithm 1: the children with the higher and the lower subtree height, the first
child when they tie. -/
def heightOrder (t₁ t₂ : GeneTree X) : GeneTree X × GeneTree X :=
  if treeHeight' t₂ ≤ treeHeight' t₁ then (t₁, t₂) else (t₂, t₁)

/-! ### `WeightRecursion` -/

/-- The tripartitions that `WeightRecursion` records on the subtree `t` when placing `a` on a tree
on the species `L`: lines 13 and 20-23. -/
def wrEntries (L : Finset X) (a : X) : GeneTree X → Finset (Tripartition X)
  | .leaf x => {({x}, {a}, L \ {x})}
  | .node t₁ t₂ =>
    let u := (heightOrder t₁ t₂).1
    let v := (heightOrder t₁ t₂).2
    let Lw := (GeneTree.node t₁ t₂).leafSet
    wrEntries L a t₁ ∪ wrEntries L a t₂ ∪
      {(Lw, {a}, L \ Lw), (u.leafSet ∪ {a}, v.leafSet, L \ Lw),
        (u.leafSet, v.leafSet ∪ {a}, L \ Lw), (u.leafSet, v.leafSet, {a} ∪ (L \ Lw))}

/-- The operations of `WeightRecursion` on the subtree `t`, `k` sites: at a leaf, forming `1_w`,
`Σ - 1_w` and one weight (`3k`); at a node, forming `Σ_u + Σ_v`, `Σ - (Σ_u + Σ_v)`, `Σ_u + 1_a`,
`Σ_v + 1_a`, `1_a + Σ - (Σ_u + Σ_v)` and four weights (`9k`). -/
def wrCost (k : ℕ) : GeneTree X → ℕ
  | .leaf _ => 3 * k
  | .node t₁ t₂ => 9 * k + wrCost k t₁ + wrCost k t₂

/-- The number of counter matrices that the stack of `WeightRecursion` holds at once on the
subtree `t`, for a rule `first` of ordering the children (`first t₁ t₂`: visit `t₁` first): the
recursion visits the first child, then holds its matrix while it visits the second. -/
def wrHeldBy (first : GeneTree X → GeneTree X → Bool) : GeneTree X → ℕ
  | .leaf _ => 0
  | .node t₁ t₂ =>
    if first t₁ t₂ then max (wrHeldBy first t₁) (1 + wrHeldBy first t₂)
    else max (wrHeldBy first t₂) (1 + wrHeldBy first t₁)

/-- The operations of the memory-saving variant on `t`, `k` sites: as `wrCost`, plus the recount of
`Σ_v`, `|L_v| k`, at every node, `v` the child visited second. -/
def lowMemCostBy (first : GeneTree X → GeneTree X → Bool) (k : ℕ) : GeneTree X → ℕ
  | .leaf _ => 3 * k
  | .node t₁ t₂ =>
    9 * k + (if first t₁ t₂ then numLeaves t₂ else numLeaves t₁) * k +
      lowMemCostBy first k t₁ + lowMemCostBy first k t₂

/-- Line 17: visit first the child with the higher subtree height (the first child on a tie). -/
def heightFirst (t₁ t₂ : GeneTree X) : Bool := decide (treeHeight' t₂ ≤ treeHeight' t₁)

/-- Visit first the child with more leaves (the first child on a tie). -/
def sizeFirst (t₁ t₂ : GeneTree X) : Bool := decide (numLeaves t₂ ≤ numLeaves t₁)

/-- The stack of Algorithm 1, with the height order of line 17. -/
def wrHeld : GeneTree X → ℕ := wrHeldBy heightFirst

/-- The memory-saving variant with the height order of line 17. -/
def lowMemCost (k : ℕ) : GeneTree X → ℕ := lowMemCostBy heightFirst k

/-! ### The claims -/

/-- **The naive evaluation of Eq. 1** (`main:complexity`): iterating through the quartets of a tree
on `n ≥ 3` species and the `k` columns evaluates `C(n, 4) k` weights, which is `Θ(n⁴ k)`: between
`(n - 3)⁴ k / 24` and `n⁴ k / 24`. -/
theorem naive_score_cost (n k : ℕ) (hn : 3 ≤ n) :
    ((n - 3) ^ 4 * k : ℝ) / 24 ≤ ((n.choose 4) * k : ℕ) ∧
      ((n.choose 4 * k : ℕ) : ℝ) ≤ (n ^ 4 * k : ℝ) / 24 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have h24 : (m + 3).choose 4 * 24 = (m + 3) * (m + 2) * (m + 1) * m := by
    have h := Nat.descFactorial_eq_factorial_mul_choose (m + 3) 4
    simp only [Nat.descFactorial, Nat.factorial] at h
    rw [show m + 3 - 3 = m by omega, show m + 3 - 2 = m + 1 by omega,
      show m + 3 - 1 = m + 2 by omega, show m + 3 - 0 = m + 3 by omega] at h
    linarith
  have hc : ((m + 3).choose 4 : ℝ) = (m + 3) * (m + 2) * (m + 1) * m / 24 := by
    rw [eq_div_iff (by norm_num)]
    exact_mod_cast h24
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  push_cast
  rw [hc]
  constructor
  · have : ((m : ℝ) + 3 - 3) ^ 4 ≤ (m + 3) * (m + 2) * (m + 1) * m := by
      rw [add_sub_cancel_right]
      have h1 : (m : ℝ) ^ 3 ≤ (m + 3) * (m + 2) * (m + 1) := by nlinarith [pow_two_nonneg (m : ℝ)]
      nlinarith
    have := mul_le_mul_of_nonneg_right this hk
    linarith
  · have : (m + 3) * (m + 2) * (m + 1) * (m : ℝ) ≤ (m + 3) ^ 4 := by
      have h1 : (m + 2) * (m + 1) * (m : ℝ) ≤ (m + 3) ^ 3 := by nlinarith [pow_two_nonneg (m : ℝ)]
      nlinarith
    have := mul_le_mul_of_nonneg_right this hk
    linarith

/-- The three parts of a tripartition, unordered. -/
def tripSet (t : Tripartition X) : Finset (Finset X) := {t.1, t.2.1, t.2.2}

/-- The tripartitions of the internal nodes of the rooted tree `P` on the species `L'`, unordered:
at each cluster `U ≠ L'` with at least two species, its children and `L' - U` (the root, of degree
two in the unrooted tree, has none). -/
def nodeTrips (P : Finset (Finset X)) (L' : Finset X) : Finset (Finset (Finset X)) :=
  (P.filter fun U => 2 ≤ U.card ∧ U ≠ L').image fun U => insert (L' \ U) (childClusters P U)

/-! ### The tripartitions of `WeightRecursion` and of the placements -/

/-- The tripartitions that `WeightRecursion` records at an internal node with the subtrees `t₁` and
`t₂` (lines 20-23). -/
private def cost_nodeEntries (L : Finset X) (a : X) (t₁ t₂ : GeneTree X) :
    Finset (Tripartition X) :=
  let u := (heightOrder t₁ t₂).1
  let v := (heightOrder t₁ t₂).2
  let Lw := (GeneTree.node t₁ t₂).leafSet
  {(Lw, {a}, L \ Lw), (u.leafSet ∪ {a}, v.leafSet, L \ Lw), (u.leafSet, v.leafSet ∪ {a}, L \ Lw),
    (u.leafSet, v.leafSet, {a} ∪ (L \ Lw))}

omit [Fintype X] in
/-- The tripartitions that `WeightRecursion` records: that of line 13 at each leaf, those of lines
20-23 at each internal node. -/
private theorem cost_mem_wrEntries {L : Finset X} {a : X} {t : GeneTree X} {e : Tripartition X} :
    e ∈ wrEntries L a t ↔ (∃ y ∈ t.leaves, e = ({y}, {a}, L \ {y})) ∨
      ∃ t₁ t₂, (t₁, t₂) ∈ t.internalNodes ∧ e ∈ cost_nodeEntries L a t₁ t₂ := by
  induction t with
  | leaf z => simp [wrEntries, GeneTree.leaves, GeneTree.internalNodes]
  | node t₁ t₂ ih₁ ih₂ =>
    have hw : wrEntries L a (.node t₁ t₂) =
        wrEntries L a t₁ ∪ wrEntries L a t₂ ∪ cost_nodeEntries L a t₁ t₂ := by
      simp only [wrEntries, cost_nodeEntries]
    rw [hw, mem_union, mem_union, ih₁, ih₂]
    simp only [GeneTree.leaves, GeneTree.internalNodes, List.mem_append, List.mem_singleton,
      Prod.mk.injEq]
    constructor
    · rintro (((⟨y, hy, rfl⟩ | ⟨s₁, s₂, hs, he⟩) | (⟨y, hy, rfl⟩ | ⟨s₁, s₂, hs, he⟩)) | he)
      · exact Or.inl ⟨y, Or.inl hy, rfl⟩
      · exact Or.inr ⟨s₁, s₂, Or.inl (Or.inl hs), he⟩
      · exact Or.inl ⟨y, Or.inr hy, rfl⟩
      · exact Or.inr ⟨s₁, s₂, Or.inl (Or.inr hs), he⟩
      · exact Or.inr ⟨t₁, t₂, Or.inr ⟨rfl, rfl⟩, he⟩
    · rintro (⟨y, hy | hy, rfl⟩ | ⟨s₁, s₂, (hs | hs) | ⟨rfl, rfl⟩, he⟩)
      · exact Or.inl (Or.inl (Or.inl ⟨y, hy, rfl⟩))
      · exact Or.inl (Or.inr (Or.inl ⟨y, hy, rfl⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨s₁, s₂, hs, he⟩))
      · exact Or.inl (Or.inr (Or.inr ⟨s₁, s₂, hs, he⟩))
      · exact Or.inr he

omit [Fintype X] [DecidableEq X] in
/-- Line 17 takes the children in one order or the other. -/
private theorem cost_heightOrder_cases (t₁ t₂ : GeneTree X) :
    heightOrder t₁ t₂ = (t₁, t₂) ∨ heightOrder t₁ t₂ = (t₂, t₁) := by
  unfold heightOrder
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- `B` and `D` are the clusters of the two children of a node of `t`: every cluster of `t` strictly
inside `B ∪ D` lies in `B` or in `D`. -/
private def cost_IsCP (t : GeneTree X) (B D : Finset X) : Prop :=
  B ∈ t.clusters ∧ D ∈ t.clusters ∧ Disjoint B D ∧ B ∪ D ∈ t.clusters ∧
    ∀ W ∈ t.clusters, W ⊂ B ∪ D → W ⊆ B ∨ W ⊆ D

omit [Fintype X] in
/-- The two children in the other order. -/
private theorem cost_IsCP_symm {t : GeneTree X} {B D : Finset X} (h : cost_IsCP t B D) :
    cost_IsCP t D B := by
  obtain ⟨hB, hD, hBD, hU, hs⟩ := h
  refine ⟨hD, hB, hBD.symm, by rw [union_comm]; exact hU, fun W hW hWs => ?_⟩
  rw [union_comm] at hWs
  exact (hs W hW hWs).symm

omit [Fintype X] in
/-- The subtrees below an internal node of a tree with distinct leaf labels give the clusters of
the two children of a node. -/
private theorem cost_isCP_of_mem {t : GeneTree X} (hnd : t.leaves.Nodup) {t₁ t₂ : GeneTree X}
    (hn : (t₁, t₂) ∈ t.internalNodes) : cost_IsCP t t₁.leafSet t₂.leafSet := by
  have h := GeneTreeClusters.isChildPair_of_mem_internalNodes
    (G := ⟨t, fun _ => 0, fun _ => 0⟩) hnd hn
  refine ⟨(mem_erase.1 h.left_mem).2, (mem_erase.1 h.right_mem).2, h.disjoint, h.union_mem,
    fun W hW hWs => ?_⟩
  rcases h.split W hW with h1 | h1 | h1 | h1
  · exact Or.inl h1
  · exact Or.inr h1
  · exact absurd h1 (not_subset_of_ssubset hWs)
  · obtain ⟨y, hy⟩ := Phylogenetics.GeneTree.nonempty_of_mem_clusters hW
    exact absurd (subset_of_ssubset hWs hy) (disjoint_left.1 h1 hy)

omit [Fintype X] in
/-- A cluster of a tree is that of a leaf or that of an internal node. -/
private theorem cost_cluster_cases {t : GeneTree X} {W : Finset X} (hW : W ∈ t.clusters) :
    (∃ y ∈ t.leaves, W = {y}) ∨
      ∃ t₁ t₂, (t₁, t₂) ∈ t.internalNodes ∧ W = t₁.leafSet ∪ t₂.leafSet := by
  induction t with
  | leaf z =>
    rw [GeneTree.clusters, mem_singleton] at hW
    exact Or.inl ⟨z, by simp [GeneTree.leaves], hW⟩
  | node t₁ t₂ ih₁ ih₂ =>
    rw [GeneTree.clusters, mem_insert, mem_union] at hW
    simp only [GeneTree.leaves, GeneTree.internalNodes, List.mem_append, List.mem_singleton]
    rcases hW with rfl | hW | hW
    · exact Or.inr ⟨t₁, t₂, Or.inr rfl, rfl⟩
    · rcases ih₁ hW with ⟨y, hy, rfl⟩ | ⟨s₁, s₂, hs, rfl⟩
      · exact Or.inl ⟨y, Or.inl hy, rfl⟩
      · exact Or.inr ⟨s₁, s₂, Or.inl (Or.inl hs), rfl⟩
    · rcases ih₂ hW with ⟨y, hy, rfl⟩ | ⟨s₁, s₂, hs, rfl⟩
      · exact Or.inl ⟨y, Or.inr hy, rfl⟩
      · exact Or.inr ⟨s₁, s₂, Or.inl (Or.inr hs), rfl⟩

/-- The children of `B ∪ D` in a family of clusters containing the disjoint nonempty clusters `B`,
`D`, when every cluster strictly inside `B ∪ D` lies in `B` or in `D`. -/
private theorem cost_childClusters_eq {H : Finset (Finset X)} {B D : Finset X} (hB : B ∈ H)
    (hD : D ∈ H) (hBn : B.Nonempty) (hDn : D.Nonempty) (hBD : Disjoint B D)
    (hs : ∀ E ∈ H, E ⊂ B ∪ D → E ⊆ B ∨ E ⊆ D) : childClusters H (B ∪ D) = {B, D} := by
  have hBs : B ⊂ B ∪ D := by
    obtain ⟨d, hd⟩ := hDn
    exact (ssubset_iff_of_subset subset_union_left).2
      ⟨d, mem_union_right _ hd, fun h => disjoint_left.1 hBD h hd⟩
  have hDs : D ⊂ B ∪ D := by
    obtain ⟨b, hb⟩ := hBn
    exact (ssubset_iff_of_subset subset_union_right).2
      ⟨b, mem_union_left _ hb, fun h => disjoint_left.1 hBD hb h⟩
  ext E
  simp only [childClusters, mem_filter, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hE, hEs, hmax⟩
    rcases hs E hE hEs with h | h
    · by_contra hne
      exact hmax B hB (ssubset_of_subset_of_ne h fun e => hne (Or.inl e)) hBs
    · by_contra hne
      exact hmax D hD (ssubset_of_subset_of_ne h fun e => hne (Or.inr e)) hDs
  · rintro (rfl | rfl)
    · refine ⟨hB, hBs, fun F hF hEF hFs => ?_⟩
      rcases hs F hF hFs with h | h
      · exact not_subset_of_ssubset hEF h
      · obtain ⟨b, hb⟩ := hBn
        exact disjoint_left.1 hBD hb (h (subset_of_ssubset hEF hb))
    · refine ⟨hD, hDs, fun F hF hEF hFs => ?_⟩
      rcases hs F hF hFs with h | h
      · obtain ⟨d, hd⟩ := hDn
        exact disjoint_left.1 hBD (h (subset_of_ssubset hEF hd)) hd
      · exact not_subset_of_ssubset hEF h

/-- In the tree with `a` placed above `U`, the new node `U ∪ {a}` has the children `U` and
`{a}`. -/
private theorem cost_children_new {R : Finset (Finset X)} {U : Finset X} {a : X}
    (hUn : U.Nonempty) (haU : a ∉ U) (hR : ∀ W ∈ R, a ∉ W) :
    childClusters (place R U a) (insert a U) = {U, {a}} := by
  rw [← union_singleton]
  refine cost_childClusters_eq (mem_place.2 (Or.inr (Or.inl rfl))) (mem_place.2 (Or.inl rfl))
    hUn (singleton_nonempty a) (disjoint_singleton_right.2 haU) fun E hE hEs => ?_
  rcases mem_place.1 hE with rfl | rfl | ⟨W, hW, rfl⟩
  · exact Or.inr subset_rfl
  · exact Or.inl subset_rfl
  · split_ifs at hEs ⊢ with hUW
    · refine absurd (fun z hz => ?_) (not_subset_of_ssubset hEs)
      rw [mem_union, mem_singleton] at hz
      rcases hz with hz | rfl
      · exact mem_insert_of_mem (hUW hz)
      · exact mem_insert_self _ _
    · refine Or.inl fun z hz => ?_
      have := subset_of_ssubset hEs hz
      rw [mem_union, mem_singleton] at this
      rcases this with h | rfl
      · exact h
      · exact absurd hz (hR W hW)

/-- In the tree with `a` placed above `U`, a node `B ∪ D` of `R` that is not above `U` keeps its
children `B` and `D`. -/
private theorem cost_children_old {R : Finset (Finset X)} {U B D : Finset X} {a : X}
    (hB : B ∈ R) (hD : D ∈ R) (hBn : B.Nonempty) (hDn : D.Nonempty) (hBD : Disjoint B D)
    (haBD : a ∉ B ∪ D) (hs : ∀ W ∈ R, W ⊂ B ∪ D → W ⊆ B ∨ W ⊆ D) (hUs : ¬ U ⊂ B ∪ D)
    (hUB : ¬ U ⊆ B) (hUD : ¬ U ⊆ D) :
    childClusters (place R U a) (B ∪ D) = {B, D} := by
  refine cost_childClusters_eq (mem_place.2 (Or.inr (Or.inr ⟨B, hB, ite_eq_right hUB⟩)))
    (mem_place.2 (Or.inr (Or.inr ⟨D, hD, ite_eq_right hUD⟩))) hBn hDn hBD fun E hE hEs => ?_
  rcases mem_place.1 hE with rfl | rfl | ⟨W, hW, rfl⟩
  · exact absurd (subset_of_ssubset hEs (mem_singleton_self a)) haBD
  · exact absurd hEs hUs
  · split_ifs at hEs ⊢ with hUW
    · exact absurd (subset_of_ssubset hEs (mem_insert_self a W)) haBD
    · exact hs W hW hEs

/-- In the tree with `a` placed above a node `U` under the child `B` of the node `B ∪ D` of `R`, the
node `B ∪ D ∪ {a}` has the children `B ∪ {a}` and `D`. -/
private theorem cost_children_touched {R : Finset (Finset X)} {U B D : Finset X} {a : X}
    (hB : B ∈ R) (hD : D ∈ R) (hDn : D.Nonempty) (hUn : U.Nonempty) (hBD : Disjoint B D)
    (haBD : a ∉ B ∪ D) (hR : ∀ W ∈ R, a ∉ W) (hs : ∀ W ∈ R, W ⊂ B ∪ D → W ⊆ B ∨ W ⊆ D)
    (hUB : U ⊆ B) :
    childClusters (place R U a) (insert a (B ∪ D)) = {insert a B, D} := by
  have hUD : ¬ U ⊆ D := by
    obtain ⟨z, hz⟩ := hUn
    exact fun h => disjoint_left.1 hBD (hUB hz) (h hz)
  have haD : a ∉ D := fun h => haBD (mem_union_right _ h)
  rw [← insert_union]
  refine cost_childClusters_eq (mem_place.2 (Or.inr (Or.inr ⟨B, hB, ite_eq_left hUB⟩)))
    (mem_place.2 (Or.inr (Or.inr ⟨D, hD, ite_eq_right hUD⟩))) (insert_nonempty a B) hDn
    (disjoint_insert_left.2 ⟨haD, hBD⟩) fun E hE hEs => ?_
  rcases mem_place.1 hE with rfl | rfl | ⟨W, hW, rfl⟩
  · exact Or.inl (singleton_subset_iff.2 (mem_insert_self a B))
  · exact Or.inl (hUB.trans (subset_insert a B))
  · have hWBD : W ⊆ B ∪ D := fun z hz => by
      have hzE : z ∈ (if U ⊆ W then insert a W else W) := by
        split_ifs
        · exact mem_insert_of_mem hz
        · exact hz
      have := subset_of_ssubset hEs hzE
      rw [insert_union, mem_insert] at this
      rcases this with rfl | h
      · exact absurd hz (hR W hW)
      · exact h
    split_ifs at hEs ⊢ with hUW
    · have hWs : W ⊂ B ∪ D := ssubset_of_subset_of_ne hWBD fun e => by
        rw [e, insert_union] at hEs
        exact (ssubset_irrefl _) hEs
      rcases hs W hW hWs with h | h
      · exact Or.inl (insert_subset_insert a h)
      · exact absurd (hUW.trans h) hUD
    · have hWs : W ⊂ B ∪ D := ssubset_of_subset_of_ne hWBD fun e =>
        hUW (e ▸ hUB.trans subset_union_left)
      rcases hs W hW hWs with h | h
      · exact Or.inl (h.trans (subset_insert a B))
      · exact Or.inr h

omit [Fintype X] in
/-- `L ∪ {a}` without `U ∪ {a}`, for `a ∉ L`. -/
private theorem cost_sdiff_insert {L U : Finset X} {a : X} (ha : a ∉ L) :
    (L ∪ {a}) \ insert a U = L \ U := by
  ext z
  simp only [mem_sdiff, mem_union, mem_singleton, mem_insert, not_or]
  constructor
  · rintro ⟨h | rfl, h1, h2⟩
    · exact ⟨h, h2⟩
    · exact absurd rfl h1
  · rintro ⟨h, h2⟩
    exact ⟨Or.inl h, fun e => ha (e ▸ h), h2⟩

omit [Fintype X] in
/-- `L ∪ {a}` without a set `V` that misses `a`. -/
private theorem cost_sdiff_of_notMem {L V : Finset X} {a : X} (haV : a ∉ V) :
    (L ∪ {a}) \ V = insert a (L \ V) := by
  ext z
  simp only [mem_sdiff, mem_union, mem_singleton, mem_insert]
  constructor
  · rintro ⟨h | rfl, h2⟩
    · exact Or.inr ⟨h, h2⟩
    · exact Or.inl rfl
  · rintro (rfl | ⟨h, h2⟩)
    · exact ⟨Or.inr rfl, haV⟩
    · exact ⟨Or.inl h, h2⟩

/-- The tripartitions of the internal nodes of the placements, as in `wrEntries_eq`. -/
private theorem cost_mem_rhs {R : Finset (Finset X)} {a : X} {L' : Finset X}
    {T : Finset (Finset X)} :
    T ∈ (placements R a).biUnion (fun P => nodeTrips P L') ↔
      ∃ U ∈ R, ∃ V ∈ place R U a, 2 ≤ V.card ∧ V ≠ L' ∧
        insert (L' \ V) (childClusters (place R U a) V) = T := by
  simp only [placements, nodeTrips, mem_biUnion, mem_image, mem_filter]
  constructor
  · rintro ⟨P, ⟨U, hU, rfl⟩, V, ⟨hV, hc, hne⟩, rfl⟩
    exact ⟨U, hU, V, hV, hc, hne, rfl⟩
  · rintro ⟨U, hU, V, hV, hc, hne, rfl⟩
    exact ⟨_, ⟨U, hU, rfl⟩, V, ⟨hV, hc, hne⟩, rfl⟩

/-- **`WeightRecursion` records the placements' tripartitions** (`supp:alg1`): on the current tree
rerooted at the leaf `x`, started at the other child `t` of the root (a tree on `L - {x}`), it
records, up to the order of the parts, exactly the tripartitions of the internal nodes of all the
placements of `a`. -/
theorem wrEntries_eq {t : GeneTree X} {x a : X} {L : Finset X} (ht : t.leafSet = L \ {x})
    (hx : x ∈ L) (ha : a ∉ L) (hnd : t.leaves.Nodup) :
    (wrEntries L a t).image tripSet =
      (placements (insert L (t.clusters ∪ {{x}})) a).biUnion fun P => nodeTrips P (L ∪ {a}) := by
  set R := insert L (t.clusters ∪ {{x}}) with hRdef
  have hmemR : ∀ {W : Finset X}, W ∈ R ↔ W = L ∨ W ∈ t.clusters ∨ W = {x} := by
    intro W
    simp only [hRdef, mem_insert, mem_union, mem_singleton]
  have hsub : ∀ W ∈ t.clusters, W ⊆ L \ {x} := fun W hW =>
    ht ▸ GeneTree.subset_leafSet_of_mem_clusters hW
  have hxW : ∀ W ∈ t.clusters, x ∉ W := fun W hW h =>
    (mem_sdiff.1 (hsub W hW h)).2 (mem_singleton_self x)
  have haW : ∀ W ∈ t.clusters, a ∉ W := fun W hW h => ha (mem_sdiff.1 (hsub W hW h)).1
  have hneW : ∀ W ∈ t.clusters, W.Nonempty := fun W hW =>
    Phylogenetics.GeneTree.nonempty_of_mem_clusters hW
  have hRt : ∀ W ∈ t.clusters, W ∈ R := fun W hW => hmemR.2 (Or.inr (Or.inl hW))
  have hLR : L ∈ R := hmemR.2 (Or.inl rfl)
  have hxR : {x} ∈ R := hmemR.2 (Or.inr (Or.inr rfl))
  have haR : ∀ W ∈ R, a ∉ W := by
    intro W hW
    rcases hmemR.1 hW with rfl | hW | rfl
    · exact ha
    · exact haW W hW
    · exact fun h => ha (mem_singleton.1 h ▸ hx)
  have hRL : ∀ W ∈ R, W ⊆ L := by
    intro W hW
    rcases hmemR.1 hW with rfl | hW | rfl
    · exact subset_rfl
    · exact (hsub W hW).trans sdiff_subset
    · exact singleton_subset_iff.2 hx
  have hRn : ∀ W ∈ R, W.Nonempty := by
    intro W hW
    rcases hmemR.1 hW with rfl | hW | rfl
    · exact ⟨x, hx⟩
    · exact hneW W hW
    · exact singleton_nonempty x
  -- the splits of the nodes of `t` in `R`
  have hRs : ∀ {B D : Finset X}, cost_IsCP t B D → ∀ W ∈ R, W ⊂ B ∪ D → W ⊆ B ∨ W ⊆ D := by
    intro B D hcp W hW hWs
    rcases hmemR.1 hW with rfl | hW | rfl
    · exact absurd (subset_of_ssubset hWs hx) (hxW _ hcp.2.2.2.1)
    · exact hcp.2.2.2.2 W hW hWs
    · exact absurd (subset_of_ssubset hWs (mem_singleton_self x)) (hxW _ hcp.2.2.2.1)
  have hcard : ∀ {B D : Finset X}, cost_IsCP t B D → 2 ≤ (B ∪ D).card := by
    intro B D hcp
    have h1 : B ⊂ B ∪ D := by
      obtain ⟨d, hd⟩ := hneW D hcp.2.1
      exact (ssubset_iff_of_subset subset_union_left).2
        ⟨d, mem_union_right _ hd, fun h => disjoint_left.1 hcp.2.2.1 h hd⟩
    have := card_lt_card h1
    have := (hneW B hcp.1).card_pos
    omega
  -- the tripartitions of the placements
  have P1 : ∀ C ∈ t.clusters, ({C, {a}, L \ C} : Finset (Finset X)) ∈
      (placements R a).biUnion fun P => nodeTrips P (L ∪ {a}) := by
    intro C hC
    refine cost_mem_rhs.2 ⟨C, hRt C hC, insert a C,
      mem_place.2 (Or.inr (Or.inr ⟨C, hRt C hC, ite_eq_left subset_rfl⟩)), ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem (haW C hC)]
      have := (hneW C hC).card_pos
      omega
    · intro h
      have : x ∈ insert a C := h ▸ mem_union_left _ hx
      rcases mem_insert.1 this with h' | h'
      · exact ha (h' ▸ hx)
      · exact hxW C hC h'
    · rw [cost_children_new (hneW C hC) (haW C hC) haR, cost_sdiff_insert ha]
      ext S
      simp only [mem_insert, mem_singleton]
      tauto
  have P2 : ∀ {B D W : Finset X}, cost_IsCP t B D → B ∪ D = W →
      ({insert a B, D, L \ W} : Finset (Finset X)) ∈
        (placements R a).biUnion fun P => nodeTrips P (L ∪ {a}) := by
    intro B D W hcp hW
    subst hW
    obtain ⟨hB, hD, hBD, hU, -⟩ := id hcp
    refine cost_mem_rhs.2 ⟨B, hRt B hB, insert a (B ∪ D),
      mem_place.2 (Or.inr (Or.inr ⟨B ∪ D, hRt _ hU, ite_eq_left subset_union_left⟩)), ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem (haW _ hU)]
      have := (hneW _ hU).card_pos
      omega
    · intro h
      have : x ∈ insert a (B ∪ D) := h ▸ mem_union_left _ hx
      rcases mem_insert.1 this with h' | h'
      · exact ha (h' ▸ hx)
      · exact hxW _ hU h'
    · rw [cost_children_touched (hRt B hB) (hRt D hD) (hneW D hD) (hneW B hB) hBD (haW _ hU) haR
        (hRs hcp) subset_rfl, cost_sdiff_insert ha]
      ext S
      simp only [mem_insert, mem_singleton]
      tauto
  have P3 : ∀ {B D W : Finset X}, cost_IsCP t B D → B ∪ D = W →
      ({B, D, insert a (L \ W)} : Finset (Finset X)) ∈
        (placements R a).biUnion fun P => nodeTrips P (L ∪ {a}) := by
    intro B D W hcp hW
    subst hW
    have hc2 := hcard hcp
    obtain ⟨hB, hD, hBD, hU, -⟩ := id hcp
    have hLBD : ¬ L ⊆ B ∪ D := fun h => hxW _ hU (h hx)
    refine cost_mem_rhs.2 ⟨L, hLR, B ∪ D,
      mem_place.2 (Or.inr (Or.inr ⟨B ∪ D, hRt _ hU, ite_eq_right hLBD⟩)), hc2, ?_, ?_⟩
    · intro h
      exact haW _ hU (h ▸ mem_union_right _ (mem_singleton_self a))
    · rw [cost_children_old (hRt B hB) (hRt D hD) (hneW B hB) (hneW D hD) hBD (haW _ hU) (hRs hcp)
        (fun h => hLBD (subset_of_ssubset h)) (fun h => hLBD (h.trans subset_union_left))
        (fun h => hLBD (h.trans subset_union_right)), cost_sdiff_of_notMem (haW _ hU)]
      ext S
      simp only [mem_insert, mem_singleton]
      tauto
  -- the tripartitions that `WeightRecursion` records
  have Q1 : ∀ C ∈ t.clusters, ({C, {a}, L \ C} : Finset (Finset X)) ∈
      (wrEntries L a t).image tripSet := by
    intro C hC
    rcases cost_cluster_cases hC with ⟨y, hy, rfl⟩ | ⟨t₁, t₂, hn, rfl⟩
    · exact mem_image.2 ⟨_, cost_mem_wrEntries.2 (Or.inl ⟨y, hy, rfl⟩), rfl⟩
    · refine mem_image.2 ⟨((GeneTree.node t₁ t₂).leafSet, {a}, L \ (GeneTree.node t₁ t₂).leafSet),
        cost_mem_wrEntries.2 (Or.inr ⟨t₁, t₂, hn, ?_⟩), ?_⟩
      · simp only [cost_nodeEntries]
        exact mem_insert_self _ _
      · rw [GeneTree.leafSet_node]
        rfl
  have Q2 : ∀ {t₁ t₂ : GeneTree X}, (t₁, t₂) ∈ t.internalNodes →
      ({insert a t₁.leafSet, t₂.leafSet, L \ (t₁.leafSet ∪ t₂.leafSet)} : Finset (Finset X)) ∈
          (wrEntries L a t).image tripSet ∧
        ({insert a t₂.leafSet, t₁.leafSet, L \ (t₁.leafSet ∪ t₂.leafSet)} : Finset (Finset X)) ∈
          (wrEntries L a t).image tripSet ∧
        ({t₁.leafSet, t₂.leafSet, insert a (L \ (t₁.leafSet ∪ t₂.leafSet))} :
          Finset (Finset X)) ∈ (wrEntries L a t).image tripSet := by
    intro t₁ t₂ hn
    have hmem : ∀ e ∈ cost_nodeEntries L a t₁ t₂, tripSet e ∈ (wrEntries L a t).image tripSet :=
      fun e he => mem_image.2 ⟨e, cost_mem_wrEntries.2 (Or.inr ⟨t₁, t₂, hn, he⟩), rfl⟩
    rcases cost_heightOrder_cases t₁ t₂ with h | h
    · refine ⟨?_, ?_, ?_⟩
      · convert hmem (t₁.leafSet ∪ {a}, t₂.leafSet, L \ (t₁.leafSet ∪ t₂.leafSet))
          (by simp [cost_nodeEntries, h, GeneTree.leafSet_node]) using 1
        ext S; simp only [tripSet, mem_insert, mem_singleton, union_singleton]
      · convert hmem (t₁.leafSet, t₂.leafSet ∪ {a}, L \ (t₁.leafSet ∪ t₂.leafSet))
          (by simp [cost_nodeEntries, h, GeneTree.leafSet_node]) using 1
        ext S; simp only [tripSet, mem_insert, mem_singleton, union_singleton]; tauto
      · convert hmem (t₁.leafSet, t₂.leafSet, {a} ∪ (L \ (t₁.leafSet ∪ t₂.leafSet)))
          (by simp [cost_nodeEntries, h, GeneTree.leafSet_node]) using 1
        ext S; simp only [tripSet, mem_insert, mem_singleton, ← insert_eq]
    · refine ⟨?_, ?_, ?_⟩
      · convert hmem (t₂.leafSet, t₁.leafSet ∪ {a}, L \ (t₁.leafSet ∪ t₂.leafSet))
          (by simp [cost_nodeEntries, h, GeneTree.leafSet_node]) using 1
        ext S; simp only [tripSet, mem_insert, mem_singleton, union_singleton]; tauto
      · convert hmem (t₂.leafSet ∪ {a}, t₁.leafSet, L \ (t₁.leafSet ∪ t₂.leafSet))
          (by simp [cost_nodeEntries, h, GeneTree.leafSet_node]) using 1
        ext S; simp only [tripSet, mem_insert, mem_singleton, union_singleton]
      · convert hmem (t₂.leafSet, t₁.leafSet, {a} ∪ (L \ (t₁.leafSet ∪ t₂.leafSet)))
          (by simp [cost_nodeEntries, h, GeneTree.leafSet_node]) using 1
        ext S; simp only [tripSet, mem_insert, mem_singleton, ← insert_eq]; tauto
  ext T
  constructor
  · -- a recorded tripartition is that of a node of a placement
    intro hT
    obtain ⟨e, he, rfl⟩ := mem_image.1 hT
    rcases cost_mem_wrEntries.1 he with ⟨y, hy, rfl⟩ | ⟨t₁, t₂, hn, he⟩
    · exact P1 {y} (Phylogenetics.GeneTree.singleton_mem_clusters (GeneTree.mem_leafSet.2 hy))
    · have hcp := cost_isCP_of_mem hnd hn
      have hcp' := cost_IsCP_symm hcp
      rcases cost_heightOrder_cases t₁ t₂ with h | h <;>
        simp only [cost_nodeEntries, h, GeneTree.leafSet_node, mem_insert, mem_singleton] at he <;>
        rcases he with rfl | rfl | rfl | rfl
      · exact P1 _ hcp.2.2.2.1
      · convert P2 hcp rfl using 1
        simp only [tripSet, union_singleton]
      · convert P2 hcp' (union_comm _ _) using 1
        ext S; simp only [tripSet, mem_insert, mem_singleton, union_singleton]; tauto
      · convert P3 hcp rfl using 1
        simp only [tripSet, ← insert_eq]
      · exact P1 _ hcp.2.2.2.1
      · convert P2 hcp' (union_comm _ _) using 1
        simp only [tripSet, union_singleton]
      · convert P2 hcp rfl using 1
        ext S; simp only [tripSet, mem_insert, mem_singleton, union_singleton]; tauto
      · convert P3 hcp rfl using 1
        ext S; simp only [tripSet, mem_insert, mem_singleton, ← insert_eq]; tauto
  · -- a tripartition of a node of a placement is recorded
    intro hT
    obtain ⟨U, hU, V, hV, hc, hVne, rfl⟩ := cost_mem_rhs.1 hT
    have hUn := hRn U hU
    have haU := haR U hU
    rcases mem_place.1 hV with hVa | hVU | ⟨W, hW, hVW⟩
    · rw [hVa, card_singleton] at hc
      omega
    · rw [hVU] at hc hVne ⊢
      rcases hmemR.1 hU with hUL | hUt | hUx
      · -- `a` above the root: the node `L` has the children `L - {x}` and `{x}`
        subst hUL
        have hL : t.leafSet ∪ {x} = U := by
          rw [ht]
          exact sdiff_union_of_subset (singleton_subset_iff.2 hx)
        have hxT : x ∉ t.leafSet := by rw [ht]; simp
        have hch : childClusters (place R U a) U = {t.leafSet, {x}} := by
          have := cost_children_old (R := R) (U := U) (a := a)
            (hRt _ (GeneTree.leafSet_mem_clusters t)) hxR
            (hneW _ (GeneTree.leafSet_mem_clusters t)) (singleton_nonempty x)
            (disjoint_singleton_right.2 hxT) (by rw [hL]; exact haU)
            (by
              rw [hL]
              intro W hW hWs
              rcases hmemR.1 hW with rfl | hW | rfl
              · exact absurd hWs (ssubset_irrefl _)
              · exact Or.inl (GeneTree.subset_leafSet_of_mem_clusters hW)
              · exact Or.inr subset_rfl)
            (by rw [hL]; exact ssubset_irrefl _)
            (fun h => hxT (h hx))
            (fun h => by
              obtain ⟨y, hy⟩ := hneW _ (GeneTree.leafSet_mem_clusters t)
              have := h (hRL _ (hRt _ (GeneTree.leafSet_mem_clusters t)) hy)
              rw [mem_singleton] at this
              exact hxT (this ▸ hy))
          rwa [hL] at this
        rw [hch, cost_sdiff_of_notMem haU, Finset.sdiff_self, insert_empty]
        convert Q1 _ (GeneTree.leafSet_mem_clusters t) using 1
        have : U \ t.leafSet = {x} := by
          rw [← hL]
          exact union_sdiff_cancel_left (disjoint_singleton_right.2 hxT)
        rw [this]
        ext S; simp only [mem_insert, mem_singleton]; tauto
      · rcases cost_cluster_cases hUt with ⟨y, hy, rfl⟩ | ⟨t₁, t₂, hn, rfl⟩
        · rw [card_singleton] at hc
          omega
        · have hcp := cost_isCP_of_mem hnd hn
          obtain ⟨hB, hD, hBD, hBDt, -⟩ := id hcp
          rw [cost_children_old (hRt _ hB) (hRt _ hD) (hneW _ hB) (hneW _ hD) hBD haU (hRs hcp)
            (ssubset_irrefl _)
            (fun h => by
              obtain ⟨d, hd⟩ := hneW _ hD
              exact disjoint_left.1 hBD (h (mem_union_right _ hd)) hd)
            (fun h => by
              obtain ⟨b, hb⟩ := hneW _ hB
              exact disjoint_left.1 hBD hb (h (mem_union_left _ hb))),
            cost_sdiff_of_notMem haU]
          convert (Q2 hn).2.2 using 1
          ext S; simp only [mem_insert, mem_singleton]; tauto
      · rw [hUx, card_singleton] at hc
        omega
    · have haW' := haR W hW
      by_cases hUW : U ⊆ W
      · rw [← hVW, ite_eq_left hUW] at hc hVne ⊢
        rcases hmemR.1 hW with hWL | hWt | hWx
        · exact absurd (by rw [hWL, union_singleton]) hVne
        · by_cases hUeq : U = W
          · subst hUeq
            rw [cost_children_new hUn haU haR, cost_sdiff_insert ha]
            convert Q1 U hWt using 1
            ext S; simp only [mem_insert, mem_singleton]; tauto
          · have hUt : U ∈ t.clusters := by
              rcases hmemR.1 hU with rfl | h | rfl
              · exact absurd (hUW hx) (hxW W hWt)
              · exact h
              · exact absurd (hUW (mem_singleton_self x)) (hxW W hWt)
            rcases cost_cluster_cases hWt with ⟨y, hy, rfl⟩ | ⟨t₁, t₂, hn, rfl⟩
            · rcases subset_singleton_iff.1 hUW with h | h
              · exact absurd h hUn.ne_empty
              · exact absurd h hUeq
            · have hcp := cost_isCP_of_mem hnd hn
              obtain ⟨hB, hD, hBD, hBDt, -⟩ := id hcp
              rcases hcp.2.2.2.2 U hUt (ssubset_of_subset_of_ne hUW hUeq) with h1 | h2
              · rw [cost_children_touched (hRt _ hB) (hRt _ hD) (hneW _ hD) hUn hBD haW' haR
                  (hRs hcp) h1, cost_sdiff_insert ha]
                convert (Q2 hn).1 using 1
                ext S; simp only [mem_insert, mem_singleton]; tauto
              · have hcp' := cost_IsCP_symm hcp
                rw [union_comm t₁.leafSet t₂.leafSet] at haW' ⊢
                rw [cost_children_touched (hRt _ hD) (hRt _ hB) (hneW _ hB) hUn hBD.symm haW' haR
                  (hRs hcp') h2, cost_sdiff_insert ha]
                convert (Q2 hn).2.1 using 1
                rw [union_comm t₁.leafSet t₂.leafSet]
                ext S; simp only [mem_insert, mem_singleton]; tauto
        · subst hWx
          have hUx : U = {x} := (subset_singleton_iff.1 hUW).resolve_left hUn.ne_empty
          subst hUx
          rw [cost_children_new hUn haU haR, cost_sdiff_insert ha]
          convert Q1 _ (GeneTree.leafSet_mem_clusters t) using 1
          have : L \ t.leafSet = {x} := by
            rw [ht]
            ext z
            simp only [mem_sdiff, mem_singleton]
            constructor
            · rintro ⟨h1, h2⟩
              by_contra h
              exact h2 ⟨h1, h⟩
            · rintro rfl
              exact ⟨hx, fun h => h.2 rfl⟩
          rw [this, ht]
          ext S; simp only [mem_insert, mem_singleton]; tauto
      · rw [← hVW, ite_eq_right hUW] at hc hVne ⊢
        rcases hmemR.1 hW with hWL | hWt | hWx
        · exact absurd (hWL ▸ hRL U hU) hUW
        · rcases cost_cluster_cases hWt with ⟨y, hy, rfl⟩ | ⟨t₁, t₂, hn, rfl⟩
          · rw [card_singleton] at hc
            omega
          · have hcp := cost_isCP_of_mem hnd hn
            obtain ⟨hB, hD, hBD, hBDt, -⟩ := id hcp
            rw [cost_children_old (hRt _ hB) (hRt _ hD) (hneW _ hB) (hneW _ hD) hBD haW' (hRs hcp)
              (fun h => hUW (subset_of_ssubset h)) (fun h => hUW (h.trans subset_union_left))
              (fun h => hUW (h.trans subset_union_right)), cost_sdiff_of_notMem haW']
            convert (Q2 hn).2.2 using 1
            ext S; simp only [mem_insert, mem_singleton]; tauto
        · rw [hWx, card_singleton] at hc
          omega

omit [Fintype X] [DecidableEq X] in
/-- A tree has a leaf. -/
private theorem one_le_numLeaves (t : GeneTree X) : 1 ≤ numLeaves t := by
  induction t with
  | leaf _ => simp [numLeaves]
  | node t₁ t₂ ih₁ _ => simp only [numLeaves]; omega

omit [Fintype X] [DecidableEq X] in
/-- A tree of height `h` has at least `h + 1` leaves. -/
private theorem height_lt_numLeaves (t : GeneTree X) : treeHeight' t + 1 ≤ numLeaves t := by
  induction t with
  | leaf _ => simp [treeHeight', numLeaves]
  | node t₁ t₂ ih₁ ih₂ =>
    simp only [treeHeight', numLeaves]
    have := one_le_numLeaves t₁
    have := one_le_numLeaves t₂
    omega

omit [Fintype X] [DecidableEq X] in
/-- `WeightRecursion` takes `3k` operations per leaf and `9k` per internal node, `12 n k - 9 k` in
all. -/
private theorem cost_wrCost_add (k : ℕ) (t : GeneTree X) :
    wrCost k t + 9 * k = 12 * numLeaves t * k := by
  induction t with
  | leaf _ => simp only [wrCost, numLeaves]; ring
  | node t₁ t₂ ih₁ ih₂ => simp only [wrCost, numLeaves]; linarith

omit [Fintype X] [DecidableEq X] in
/-- **One placement in `O(nk)` operations** (`supp:alg1`): `WeightRecursion` on a tree with `n`
leaves takes at most `12 n k` operations. -/
theorem wrCost_le (k : ℕ) (t : GeneTree X) : wrCost k t ≤ 12 * numLeaves t * k := by
  have := cost_wrCost_add k t
  omega

/-- The operations of Algorithm 1 on `n` species and `k` sites: for the placement of the `j`-th
species (`j = 4, …, n`), forming `Σ` (`(j - 1) k`), `WeightRecursion` on a tree with `j - 2` leaves
and the dynamic program over its table of at most `4 (j - 1)` entries. -/
def greedyCost (n k : ℕ) : ℕ :=
  ∑ j ∈ Finset.Ico 4 (n + 1), ((j - 1) * k + 12 * (j - 2) * k + 4 * (j - 1))

/-- **Algorithm 1 takes `O(n² k)` operations** (`main:complexity`): at most `13 n² (k + 1)`. -/
theorem greedyCost_le (n k : ℕ) : greedyCost n k ≤ 13 * n ^ 2 * (k + 1) := by
  unfold greedyCost
  calc ∑ j ∈ Finset.Ico 4 (n + 1), ((j - 1) * k + 12 * (j - 2) * k + 4 * (j - 1))
      ≤ ∑ _j ∈ Finset.Ico 4 (n + 1), 13 * n * (k + 1) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hjn : j ≤ n := by simp only [Finset.mem_Ico] at hj; omega
        have h1 : (j - 1) * k ≤ n * k := Nat.mul_le_mul_right _ (by omega)
        have h2 : 12 * (j - 2) * k ≤ 12 * n * k :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
        have h3 : 4 * (j - 1) ≤ 4 * n := Nat.mul_le_mul_left _ (by omega)
        nlinarith
    _ = (n + 1 - 4) * (13 * n * (k + 1)) := by rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    _ ≤ n * (13 * n * (k + 1)) := Nat.mul_le_mul_right _ (by omega)
    _ = 13 * n ^ 2 * (k + 1) := by ring

/-- The tree of the counterexample: `stackTree 0` is a leaf, and `stackTree (m + 1)` has the
children `stackTree m` and a caterpillar strictly higher than it, which line 17 visits first. -/
def stackTree (x : X) : ℕ → GeneTree X
  | 0 => .leaf x
  | m + 1 => .node (caterpillar x (treeHeight' (stackTree x m) + 1)) (stackTree x m)
where
  /-- A caterpillar of height `h` with all leaves labelled `x` (labels do not matter here). -/
  caterpillar (x : X) : ℕ → GeneTree X
    | 0 => .leaf x
    | h + 1 => .node (caterpillar x h) (.leaf x)

omit [Fintype X] [DecidableEq X] in
/-- The caterpillar of height `h` has height `h`. -/
private theorem cost_caterpillar_height (x : X) (h : ℕ) :
    treeHeight' (stackTree.caterpillar x h) = h := by
  induction h with
  | zero => rfl
  | succ h ih => simp [stackTree.caterpillar, treeHeight', ih]

omit [Fintype X] [DecidableEq X] in
/-- The caterpillar of height `h` has `h + 1` leaves. -/
private theorem cost_caterpillar_numLeaves (x : X) (h : ℕ) :
    numLeaves (stackTree.caterpillar x h) = h + 1 := by
  induction h with
  | zero => rfl
  | succ h ih => simp [stackTree.caterpillar, numLeaves, ih]

omit [Fintype X] [DecidableEq X] in
/-- On a caterpillar the stack holds at most one matrix. -/
private theorem cost_caterpillar_held (x : X) (h : ℕ) :
    wrHeld (stackTree.caterpillar x h) ≤ 1 := by
  induction h with
  | zero => simp [stackTree.caterpillar, wrHeld, wrHeldBy]
  | succ h ih =>
    simp only [wrHeld] at ih ⊢
    simp only [stackTree.caterpillar, wrHeldBy, heightFirst, treeHeight', Nat.zero_le,
      decide_true, ↓reduceIte]
    omega

omit [Fintype X] [DecidableEq X] in
/-- `stackTree m` has height `2m`. -/
private theorem cost_stackTree_height (x : X) (m : ℕ) : treeHeight' (stackTree x m) = 2 * m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [stackTree, treeHeight', cost_caterpillar_height, ih]; omega

omit [Fintype X] [DecidableEq X] in
/-- `stackTree m` has `m² + m + 1` leaves. -/
private theorem cost_stackTree_numLeaves (x : X) (m : ℕ) :
    numLeaves (stackTree x m) = m ^ 2 + m + 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [stackTree, numLeaves, cost_caterpillar_numLeaves, cost_stackTree_height, ih]
    ring

omit [Fintype X] [DecidableEq X] in
/-- On `stackTree m` the stack holds `m` matrices. -/
private theorem cost_stackTree_held (x : X) (m : ℕ) : wrHeld (stackTree x m) = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hc := cost_caterpillar_held x (treeHeight' (stackTree x m) + 1)
    simp only [wrHeld] at ih hc ⊢
    simp only [stackTree, wrHeldBy, heightFirst, cost_caterpillar_height,
      show treeHeight' (stackTree x m) ≤ treeHeight' (stackTree x m) + 1 by omega,
      decide_true, ↓reduceIte, ih]
    omega

omit [Fintype X] [DecidableEq X] in
/-- On `stackTree m` the memory-saving variant recounts the second children `stackTree j`,
`j < m`, of `j² + j + 1` leaves: at least `m³ k / 3` operations. -/
private theorem cost_stackTree_lowMem (x : X) (k m : ℕ) :
    m ^ 3 * k ≤ 3 * lowMemCost k (stackTree x m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [lowMemCost] at ih ⊢
    simp only [stackTree, lowMemCostBy, heightFirst, cost_caterpillar_height,
      show treeHeight' (stackTree x m) ≤ treeHeight' (stackTree x m) + 1 by omega,
      decide_true, ↓reduceIte, cost_stackTree_numLeaves]
    nlinarith

/-- `4 ^ i` outgrows every linear function of `i`. -/
private theorem cost_exists_four_pow (C : ℝ) : ∃ i : ℕ, C * (i + 1) < 4 ^ i := by
  refine ⟨⌈C⌉₊, ?_⟩
  have hC : C ≤ (⌈C⌉₊ : ℕ) := Nat.le_ceil C
  have h2 : ((⌈C⌉₊ : ℕ) : ℝ) + 1 ≤ 2 ^ (⌈C⌉₊ : ℕ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := ⌈C⌉₊))
  have h4 : (4 : ℝ) ^ (⌈C⌉₊ : ℕ) = (2 ^ (⌈C⌉₊ : ℕ)) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [h4]
  have hi : (0 : ℝ) ≤ (⌈C⌉₊ : ℕ) := Nat.cast_nonneg _
  have e1 : C * ((⌈C⌉₊ : ℕ) + 1) ≤ (⌈C⌉₊ : ℕ) * ((⌈C⌉₊ : ℕ) + 1) :=
    mul_le_mul_of_nonneg_right hC (by positivity)
  have e2 : (((⌈C⌉₊ : ℕ) : ℝ) + 1) ^ 2 ≤ (2 ^ (⌈C⌉₊ : ℕ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h2 2
  nlinarith

/-- `0 ≤ log₂ N ≤ e` when `1 ≤ N ≤ 2 ^ e`. -/
private theorem cost_logb_le {N e : ℕ} (hN : 1 ≤ N) (h : N ≤ 2 ^ e) :
    0 ≤ Real.logb 2 (N : ℝ) ∧ Real.logb 2 (N : ℝ) ≤ e := by
  have hpos : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨Real.logb_nonneg (by norm_num) (by exact_mod_cast hN), ?_⟩
  calc Real.logb 2 (N : ℝ) ≤ Real.logb 2 (2 ^ e) :=
        Real.logb_le_logb_of_le (by norm_num) hpos (by exact_mod_cast h)
    _ = e := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

omit [Fintype X] [DecidableEq X] in
/-- **The stack is not `O(log n)` matrices** (`supp:stack`): no constant bounds the stack of
Algorithm 1, in matrices, by `C (log₂ n + 1)` on all trees with `n` leaves: on `stackTree m`, with
`m² + 2m + 1` leaves or fewer, it holds `m`. -/
theorem wrHeld_not_log (x : X) :
    (∀ m, wrHeld (stackTree x m) = m ∧ numLeaves (stackTree x m) ≤ (m + 1) ^ 2) ∧
      ¬ ∃ C : ℝ, ∀ t : GeneTree X, (wrHeld t : ℝ) ≤ C * (Real.logb 2 (numLeaves t) + 1) := by
  refine ⟨fun m => ⟨cost_stackTree_held x m, ?_⟩, ?_⟩
  · rw [cost_stackTree_numLeaves]
    nlinarith
  · rintro ⟨C, hC⟩
    obtain ⟨i, hi⟩ := cost_exists_four_pow (4 * |C| + 1)
    have h4 : 1 ≤ 4 ^ i := Nat.one_le_pow _ _ (by norm_num)
    have hm1 : 4 ^ i - 1 + 1 = 4 ^ i := by omega
    have h := hC (stackTree x (4 ^ i - 1))
    rw [cost_stackTree_held, cost_stackTree_numLeaves] at h
    have hN : (4 ^ i - 1) ^ 2 + (4 ^ i - 1) + 1 ≤ 2 ^ (4 * i) := by
      have : 2 ^ (4 * i) = (4 ^ i - 1 + 1) ^ 2 := by
        rw [hm1, show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul, ← pow_mul]; ring_nf
      rw [this]
      nlinarith
    obtain ⟨hl0, hl⟩ := cost_logb_le (by omega) hN
    rw [Nat.cast_mul, Nat.cast_ofNat] at hl
    have hmR : ((4 ^ i - 1 : ℕ) : ℝ) + 1 = 4 ^ i := by exact_mod_cast hm1
    have hb : C * (Real.logb 2 (((4 ^ i - 1) ^ 2 + (4 ^ i - 1) + 1 : ℕ) : ℝ) + 1) ≤
        |C| * (4 * i + 1) := by
      calc _ ≤ |C| * (Real.logb 2 (((4 ^ i - 1) ^ 2 + (4 ^ i - 1) + 1 : ℕ) : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)
        _ ≤ |C| * (4 * i + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg C)
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    nlinarith [abs_nonneg C]

omit [Fintype X] [DecidableEq X] in
/-- With the height order, the stack holds at most `h` matrices on a tree of height `h`, and `s`
matrices only on a tree with at least `s (s + 1) / 2 + 1` leaves: a step into the second child `v`
of `w` passes the first child `u`, with `height u ≥ height v` and so at least `height v + 1`
leaves. -/
private theorem cost_held_height (t : GeneTree X) :
    wrHeldBy heightFirst t ≤ treeHeight' t ∧
      wrHeldBy heightFirst t * (wrHeldBy heightFirst t + 1) + 2 ≤ 2 * numLeaves t := by
  induction t with
  | leaf _ => simp [wrHeldBy, treeHeight', numLeaves]
  | node t₁ t₂ ih₁ ih₂ =>
    have n₁ := height_lt_numLeaves t₁
    have n₂ := height_lt_numLeaves t₂
    by_cases h' : treeHeight' t₂ ≤ treeHeight' t₁
    · have e : wrHeldBy heightFirst (.node t₁ t₂) =
          max (wrHeldBy heightFirst t₁) (1 + wrHeldBy heightFirst t₂) := by
        simp [wrHeldBy, heightFirst, h']
      rw [e]
      simp only [treeHeight', numLeaves, max_eq_left h']
      rcases max_cases (wrHeldBy heightFirst t₁) (1 + wrHeldBy heightFirst t₂) with
        ⟨he, _⟩ | ⟨he, _⟩ <;> rw [he]
      · exact ⟨by omega, by nlinarith⟩
      · exact ⟨by omega, by nlinarith⟩
    · have e : wrHeldBy heightFirst (.node t₁ t₂) =
          max (wrHeldBy heightFirst t₂) (1 + wrHeldBy heightFirst t₁) := by
        simp [wrHeldBy, heightFirst, h']
      have h'' : treeHeight' t₁ ≤ treeHeight' t₂ := by omega
      rw [e]
      simp only [treeHeight', numLeaves, max_eq_right h'']
      rcases max_cases (wrHeldBy heightFirst t₂) (1 + wrHeldBy heightFirst t₁) with
        ⟨he, _⟩ | ⟨he, _⟩ <;> rw [he]
      · exact ⟨by omega, by nlinarith⟩
      · exact ⟨by omega, by nlinarith⟩

omit [Fintype X] [DecidableEq X] in
/-- The stack of Algorithm 1 holds at most `√(2n)` matrices on a tree with `n` leaves
(`supp:stack`). -/
theorem wrHeld_le_sqrt (t : GeneTree X) : (wrHeld t : ℝ) ≤ Real.sqrt (2 * numLeaves t) := by
  have h := (cost_held_height t).2
  rw [Real.le_sqrt (Nat.cast_nonneg _) (by positivity)]
  have : wrHeld t ^ 2 ≤ 2 * numLeaves t := by simp only [wrHeld]; nlinarith
  exact_mod_cast this

omit [Fintype X] [DecidableEq X] in
/-- **The memory-saving variant is not `O(nk log n)` per placement** (`supp:lowmem`): no constant
bounds its operations by `C k n (log₂ n + 1)`; on `stackTree m` they are at least `m³ k / 3`, of
order `n^{3/2} k`. -/
theorem lowMemCost_not_nlogn (x : X) :
    (∀ m k : ℕ, ((m : ℝ) ^ 3 * k) / 3 ≤ (lowMemCost k (stackTree x m) : ℝ)) ∧
      ¬ ∃ C : ℝ, ∀ (t : GeneTree X) (k : ℕ),
        (lowMemCost k t : ℝ) ≤ C * k * numLeaves t * (Real.logb 2 (numLeaves t) + 1) := by
  refine ⟨fun m k => ?_, ?_⟩
  · have h : ((m : ℝ) ^ 3 * k) ≤ 3 * (lowMemCost k (stackTree x m) : ℝ) := by
      exact_mod_cast cost_stackTree_lowMem x k m
    linarith
  · rintro ⟨C, hC⟩
    obtain ⟨i, hi⟩ := cost_exists_four_pow (48 * |C|)
    have hm1 : 1 ≤ 4 ^ i := Nat.one_le_pow _ _ (by norm_num)
    have h := hC (stackTree x (4 ^ i)) 1
    rw [cost_stackTree_numLeaves, Nat.cast_one, mul_one] at h
    have hlow : ((4 ^ i : ℕ) : ℝ) ^ 3 ≤ 3 * (lowMemCost 1 (stackTree x (4 ^ i)) : ℝ) := by
      have := cost_stackTree_lowMem x 1 (4 ^ i)
      rw [mul_one] at this
      exact_mod_cast this
    have hN4 : 2 ^ (4 * i + 2) = 4 * (4 ^ i) ^ 2 := by
      rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul, ← pow_mul]; ring_nf
    have hN : (4 ^ i) ^ 2 + 4 ^ i + 1 ≤ 2 ^ (4 * i + 2) := by rw [hN4]; nlinarith
    obtain ⟨hl0, hl⟩ := cost_logb_le (by omega) hN
    rw [show ((4 * i + 2 : ℕ) : ℝ) = 4 * (i : ℝ) + 2 by push_cast; ring] at hl
    have hNR : (((4 ^ i) ^ 2 + 4 ^ i + 1 : ℕ) : ℝ) ≤ 4 * ((4 ^ i : ℕ) : ℝ) ^ 2 := by
      have : (4 ^ i) ^ 2 + 4 ^ i + 1 ≤ 4 * (4 ^ i) ^ 2 := by nlinarith
      exact_mod_cast this
    set z : ℝ := ((4 ^ i : ℕ) : ℝ) with hz
    have hz1 : 1 ≤ z := by rw [hz]; exact_mod_cast hm1
    have hzi : z = 4 ^ i := by rw [hz]; push_cast; ring
    set l := Real.logb 2 (((4 ^ i) ^ 2 + 4 ^ i + 1 : ℕ) : ℝ)
    set N : ℝ := (((4 ^ i) ^ 2 + 4 ^ i + 1 : ℕ) : ℝ)
    have hN0 : 0 ≤ N := Nat.cast_nonneg _
    have hb : C * N * (l + 1) ≤ |C| * (4 * z ^ 2) * (4 * i + 3) := by
      calc C * N * (l + 1) ≤ |C| * N * (l + 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) hN0)
              (by linarith)
        _ ≤ |C| * (4 * z ^ 2) * (4 * i + 3) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hNR (abs_nonneg C)) (by linarith) (by linarith)
              (by positivity)
    have h3 : z ^ 2 * z ≤ z ^ 2 * (48 * |C| * (i + 1)) := by
      have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      nlinarith [abs_nonneg C, mul_nonneg (abs_nonneg C) (sq_nonneg z)]
    have h4 := le_of_mul_le_mul_left h3 (by positivity)
    rw [hzi] at h4
    linarith

omit [Fintype X] [DecidableEq X] in
/-- The memory-saving variant recounts each leaf once for each of its ancestors at which it lies in
the second child, at most as many times as the stack holds matrices. -/
private theorem cost_lowMem_le (first : GeneTree X → GeneTree X → Bool) (k : ℕ)
    (t : GeneTree X) :
    lowMemCostBy first k t ≤ wrCost k t + k * (numLeaves t * wrHeldBy first t) := by
  induction t with
  | leaf _ => simp [lowMemCostBy, wrCost]
  | node t₁ t₂ ih₁ ih₂ =>
    cases hf : first t₁ t₂
    · simp only [lowMemCostBy, wrCost, wrHeldBy, numLeaves, hf, Bool.false_eq_true, ↓reduceIte]
      have e₁ := Nat.mul_le_mul_left (numLeaves t₂)
        (le_max_left (wrHeldBy first t₂) (1 + wrHeldBy first t₁))
      have e₂ := Nat.mul_le_mul_left (numLeaves t₁)
        (le_max_right (wrHeldBy first t₂) (1 + wrHeldBy first t₁))
      have e := Nat.mul_le_mul_left k (Nat.add_le_add e₁ e₂)
      nlinarith
    · simp only [lowMemCostBy, wrCost, wrHeldBy, numLeaves, hf, ↓reduceIte]
      have e₁ := Nat.mul_le_mul_left (numLeaves t₁)
        (le_max_left (wrHeldBy first t₁) (1 + wrHeldBy first t₂))
      have e₂ := Nat.mul_le_mul_left (numLeaves t₂)
        (le_max_right (wrHeldBy first t₁) (1 + wrHeldBy first t₂))
      have e := Nat.mul_le_mul_left k (Nat.add_le_add e₁ e₂)
      nlinarith

omit [Fintype X] [DecidableEq X] in
/-- With the size order, a step into the second child at least halves the number of leaves: the
stack holds at most `⌊log₂ n⌋` matrices. -/
private theorem cost_size_held (t : GeneTree X) :
    wrHeldBy sizeFirst t ≤ Nat.log 2 (numLeaves t) := by
  induction t with
  | leaf _ => simp [wrHeldBy, numLeaves]
  | node t₁ t₂ ih₁ ih₂ =>
    have p₁ := one_le_numLeaves t₁
    have p₂ := one_le_numLeaves t₂
    by_cases h : numLeaves t₂ ≤ numLeaves t₁
    · have e : wrHeldBy sizeFirst (.node t₁ t₂) =
          max (wrHeldBy sizeFirst t₁) (1 + wrHeldBy sizeFirst t₂) := by
        simp [wrHeldBy, sizeFirst, h]
      rw [e, numLeaves]
      refine max_le (ih₁.trans (Nat.log_mono_right (by omega))) ?_
      calc 1 + wrHeldBy sizeFirst t₂ ≤ Nat.log 2 (numLeaves t₂) + 1 := by omega
        _ = Nat.log 2 (numLeaves t₂ * 2) := (Nat.log_mul_base (by norm_num) (by omega)).symm
        _ ≤ Nat.log 2 (numLeaves t₁ + numLeaves t₂) := Nat.log_mono_right (by omega)
    · have e : wrHeldBy sizeFirst (.node t₁ t₂) =
          max (wrHeldBy sizeFirst t₂) (1 + wrHeldBy sizeFirst t₁) := by
        simp [wrHeldBy, sizeFirst, h]
      rw [e, numLeaves]
      refine max_le (ih₂.trans (Nat.log_mono_right (by omega))) ?_
      calc 1 + wrHeldBy sizeFirst t₁ ≤ Nat.log 2 (numLeaves t₁) + 1 := by omega
        _ = Nat.log 2 (numLeaves t₁ * 2) := (Nat.log_mul_base (by norm_num) (by omega)).symm
        _ ≤ Nat.log 2 (numLeaves t₁ + numLeaves t₂) := Nat.log_mono_right (by omega)

omit [Fintype X] [DecidableEq X] in
/-- The memory-saving variant takes `O(n^{3/2} k)` operations per placement (`supp:lowmem`). -/
theorem lowMemCost_le (k : ℕ) (t : GeneTree X) :
    (lowMemCost k t : ℝ) ≤ 12 * k * numLeaves t + 2 * k * (numLeaves t : ℝ) ^ (3 / 2 : ℝ) := by
  have h1 := cost_lowMem_le heightFirst k t
  have h2 := cost_wrCost_add k t
  have h3 := wrHeld_le_sqrt t
  have hc : (lowMemCost k t : ℝ) ≤ 12 * numLeaves t * k + k * (numLeaves t * wrHeld t) := by
    have : lowMemCost k t ≤ 12 * numLeaves t * k + k * (numLeaves t * wrHeld t) := by
      simp only [lowMemCost, wrHeld]; omega
    exact_mod_cast this
  have hn : (0 : ℝ) < numLeaves t := by exact_mod_cast one_le_numLeaves t
  have hpow : (numLeaves t : ℝ) ^ (3 / 2 : ℝ) = numLeaves t * Real.sqrt (numLeaves t) := by
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hn,
      Real.rpow_one]
  have hs : Real.sqrt (2 * numLeaves t) ≤ 2 * Real.sqrt (numLeaves t) := by
    calc Real.sqrt (2 * numLeaves t) ≤ Real.sqrt (4 * numLeaves t) :=
          Real.sqrt_le_sqrt (by linarith)
      _ = 2 * Real.sqrt (numLeaves t) := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
  have hkn : (0 : ℝ) ≤ k * numLeaves t := by positivity
  have := mul_le_mul_of_nonneg_left (h3.trans hs) hkn
  rw [hpow]
  nlinarith

omit [Fintype X] [DecidableEq X] in
/-- **With the children ordered by size** (`supp:lowmem`), the stack holds at most `log₂ n + 1`
matrices and the memory-saving variant takes at most `12 n k + n k log₂ n` operations per placement:
the bounds the paper states, `O(k log n)` memory on the stack and `O(n² k log n)` time for
Algorithm 1. -/
theorem sizeOrder_held_le (k : ℕ) (t : GeneTree X) :
    (wrHeldBy sizeFirst t : ℝ) ≤ Real.logb 2 (numLeaves t) + 1 ∧
      (lowMemCostBy sizeFirst k t : ℝ) ≤
        12 * k * numLeaves t + k * numLeaves t * Real.logb 2 (numLeaves t) := by
  have hh := cost_size_held t
  have hlog : (Nat.log 2 (numLeaves t) : ℝ) ≤ Real.logb 2 (numLeaves t) := by
    simpa using Real.natLog_le_logb (numLeaves t) 2
  have hhR : (wrHeldBy sizeFirst t : ℝ) ≤ Nat.log 2 (numLeaves t) := by exact_mod_cast hh
  refine ⟨by linarith, ?_⟩
  have h1 := cost_lowMem_le sizeFirst k t
  have h2 := cost_wrCost_add k t
  have h3 : lowMemCostBy sizeFirst k t ≤
      12 * numLeaves t * k + k * (numLeaves t * Nat.log 2 (numLeaves t)) := by
    have := Nat.mul_le_mul_left k (Nat.mul_le_mul_left (numLeaves t) hh)
    omega
  have h4 : (lowMemCostBy sizeFirst k t : ℝ) ≤
      12 * numLeaves t * k + k * (numLeaves t * Nat.log 2 (numLeaves t)) := by
    exact_mod_cast h3
  have hk : (0 : ℝ) ≤ k * numLeaves t := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hlog hk]

end Caster
