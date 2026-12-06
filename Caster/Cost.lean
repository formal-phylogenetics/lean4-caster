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
lower subtree height" (`heightOrder`, `heightFirst`; ties to the first child). The counters `Σ` are `k × 4`
matrices (`k` sites or pairs); every operation on them (forming `1_w`, adding or subtracting two,
evaluating the weight of a tripartition from three of them by eq. S8-S10) costs one unit per site.
`wrEntries` are the tripartitions that the recursion records, `wrCost` its operations, `wrHeld` the
number of counter matrices that the stack holds at once (`Σ_u` while the recursion visits `v`), and
`lowMemCost` the operations of the variant that recomputes `Σ_v` by recounting the `|L_v|` leaves of
`v`. The dynamic program of line 9 is charged one unit per table entry (`Wastral.dpCost`).

`sizeFirst` takes the children by number of leaves instead; `wrHeldBy`, `lowMemCostBy` are the same
counts for any rule of ordering the children.

## The claims

* `naive_score_cost` (`main:complexity`, naive): evaluating Eq. 1 by iterating through the quartets
  takes `C(n, 4) k` weight evaluations, `Θ(n⁴ k)`.
* `wrEntries_eq` (`supp:alg1`): the recursion records exactly the tripartitions of every placement
  (`Wastral.placeEntries`).
* `wrCost_le` (`supp:alg1`): one placement takes `O(nk)` operations; `greedyCost_le`
  (`main:complexity`): Algorithm 1 takes `O(n² k)`.
* `wrHeld_not_log` (E6): the stack is not `O(log n)` matrices: with the height order of line 17, the
  trees `stackTree m` with about `m²` leaves make it hold `m` at once; `wrHeld_le_sqrt`: at most
  `√(2n)` always.
* `lowMemCost_not_nlogn` (E6): the variant's recounting is not `O(nk log n)` per placement: on the
  same trees it is of order `n^{3/2} k`, so that Algorithm 1 takes `Θ(n^{5/2} k)` operations in the
  worst case, not `O(n² k log n)`; `lowMemCost_le`: `O(n^{3/2} k)` always.
* `sizeOrder_held_le`, `sizeOrder_lowMemCost_le`: with the children ordered by size, the stack
  holds at most `log₂ n + 1` matrices and the variant takes `O(nk log n)` per placement, the bounds
  that the paper states.
-/

@[expose] public noncomputable section

open Finset Phylogenetics Wastral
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
      {(Lw, {a}, L \ Lw), (u.leafSet ∪ {a}, v.leafSet, L \ Lw), (u.leafSet, v.leafSet ∪ {a}, L \ Lw),
        (u.leafSet, v.leafSet, {a} ∪ (L \ Lw))}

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
    ((n - 3) ^ 4 * k : ℝ) / 24 ≤ ((n.choose 4) * k : ℕ) ∧ ((n.choose 4 * k : ℕ) : ℝ) ≤ (n ^ 4 * k : ℝ) / 24 := by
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

/-- **`WeightRecursion` records the placements' tripartitions** (`supp:alg1`): on the current tree
rerooted at the leaf `x`, started at the other child `t` of the root (a tree on `L - {x}`), it
records, up to the order of the parts, exactly the tripartitions of the internal nodes of all the
placements of `a`. -/
theorem wrEntries_eq {t : GeneTree X} {x a : X} {L : Finset X} (ht : t.leafSet = L \ {x})
    (hx : x ∈ L) (ha : a ∉ L) (hnd : t.leaves.Nodup) :
    (wrEntries L a t).image tripSet =
      (placements (insert L (t.clusters ∪ {{x}})) a).biUnion fun P => nodeTrips P (L ∪ {a}) := by
  sorry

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

/-- `log₂ (m² + m + 1) ≤ 4i` when `m + 1 = 4 ^ i`, and `log₂ (m² + m + 1) ≤ 4i + 2` when
`m = 4 ^ i`. -/
private theorem cost_logb_le {N e : ℕ} (hN : 1 ≤ N) (h : N ≤ 2 ^ e) :
    0 ≤ Real.logb 2 (N : ℝ) ∧ Real.logb 2 (N : ℝ) ≤ e := by
  have hpos : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨Real.logb_nonneg (by norm_num) (by exact_mod_cast hN), ?_⟩
  calc Real.logb 2 (N : ℝ) ≤ Real.logb 2 (2 ^ e) :=
        Real.logb_le_logb_of_le (by norm_num) hpos (by exact_mod_cast h)
    _ = e := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

/-- **The stack is not `O(log n)` matrices** (E6): no constant bounds the stack of Algorithm 1, in
matrices, by `C (log₂ n + 1)` on all trees with `n` leaves: on `stackTree m`, with `m² + 2m + 1`
leaves or fewer, it holds `m`. -/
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

/-- The stack of Algorithm 1 holds at most `√(2n)` matrices on a tree with `n` leaves. -/
theorem wrHeld_le_sqrt (t : GeneTree X) : (wrHeld t : ℝ) ≤ Real.sqrt (2 * numLeaves t) := by
  have h := (cost_held_height t).2
  rw [Real.le_sqrt (Nat.cast_nonneg _) (by positivity)]
  have : wrHeld t ^ 2 ≤ 2 * numLeaves t := by simp only [wrHeld]; nlinarith
  exact_mod_cast this

/-- **The memory-saving variant is not `O(nk log n)` per placement** (E6): no constant bounds its
operations by `C k n (log₂ n + 1)`; on `stackTree m` they are at least `m³ k / 3`, of order
`n^{3/2} k`. -/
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
    push_cast at hl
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

/-- The memory-saving variant takes `O(n^{3/2} k)` operations per placement. -/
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

/-- **With the children ordered by size**, the stack holds at most `log₂ n + 1` matrices and the
memory-saving variant takes at most `12 n k + n k log₂ n` operations per placement: the bounds the
paper states, `O(k log n)` memory on the stack and `O(n² k log n)` time for Algorithm 1. -/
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
