module

public import Caster.Scoring
public import Caster.Consistency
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
  it exists.
* `placement_tripartitions` (`supp:alg1`): the categories (a), (b) of p. S6 and their number.
* `order_matters` (`main:greedy-infinite`): with finitely many sites the order of the species can
  change the tree.
* `theorem2_site`, `theorem2_pair` (`thm2`, `main:greedy-infinite`): in every order, the tree
  built by Algorithm 1, and the tree the search returns, is the species tree with probability
  tending to one.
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

/-- Two rooted trees display the same quartet trees: they have the same unrooted tree. -/
def SameQuartets (R R' : Finset (Finset X)) : Prop := ∀ s, Displays R s ↔ Displays R' s

/-- **A run of Algorithm 1** placing the species of the list `l` in its order: `IsGreedyRun w M l
L R` when `R` is a rooted binary tree on the species `L` of `l` that the run can reach. It starts
from a tree on the first three species (line 3); each placement (lines 4-9) reroots the current
tree at a leaf (any rooted binary tree with the same quartet trees whose root has a leaf as a
child), fills the table, and takes a tree that the dynamic program returns under some rule for
breaking ties. -/
inductive IsGreedyRun {ι : Type*} [Fintype ι] (w : ι → α → α → α → α → ℝ) (M : ι → X → α) :
    List X → Finset X → Finset (Finset X) → Prop
  | start {x y z : X} {R : Finset (Finset X)} (hd : [x, y, z].Nodup)
      (hR : IsBinaryClusterTree univ {x, y, z} R) : IsGreedyRun w M [x, y, z] {x, y, z} R
  | step {l : List X} {LS : Finset X} {R R' O : Finset (Finset X)} {a : X}
      (h : IsGreedyRun w M l LS R) (ha : a ∉ LS) (hR' : IsBinaryClusterTree univ LS R')
      (hsame : SameQuartets R R') (hleaf : ∃ x ∈ LS, {x} ∈ childClusters R' LS)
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
  sorry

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
  sorry

/-- **The final dynamic program has an output** (`main:alg2`) whenever some greedy tree is a binary tree on all
the species: its tripartitions are in the table. -/
theorem exists_alg2_output {ι : Type*} [Fintype ι] (w : ι → α → α → α → α → ℝ) (M : ι → X → α)
    {r : ℕ} (𝒯 : Fin r → Finset (Finset X)) (i : Fin r) (hT : IsBinaryTree (𝒯 i)) (a : X) :
    ∃ O, IsDPTraceback (finalTable w M 𝒯) univ (univ.erase a) O := by
  sorry

/-- **The tripartitions of a placement** (`supp:alg1`, p. S6): placing `a` on the rooted binary tree
`R` on the species `L_S`, every tripartition that the table records is, up to the order of its
parts, either that of a node `U` of `R` with children `A`, `B` with `a` added to one part,
`(A ∪ {a}|B|L_S - U)`, `(A|B ∪ {a}|L_S - U)`, `(A|B|(L_S - U) ∪ {a})` (category (a)), or that of the
new node above a node `V`, `(V|{a}|L_S - V)` (category (b), which the paper writes `(P₁ ∪ P₂|{a}|P₃)`
and `(P₁|{a}|P₂ ∪ P₃)`); "there are only `O(n)` such tripartitions": at most `5 |L_S|`. -/
theorem placement_tripartitions {LS : Finset X} {R : Finset (Finset X)}
    (hR : IsBinaryClusterTree univ LS R) {a : X} (ha : a ∉ LS) :
    (∀ t ∈ placeEntries R LS {a},
      (∃ U ∈ R, ∃ A ∈ childClusters R U, ∃ B ∈ childClusters R U, A ≠ B ∧
        ({t.1, t.2.1, t.2.2} : Finset (Finset X)) ∈
          ({{A ∪ {a}, B, LS \ U}, {A, B ∪ {a}, LS \ U}, {A, B, (LS \ U) ∪ {a}}} :
            Finset (Finset (Finset X)))) ∨
      ∃ V ∈ R, ({t.1, t.2.1, t.2.2} : Finset (Finset X)) = {V, {a}, LS \ V}) ∧
    (placeEntries R LS {a}).card ≤ 5 * LS.card := by
  sorry

/-- **With finitely many sites the order matters** (`main:greedy-infinite`, main text p. 8: "with a finite number of sites,
different orders can produce different suboptimal topologies"): there are columns, weights and two
orders of the species for which Algorithm 1 builds trees with different unrooted topologies. -/
theorem order_matters :
    ∃ (L : ℕ) (M : Fin L → Fin 5 → Nucleotide) (l₁ l₂ : List (Fin 5)) (R₁ R₂ : Finset (Finset (Fin 5))),
      IsGreedyRun (fun _ => jcWeight) M l₁ univ R₁ ∧ IsGreedyRun (fun _ => jcWeight) M l₂ univ R₂ ∧
        unroot R₁ ≠ unroot R₂ := by
  sorry

/-- **Theorem 2** (`thm2`, `main:greedy-infinite`), for CASTER-site. Under the model of Theorem 1,
for every order of the species and every finite family of orders, with probability tending to
one as the number of genes grows, every tree that Algorithm 1 can build in that order is the
species tree, and so is every tree that the search returns. -/
theorem theorem2_site {σ : SpeciesTree X} (hσ : σ.IsBinary) (hX : 4 ≤ Fintype.card X)
    {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} {ρ : Ω' → MSCRateField X}
    {s : Ω' → SiteScheme} (hρ : IsRateLaw ν ρ) (hs : IsSiteSchemeLaw s)
    {r : ℕ} (hr : 0 < r) (ls : Fin r → List X) (hls : ∀ i, (ls i).Nodup ∧ (ls i).toFinset = univ) :
    Tendsto (fun k => Measure.infinitePi (fun _ : ℕ => siteGeneLaw σ ν ρ s)
        {g | (∀ i R, IsGreedyRun (fun j : Fin k => (s (g j).1.2).w) (fun j => (g j).2) (ls i)
              univ R → unroot R = unroot σ.clusters) ∧
            ∀ T, IsCasterOutput (fun j : Fin k => (s (g j).1.2).w) (fun j => (g j).2) ls T →
              T = unroot σ.clusters}) atTop (𝓝 1) := by
  sorry

/-- **Theorem 2** (`thm2`), for CASTER-pair. -/
theorem theorem2_pair {σ : SpeciesTree X} (hσ : σ.IsBinary) (hX : 4 ≤ Fintype.card X)
    {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} {ρ : Ω' → MSCRateField X}
    {s : Ω' → PairScheme} (hρ : IsRateLaw ν ρ) (hs : IsPairSchemeLaw s)
    {r : ℕ} (hr : 0 < r) (ls : Fin r → List X) (hls : ∀ i, (ls i).Nodup ∧ (ls i).toFinset = univ) :
    Tendsto (fun k => Measure.infinitePi (fun _ : ℕ => pairGeneLaw σ ν ρ s)
        {g | (∀ i R, IsGreedyRun (fun j : Fin k => (s (g j).1.2).w) (fun j => (g j).2) (ls i)
              univ R → unroot R = unroot σ.clusters) ∧
            ∀ T, IsCasterOutput (fun j : Fin k => (s (g j).1.2).w) (fun j => (g j).2) ls T →
              T = unroot σ.clusters}) atTop (𝓝 1) := by
  sorry

end Caster
