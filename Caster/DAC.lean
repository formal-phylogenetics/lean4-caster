module

public import Caster.Search
public import Caster.Cost
public import Wastral.Algorithm.DAC

/-!
# CASTER's two-step search and its running time

Zhang, Nielsen, Mirarab (2025), supplementary p. S10 (`supp:dac`): "Because this time complexity
can be problematic for large n, we further reduce the running time for n ≥ 200, using weighted
ASTRAL's divide-and-conquer (i.e., two-step) approach. Instead of placing taxon one at a time, we
first build a guide tree with a small subset of taxa and divide the rest of the taxa into clusters
by placing them on this tree. Then, taxa in each cluster are added sequentially onto a separate
copy of the guide tree, and the inferred species tree is then obtained by merging all guide trees
without any extra computation. By making subsets limited to size O(√n) in expectation, we
guarantee that this approach terminates in O(n^{1.5+ε} k) time."

Some proofs are adapted from Wastral/Algorithm/DAC.lean of lean4-wastral (commit f3f51d3,
Apache-2.0).

## The algorithm

The two-step approach is weighted ASTRAL's Algorithm S3 (Zhang and Mirarab 2022; lean4-wastral,
`Wastral.twoStepPlacement`), with CASTER's placements: a placement (`IsPlacement`) is a step of
Algorithm 1 (`IsGreedyRun`), which reroots the tree at a leaf and takes a tree that the dynamic
program returns on CASTER's table, under any rule for breaking ties. A run on the subsample `T`
(`IsDACRun`):

* the subsample keeps each species independently with probability `1/√n`
  (`Wastral.subsampleProb`), as line 4 of Algorithm S3 does: it has `√n` species in expectation;
* the guide tree `G` is a tree that Algorithm 1 can build on `T`, in some order (`IsGreedyRun`);
* each other species is placed on `G` (`IsPlacement`), and the species are grouped by the edge of
  `G` on which they land: the cluster `C_e` of the edge `e`;
* the species of each `C_e` are placed one by one onto a copy `S_e` of `G` (`IsClusterRun`); as in
  lines 15-20 of Algorithm S3, a species that lands on an edge whose restriction to `T` is an edge
  of `G` other than `e` is an orphan, and is not added;
* the copies are merged one edge after the other (`IsMergeSeq`, with `Wastral.IsMergeOf`; line 21);
* the orphans are placed one by one on the merged tree (`IsPlaceRun`; lines 22-23).

CASTER's description and Algorithm S3 differ, and the formalization follows CASTER: CASTER makes
one round, with one subsample and one guide tree, where Algorithm S3 makes `r` rounds; CASTER's
output is the merged tree (with the orphans placed), where Algorithm S3 ends with a dynamic program
over the tripartitions of all the rounds (line 27); and CASTER's guide tree is built by Algorithm 1
in one order, where Algorithm S3 builds its backbone by `NaivePlacement` over `⌈√n⌉` orders. On a
subsample of fewer than three species Algorithm 1 builds no tree, and there is no run.

## The cost

A placement on a tree with `t` species costs `placeCost t k` for `k` sites, the cost that
`greedyCost` charges for each placement of Algorithm 1 (`greedyCost_eq_sum_placeCost`). The cost
of a run is the sum of the costs of its placements: those that build the guide tree
(`greedyCost |T| k`), the placement of each other species on `G`, the placements onto the copies,
orphans included, and the placements of the orphans on the merged tree. The merge is not charged:
the paper merges "without any extra computation", and lean4-wastral does not charge it either.

## The claims

* `dac_cost` (`supp:dac`): under condition (6) of weighted ASTRAL's Theorem 5 for a binary tree
  `S*` (the summed weights of each quartet tree of `S*` exceed those of its two alternatives), for
  all `ε, δ > 0` and all large `n`, every run costs at most `C n^{1.5+ε} (k + 1)` with probability
  at least `1 - δ` over the subsample.
* `dac_cost_unconditional_false` (`supp:dac`): the paper states the bound with no condition, but
  the guarantee needs condition (6) (placements that agree with one tree), and without it the
  statement of `dac_cost` is false. With constant columns every placement is a tie; a run can then
  put all the species outside the subsample in one cluster and grow one copy with them, at a cost
  of order `n² k`.

## Proofs

`dac_cost` follows the proof of weighted ASTRAL's Theorem 5 (`Wastral.twoStepPlacement_cost`),
with CASTER's placements in place of `Place`:

* under (6), the conclusion of Theorem 1 holds on every set of species
  (`Wastral.quartetSupport_restrictWeight_lt`), so the guide tree and every placement agree with
  `S*` (`search_isGreedyRun_agrees`; `greedy_placement` and `Wastral.exists_place_agrees`);
* hence there are no orphans (the argument of `Wastral.not_mem_erase_edgesOf`), and each cluster
  `C_e` lies in a set `C_{u,v}` of the species hanging from the path of `S*` between two nodes,
  disjoint from the subsample (`Wastral.exists_pathSpecies_eq`; the argument of
  `Wastral.dacRound_groups_eq_pathSpecies`);
* Proposition 8 (`Wastral.subsampleProb_exists_pathSpecies_le_exp`): with probability at least
  `1 - 4/n`, every `C_{u,v}` disjoint from the subsample has fewer than `3 √n log n` species; and
  the subsample has fewer than `√n / η` species with probability at least `1 - η`
  (`Wastral.subsampleProb_card_ge_le`, Markov's inequality);
* on these events the cost is at most `13 (K² + 2K + 4) n^{1.5} (log n + 1) (k + 1)` with
  `K = 1/η`, and `log n + 1 ≤ n^ε` for large `n` (`Wastral.eventually_log_add_one_sq_le_rpow`).

`dac_cost_unconditional_false`: with one constant column and the JC69 weights every entry of the
table is `0`, so every tree of the search space of the dynamic program is one that it returns
under some rule for breaking ties (`IsDPTraceback`), and every placement is in that search space
(`Wastral.isTableTree_of_mem_placements`). The run that always places the new species above the
root builds the guide tree, puts every other species on the edge at the root of `G`, and grows one
copy with all of them, at a cost of at least `n (n - 1) / 4` when the subsample has at most `n/2`
species. The subsample has at least four and fewer than `n/2` species with probability tending to
one (`Wastral.subsampleProb_card_lt_four_le`, `Wastral.subsampleProb_card_ge_le`).
-/

@[expose] public noncomputable section

open Finset Phylogenetics Phylogenetics.Nucleotide Wastral Filter Topology
open PhyloAstral (place)
open scoped Classical

namespace Caster

variable {X : Type*} [Fintype X] [DecidableEq X] {α : Type*}

/-! ### The cost of a placement -/

/-- **The cost of one placement**: placing a species on a tree with `t` species, for `k` sites,
forms `Σ` (`t k`), runs `WeightRecursion` on the tree rerooted at a leaf, with `t - 1` leaves below
the root (`12 (t - 1) k`, `wrCost_le`), and runs the dynamic program over its table of at most
`4 t` entries. -/
def placeCost (t k : ℕ) : ℕ := t * k + 12 * (t - 1) * k + 4 * t

/-- Algorithm 1 on `n` species charges `placeCost t k` for the placement on the tree with `t`
species, `t = 3, …, n - 1`. -/
theorem greedyCost_eq_sum_placeCost (n k : ℕ) :
    greedyCost n k = ∑ t ∈ Finset.Ico 3 n, placeCost t k := by
  unfold greedyCost
  rw [show (4 : ℕ) = 3 + 1 from rfl, ← Finset.sum_Ico_add']
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [placeCost, Nat.add_sub_cancel]
  rw [show t + 1 - 2 = t - 1 by omega]

/-- The cost of a placement grows with the tree. -/
theorem placeCost_mono {t t' : ℕ} (h : t ≤ t') (k : ℕ) : placeCost t k ≤ placeCost t' k := by
  unfold placeCost
  have h1 : t * k ≤ t' * k := Nat.mul_le_mul_right _ h
  have h2 : 12 * (t - 1) * k ≤ 12 * (t' - 1) * k :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  omega

/-- One placement on a tree with `t` species costs at most `13 t (k + 1)`. -/
theorem placeCost_le (t k : ℕ) : placeCost t k ≤ 13 * t * (k + 1) := by
  unfold placeCost
  have h : 12 * (t - 1) * k ≤ 12 * t * k :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  nlinarith

/-- One placement on a tree with `t` species costs at least `t k`. -/
theorem le_placeCost (t k : ℕ) : t * k ≤ placeCost t k := by
  unfold placeCost
  omega

/-! ### Runs -/

section Runs

variable {ι : Type*} [Fintype ι] (w : ι → α → α → α → α → ℝ) (M : ι → X → α)

/-- **One placement** (Algorithm 1, lines 4-9), as a step of `IsGreedyRun` makes it: the species
`a ∉ L_S` is placed on the rooted binary tree `R` on `L_S`, rerooted at a leaf as `R'` (a rooted
binary tree on `L_S` with the same quartet trees on `L_S`, whose root has a leaf as a child), and
`O` is a tree that the dynamic program returns on the table of `WeightRecursion`, under some rule
for breaking ties. The edge `e` is the edge on which `a` lands: `edgeAt R' L_S U`
(`Wastral.edgeAt`), for the node `U` of `R'` above which `O` places `a` (`Wastral.attachNode`). -/
def IsPlacement (LS : Finset X) (R : Finset (Finset X)) (a : X) (O e : Finset (Finset X)) :
    Prop :=
  a ∉ LS ∧ ∃ R', IsBinaryClusterTree univ LS R' ∧ Agrees R LS R' ∧
    (∃ x ∈ LS, {x} ∈ childClusters R' LS) ∧
    IsDPTraceback (casterTable w M R' LS a) (LS ∪ {a}) (LS ∪ {a}) O ∧
    e = edgeAt R' LS (attachNode O {a})

/-- **Growing the copy `S_e` of the guide tree** (Algorithm S3, lines 13-20). The guide tree `G`
is on the subsample `T`. From the tree `S` on `L`, the species of the list are placed one by one
(`IsPlacement`). A species that lands on an edge whose restriction to `T` is an edge of `G` other
than `e` is an orphan: it joins the list of orphans, and the tree does not change. Otherwise the
tree becomes the output of the placement. `IsClusterRun w M T G e L S l L' S' o c`: the run
reaches the tree `S'` on `L'`, with the orphans `o`, at the cost `c`, a placement on a tree with
`t` species costing `placeCost t k` for `k` sites. -/
inductive IsClusterRun {ι : Type*} [Fintype ι] (w : ι → α → α → α → α → ℝ) (M : ι → X → α)
    (T : Finset X) (G : Finset (Finset X)) (e : Finset (Finset X)) :
    Finset X → Finset (Finset X) → List X → Finset X → Finset (Finset X) → List X → ℕ → Prop
  | nil {L : Finset X} {S : Finset (Finset X)} : IsClusterRun w M T G e L S [] L S [] 0
  | keep {L L' : Finset X} {S O S' e' : Finset (Finset X)} {a : X} {l o : List X} {c : ℕ}
      (h : IsPlacement w M L S a O e') (hk : restrictEdge e' T ∉ (edgesOf G T).erase e)
      (hrest : IsClusterRun w M T G e (L ∪ {a}) O l L' S' o c) :
      IsClusterRun w M T G e L S (a :: l) L' S' o (placeCost L.card (Fintype.card ι) + c)
  | orphan {L L' : Finset X} {S O S' e' : Finset (Finset X)} {a : X} {l o : List X} {c : ℕ}
      (h : IsPlacement w M L S a O e') (ho : restrictEdge e' T ∈ (edgesOf G T).erase e)
      (hrest : IsClusterRun w M T G e L S l L' S' o c) :
      IsClusterRun w M T G e L S (a :: l) L' S' (a :: o) (placeCost L.card (Fintype.card ι) + c)

/-- **Placing species one by one** onto a tree (Algorithm S3, lines 22-23, for the orphans):
`IsPlaceRun w M L S l L' S' c`: from the tree `S` on `L`, placing the species of the list in its
order (`IsPlacement`) reaches the tree `S'` on `L'` at the cost `c`. -/
inductive IsPlaceRun {ι : Type*} [Fintype ι] (w : ι → α → α → α → α → ℝ) (M : ι → X → α) :
    Finset X → Finset (Finset X) → List X → Finset X → Finset (Finset X) → ℕ → Prop
  | nil {L : Finset X} {S : Finset (Finset X)} : IsPlaceRun w M L S [] L S 0
  | cons {L L' : Finset X} {S O S' e' : Finset (Finset X)} {a : X} {l : List X} {c : ℕ}
      (h : IsPlacement w M L S a O e') (hrest : IsPlaceRun w M (L ∪ {a}) O l L' S' c) :
      IsPlaceRun w M L S (a :: l) L' S' (placeCost L.card (Fintype.card ι) + c)

end Runs

/-- **The merge** (Algorithm S3, line 21): `IsMergeSeq Se Le L S es L' S'`: from the tree `S` on
`L`, for each edge `e` of the list in turn, the tree becomes a merge (`Wastral.IsMergeOf`) of the
copy `Se e` on the species `Le e` and the tree so far, and the merge of the whole list is `S'` on
`L'`. -/
inductive IsMergeSeq (Se : Finset (Finset X) → Finset (Finset X))
    (Le : Finset (Finset X) → Finset X) :
    Finset X → Finset (Finset X) → List (Finset (Finset X)) → Finset X → Finset (Finset X) → Prop
  | nil {L : Finset X} {S : Finset (Finset X)} : IsMergeSeq Se Le L S [] L S
  | cons {L L' : Finset X} {S S' S'' e : Finset (Finset X)} {es : List (Finset (Finset X))}
      (h : IsMergeOf S' (Se e) (Le e) S L) (hrest : IsMergeSeq Se Le (Le e ∪ L) S' es L' S'') :
      IsMergeSeq Se Le L S (e :: es) L' S''

/-- **A run of CASTER's two-step search** on the subsample `T`, which returns the tree `S` at the
cost `c` (`k` sites, `k = Fintype.card ι`):

* the guide tree `G` is a tree that Algorithm 1 can build on `T` in the order of a list `l`
  (`IsGreedyRun`), at the cost `greedyCost |T| k`;
* each species `x ∉ T` is placed on `G` (`IsPlacement`) and lands on the edge `edge x`, at the
  cost `placeCost |T| k`;
* for each edge `e` of `G`, the cluster `C_e` (the species `x ∉ T` with `edge x = e`), listed in
  some order `ord e`, is placed one by one onto a copy of `G` (`IsClusterRun`), which gives the
  tree `Se e` on `Le e`, the orphans `orph e` and the cost `ce e`;
* the copies are merged in the order of a list `es` of the edges of `G` (`IsMergeSeq`), which
  gives the tree `Mg` on `Lm`;
* the orphans, in some order, are placed one by one on `Mg` (`IsPlaceRun`), which gives `S` at the
  cost `co`.

The cost `c` is the sum of the costs of all the placements. The choices left open (the order of
the guide tree, the rerootings, the ties of the dynamic program, the orders of the clusters, of the
merges and of the orphans, and the merged trees) give many runs on one subsample; the bounds below
are on every run. Algorithm 1 starts from three species, so on a subsample of fewer than three
species there is no run. -/
def IsDACRun {ι : Type*} [Fintype ι] (w : ι → α → α → α → α → ℝ) (M : ι → X → α) (T : Finset X)
    (S : Finset (Finset X)) (c : ℕ) : Prop :=
  ∃ (l : List X) (G : Finset (Finset X)), IsGreedyRun w M l T G ∧
  ∃ edge : X → Finset (Finset X), (∀ x ∉ T, ∃ O, IsPlacement w M T G x O (edge x)) ∧
  ∃ (ord : Finset (Finset X) → List X) (Le : Finset (Finset X) → Finset X)
    (Se : Finset (Finset X) → Finset (Finset X)) (orph : Finset (Finset X) → List X)
    (ce : Finset (Finset X) → ℕ),
    (∀ e ∈ edgesOf G T, (ord e).Nodup ∧ (∀ x, x ∈ ord e ↔ x ∉ T ∧ edge x = e) ∧
      IsClusterRun w M T G e T G (ord e) (Le e) (Se e) (orph e) (ce e)) ∧
  ∃ (es : List (Finset (Finset X))) (Lm : Finset X) (Mg : Finset (Finset X)),
    es.Nodup ∧ es.toFinset = edgesOf G T ∧ IsMergeSeq Se Le T G es Lm Mg ∧
  ∃ (os : List X) (L' : Finset X) (co : ℕ), os.Perm (es.flatMap orph) ∧
    IsPlaceRun w M Lm Mg os L' S co ∧
    c = greedyCost T.card (Fintype.card ι) + (univ \ T).card * placeCost T.card (Fintype.card ι) +
      ∑ e ∈ edgesOf G T, ce e + co

/-! ### Sizes and costs of runs -/

section Costs

variable {ι : Type*} [Fintype ι] {w : ι → α → α → α → α → ℝ} {M : ι → X → α}

/-- Algorithm 1 builds trees on at least three species. -/
private theorem dac_three_le_card {l : List X} {L : Finset X} {R : Finset (Finset X)}
    (h : IsGreedyRun w M l L R) : 3 ≤ L.card := by
  induction h with
  | @start x y z R hd hR =>
    have h3 : ([x, y, z].toFinset).card = 3 := by rw [List.toFinset_card_of_nodup hd]; rfl
    have he : ([x, y, z].toFinset) = {x, y, z} := by simp
    rw [← he, h3]
  | step h ha hR' hsame hleaf hO ih =>
    exact ih.trans (card_le_card subset_union_left)

/-- A run onto a copy, from a tree on `L`, places each species of its list `l` on a tree with at
most `|L| + |l|` species, so it costs at most `|l| placeCost (|L| + |l|) k`. -/
private theorem dac_clusterRun_cost_le {T : Finset X} {G : Finset (Finset X)}
    {e : Finset (Finset X)} {L L' : Finset X} {S S' : Finset (Finset X)} {l o : List X} {c : ℕ}
    (h : IsClusterRun w M T G e L S l L' S' o c) :
    c ≤ l.length * placeCost (L.card + l.length) (Fintype.card ι) := by
  induction h with
  | nil => simp
  | @keep L L' S O S' e' a l o c hp hk hrest ih =>
    have h1 : (L ∪ {a}).card ≤ L.card + 1 := (card_union_le _ _).trans (by simp)
    have h2 : placeCost ((L ∪ {a}).card + l.length) (Fintype.card ι) ≤
        placeCost (L.card + (a :: l).length) (Fintype.card ι) :=
      placeCost_mono (by simp only [List.length_cons]; omega) _
    have h3 : placeCost L.card (Fintype.card ι) ≤
        placeCost (L.card + (a :: l).length) (Fintype.card ι) := placeCost_mono (by omega) _
    have h4 := ih.trans (Nat.mul_le_mul_left l.length h2)
    simp only [List.length_cons] at h3 h4 ⊢
    rw [Nat.succ_mul]
    omega
  | @orphan L L' S O S' e' a l o c hp ho hrest ih =>
    have h2 : placeCost (L.card + l.length) (Fintype.card ι) ≤
        placeCost (L.card + (a :: l).length) (Fintype.card ι) :=
      placeCost_mono (by simp only [List.length_cons]; omega) _
    have h3 : placeCost L.card (Fintype.card ι) ≤
        placeCost (L.card + (a :: l).length) (Fintype.card ι) := placeCost_mono (by omega) _
    have h4 := ih.trans (Nat.mul_le_mul_left l.length h2)
    simp only [List.length_cons] at h3 h4 ⊢
    rw [Nat.succ_mul]
    omega

end Costs

/-! ### Condition (6): every placement agrees with `S*` -/

section Condition6

variable {ι : Type*} [Fintype ι] {w : ι → α → α → α → α → ℝ} {M : ι → X → α}
  {Sstar : Finset (Finset X)}

/-- **Theorem 1's conclusion from condition (6)** (proof of weighted ASTRAL's Theorem 5: "From
the inequality (6), we can trivially deduct that `S*` is the species tree topology that maximizes
the weighted quartet score"): on every set `L` of species, a rooted binary tree that does not
agree with `S*` on `L` scores less than every tree agreeing with it. -/
private theorem dac_thm1 (hS : IsBinaryTree Sstar)
    (h6 : Condition6 (fun q => ∑ j, quartetWeight (w j) q (M j)) Sstar) :
    ∀ L R P, IsBinaryClusterTree univ L R → Agrees P L Sstar → ¬ Agrees R L Sstar →
      rootedScore w M L R < rootedScore w M L P := by
  intro L R P hR hP hn
  rw [search_rootedScore_eq, search_rootedScore_eq, quartetSupport_restrictWeight_congr hP]
  have hRu : ∀ s s', Displays R s → Displays R s' → s.taxa = s'.taxa → s = s' :=
    fun _ _ h h' e => Phylogenetics.displays_eq_of_nested_or_disjoint hR.laminar h h' e
  exact (quartetSupport_restrictWeight_lt
    (fun q hq h4 => exists_displays_of_isBinaryClusterTree hR hq h4) hRu
    (fun q _ h4 => hS.exists_displays h4)
    (fun s s' h h' e => hS.isUnrootedTree.displays_unique h h' e)
    (fun s _ hs r hr => h6 s hs r hr)).2 (exists_of_not_agrees hS hRu hn)

variable (hw : ∀ j, IsQuartetSymmetric (w j)) (hS : IsBinaryTree Sstar)
  (hthm1 : ∀ L R P, IsBinaryClusterTree univ L R → Agrees P L Sstar → ¬ Agrees R L Sstar →
    rootedScore w M L R < rootedScore w M L P)
include hw hS hthm1

/-- **A placement under (6)**: on a tree agreeing with `S*`, a placement puts the species above a
node `U` of the rerooted tree `R`, lands on the edge above `U`, and agrees with `S*` (the proof of
`search_isGreedyRun_agrees`). -/
private theorem dac_placement_spec {L : Finset X} {S O e : Finset (Finset X)} {a : X}
    (hSS : Agrees S L Sstar) (h : IsPlacement w M L S a O e) :
    a ∉ L ∧ ∃ R U, IsBinaryClusterTree univ L R ∧ Agrees R L Sstar ∧ U ∈ R ∧ O = place R U a ∧
      e = edgeAt R L U ∧ IsBinaryClusterTree univ (L ∪ {a}) O ∧ Agrees O (L ∪ {a}) Sstar := by
  obtain ⟨ha, R, hR, hsame, -, hO, he⟩ := h
  have hRS : Agrees R L Sstar := fun s hs => (hsame s hs).symm.trans (hSS s hs)
  obtain ⟨hmem, hopt⟩ := greedy_placement hw M hR ha hO
  obtain ⟨U, hU, rfl⟩ := mem_image.1 hmem
  have hY : L ∪ {a} = insert a L := union_singleton a L
  have hbin : IsBinaryClusterTree univ (L ∪ {a}) (place R U a) :=
    hY ▸ isBinaryClusterTree_place_insert hR hU ha
  refine ⟨ha, R, U, hR, hRS, hU, rfl, by rw [he, attachNode_place_of_mem hR hU ha], hbin, ?_⟩
  by_contra hnot
  obtain ⟨U', hU'R, hU'⟩ := exists_place_agrees hS hR ha hRS
  have hlt := hthm1 _ _ _ hbin (hY ▸ hU') hnot
  have hle := hopt _ (mem_image_of_mem _ hU'R)
  linarith

/-- **No orphan** (the argument of `Wastral.not_mem_erase_edgesOf`). Under (6), let the species
`a` land on the edge `e` of the guide tree `G` (on `T`, agreeing with `S*`), and on the edge `e'`
of a tree `S` on `L ⊇ T` agreeing with `S*`. Then the restriction of `e'` to `T` is not an edge of
`G` other than `e`. -/
private theorem dac_not_orphan {T L : Finset X} {G S O₁ O₂ e e' : Finset (Finset X)} {a : X}
    (hG : IsBinaryClusterTree univ T G) (hGS : Agrees G T Sstar) (hT : 2 ≤ T.card)
    (h₁ : IsPlacement w M T G a O₁ e) (hSS : Agrees S L Sstar) (hTL : T ⊆ L)
    (h₂ : IsPlacement w M L S a O₂ e') :
    restrictEdge e' T ∉ (edgesOf G T).erase e := by
  obtain ⟨haT, R₁, U₁, hR₁, hR₁S, hU₁, rfl, rfl, hb₁, ha₁⟩ :=
    dac_placement_spec hw hS hthm1 hGS h₁
  obtain ⟨haL, R₂, U₂, hR₂, hR₂S, hU₂, rfl, rfl, hb₂, ha₂⟩ :=
    dac_placement_spec hw hS hthm1 hSS h₂
  rw [union_singleton] at hb₁ ha₁ ha₂
  intro hmem
  obtain ⟨hne, hmem⟩ := mem_erase.1 hmem
  have hE : edgesOf G T = edgesOf R₁ T :=
    (agrees_iff_edgesOf_eq_of_isBinaryClusterTree hG hR₁).1 fun s hs =>
      (hGS s hs).trans (hR₁S s hs).symm
  rw [hE] at hmem
  obtain ⟨V, hV, hVeq⟩ := mem_image.1 hmem
  obtain ⟨hVTi, hV⟩ := mem_erase.1 hV
  have hVsub := hR₁.subset V hV
  have hVmem : V ∈ restrictEdge (edgeAt R₂ L U₂) T := hVeq ▸ mem_insert_self _ _
  have hL : 2 ≤ L.card := hT.trans (card_le_card hTL)
  obtain ⟨hs₁, hs₂⟩ := hasSplitOn_place_of_mem_restrictEdge hR₂ hU₂ haL hTL hL hVmem
  have himp : ∀ s : QuartetTree X, s.taxa ⊆ insert a T →
      Displays (place R₂ U₂ a) s → Displays (place R₁ U₁ a) s :=
    fun s hs hd => (ha₁ s hs).2 ((ha₂ s (hs.trans (insert_subset_insert a hTL))).1 hd)
  have hVne := hR₁.nonempty V hV
  have hTV : (T \ V).Nonempty := by
    obtain ⟨y, hy, hyV⟩ := not_subset.1 fun h' => hVTi (Subset.antisymm hVsub h')
    exact ⟨y, Finset.mem_sdiff.2 ⟨hy, hyV⟩⟩
  have h₁ := exists_hasSplit_of_displays_imp hb₁ Subset.rfl himp
    (hVsub.trans (subset_insert _ _)) hVne
    ⟨a, Finset.mem_sdiff.2 ⟨mem_insert_self _ _, fun h' => haT (hVsub h')⟩⟩ hs₁
  have h₂ := exists_hasSplit_of_displays_imp hb₁ Subset.rfl himp (insert_subset_insert a hVsub)
    (insert_nonempty _ _) (by rwa [insert_sdiff_insert, sdiff_insert_of_notMem haT]) hs₂
  exact hne (hVeq.symm.trans (eq_edgeAt_of_hasSplitOn_place hR₁ hU₁ haT hVsub hVne hTV h₁ h₂))

/-- **No orphans in a copy** (the argument of `Wastral.dacRound_orphans_eq_nil`): under (6),
growing a copy of the guide tree with species that land on its edge `e` makes no orphan. -/
private theorem dac_clusterRun_orphans {T : Finset X} {G : Finset (Finset X)}
    {e : Finset (Finset X)} (hG : IsBinaryClusterTree univ T G) (hGS : Agrees G T Sstar)
    (hT : 2 ≤ T.card) {L L' : Finset X} {S S' : Finset (Finset X)} {l o : List X} {c : ℕ}
    (h : IsClusterRun w M T G e L S l L' S' o c) :
    Agrees S L Sstar → T ⊆ L → (∀ x ∈ l, ∃ O, IsPlacement w M T G x O e) → o = [] := by
  induction h with
  | nil => intros; rfl
  | @keep L L' S O S' e' a l o c hp hk hrest ih =>
    intro hSS hTL hl
    obtain ⟨-, R, U, -, -, -, -, -, -, hag⟩ := dac_placement_spec hw hS hthm1 hSS hp
    exact ih hag (hTL.trans subset_union_left) fun x hx => hl x (List.mem_cons_of_mem _ hx)
  | @orphan L L' S O S' e' a l o c hp ho hrest ih =>
    intro hSS hTL hl
    exfalso
    obtain ⟨O₁, h₁⟩ := hl a List.mem_cons_self
    exact dac_not_orphan hw hS hthm1 hG hGS hT h₁ hSS hTL hp ho

omit hw hS hthm1 in
/-- In the placement of `x` above the node `U` of a rooted binary tree `R` on `T`, agreeing with
`unroot H` on `T ∪ {x}`, each side `P` of the edge above `U` is the trace on `T ∪ {x}` of a
cluster of `H`, or of its complement, and so is `P ∪ {x}` (the argument of
`Wastral.edgeAt_placeSpecies_eq_iff`). -/
private theorem dac_traces_of_place {H : Finset (Finset X)} (hH : IsHierarchy H)
    (hbin : ∀ A ∈ H, 2 ≤ A.card → (childClusters H A).card = 2) {T : Finset X}
    (hT : 2 ≤ T.card) {R : Finset (Finset X)} (hR : IsBinaryClusterTree univ T R) {U : Finset X}
    (hU : U ∈ R) {x : X} (hx : x ∉ T) (hO : Agrees (place R U x) (insert x T) (unroot H))
    {P : Finset X} (hP : P ∈ edgeAt R T U) :
    (∃ K ∈ H, K ∩ insert x T = P ∨ K ∩ insert x T = insert x T \ P) ∧
      (∃ K ∈ H, K ∩ insert x T = insert x P ∨ K ∩ insert x T = insert x T \ insert x P) := by
  have he := edgeAt_mem_edgesOf hR hT hU
  obtain ⟨hPT, hPne, -, -⟩ := eq_pair_of_mem_edgesOf hR he hP
  have hRY := isBinaryClusterTree_restrict hH hbin (insert x T) (insert_nonempty _ _)
  have himp : ∀ s : QuartetTree X, s.taxa ⊆ insert x T → Displays (place R U x) s →
      Displays ((H.filter fun V => (V ∩ insert x T).Nonempty).image (· ∩ insert x T)) s :=
    fun s hs hd => (displays_restrict_iff hs).2 ((hO s hs).1 hd)
  have hPm : P ∈ restrictEdge (edgeAt R T U) T := mem_image.2 ⟨P, hP, inter_eq_left.2 hPT⟩
  obtain ⟨h₁, h₂⟩ := hasSplitOn_place_of_mem_restrictEdge hR hU hx Subset.rfl hT hPm
  have hxP : x ∉ P := fun h => hx (hPT h)
  have hYP : (insert x T \ P).Nonempty := ⟨x, Finset.mem_sdiff.2 ⟨mem_insert_self _ _, hxP⟩⟩
  have hYP' : (insert x T \ insert x P).Nonempty := by
    rw [insert_sdiff_insert, sdiff_insert_of_notMem hx]
    obtain ⟨y, hy⟩ := (eq_pair_of_mem_edgesOf hR he hP).2.2.1
    exact ⟨y, hy⟩
  have h₁' := exists_hasSplit_of_displays_imp hRY Subset.rfl himp (hPT.trans (subset_insert _ _))
    hPne hYP h₁
  have h₂' := exists_hasSplit_of_displays_imp hRY Subset.rfl himp (insert_subset_insert x hPT)
    (insert_nonempty _ _) hYP' h₂
  exact ⟨(hasSplitOn_restrictTree_iff hPne hYP).1 h₁',
    (hasSplitOn_restrictTree_iff (insert_nonempty _ _) hYP').1 h₂'⟩

/-- **A cluster lies in a set `C_{u,v}`** (the argument of
`Wastral.dacRound_groups_eq_pathSpecies`). Under (6), for a rooting `H` of `S*`, the species that
land on one edge of the guide tree are in a set `C_{u,v}` of species hanging from the path between
two nodes of `H`, a set disjoint from the subsample. -/
private theorem dac_cluster_subset {H : Finset (Finset X)} (hH : IsHierarchy H)
    (hbin : ∀ A ∈ H, 2 ≤ A.card → (childClusters H A).card = 2) (hHS : unroot H = Sstar)
    {T : Finset X} {G : Finset (Finset X)} (hGS : Agrees G T Sstar) (hT : 2 ≤ T.card)
    {e : Finset (Finset X)} {C : Finset X} (hCne : C.Nonempty)
    (hC : ∀ x ∈ C, x ∉ T ∧ ∃ O, IsPlacement w M T G x O e) :
    ∃ U ∈ H, ∃ V ∈ H, C ⊆ pathSpecies H U V ∧ Disjoint (pathSpecies H U V) T := by
  have htr : ∀ x ∈ C, ∀ P ∈ e,
      (∃ K ∈ H, K ∩ insert x T = P ∨ K ∩ insert x T = insert x T \ P) ∧
      (∃ K ∈ H, K ∩ insert x T = insert x P ∨ K ∩ insert x T = insert x T \ insert x P) := by
    intro x hx P hP
    obtain ⟨hxT, O, hO⟩ := hC x hx
    obtain ⟨-, R, U, hR, -, hU, rfl, rfl, -, ha⟩ := dac_placement_spec hw hS hthm1 hGS hO
    rw [union_singleton, ← hHS] at ha
    exact dac_traces_of_place hH hbin hT hR hU hxT ha hP
  -- the edge, oriented by a cluster of `H`
  obtain ⟨x₀, hx₀⟩ := hCne
  obtain ⟨hx₀T, O₀, hO₀⟩ := hC x₀ hx₀
  obtain ⟨-, R₀, U₀, hR₀, -, hU₀, -, he₀, -, -⟩ := dac_placement_spec hw hS hthm1 hGS hO₀
  have he := edgeAt_mem_edgesOf hR₀ hT hU₀
  rw [← he₀] at he
  obtain ⟨V₀, -, hV₀e⟩ := mem_image.1 he
  have hV₀ : V₀ ∈ e := hV₀e ▸ mem_insert_self _ _
  have hcut : ∀ K : Finset X, K ∩ T = (K ∩ insert x₀ T) ∩ T := fun K => by
    rw [inter_assoc, inter_eq_right.2 (subset_insert _ _)]
  obtain ⟨P, hPe, K₀, hK₀, hK₀P⟩ : ∃ P ∈ e, ∃ K ∈ H, K ∩ T = P := by
    obtain ⟨K, hK, hKV | hKV⟩ := (htr x₀ hx₀ V₀ hV₀).1
    · refine ⟨V₀, hV₀, K, hK, ?_⟩
      rw [hcut, hKV, inter_eq_left.2 (eq_pair_of_mem_edgesOf hR₀ he hV₀).1]
    · refine ⟨T \ V₀, ?_, K, hK, ?_⟩
      · rw [(eq_pair_of_mem_edgesOf hR₀ he hV₀).2.2.2]
        exact mem_insert_of_mem (mem_singleton_self _)
      · rw [hcut, hKV, insert_sdiff_of_notMem _ (fun h => hx₀T
          ((eq_pair_of_mem_edgesOf hR₀ he hV₀).1 h)), insert_inter_of_notMem hx₀T,
          inter_eq_left.2 sdiff_subset]
  obtain ⟨hPT, hPne, hTP, -⟩ := eq_pair_of_mem_edgesOf hR₀ he hPe
  obtain ⟨U, hU, V, hV, hUV⟩ := exists_pathSpecies_eq hH hbin hPne hTP hPT hK₀ hK₀P
  refine ⟨U, hU, V, hV, fun x hx => (hUV x).2 ⟨(hC x hx).1, htr x hx P hPe⟩, ?_⟩
  rw [disjoint_left]
  exact fun x hx => ((hUV x).1 hx).1

/-- **The cost under (6)** (the bound of `Wastral.dacRound_cost_le` for CASTER's placements). If
every set `C_{u,v}` disjoint from the subsample has fewer than `m` species, then a run costs at
most `greedyCost |T| k + n placeCost |T| k + n placeCost (|T| + m) k`: there are no orphans, and
each cluster has at most `m` species. -/
private theorem dac_cost_le {H : Finset (Finset X)} (hH : IsHierarchy H)
    (hbin : ∀ A ∈ H, 2 ≤ A.card → (childClusters H A).card = 2) (hHS : unroot H = Sstar)
    {T : Finset X} {m : ℕ}
    (hm : ∀ U ∈ H, ∀ V ∈ H, Disjoint (pathSpecies H U V) T → (pathSpecies H U V).card < m)
    {S : Finset (Finset X)} {c : ℕ} (h : IsDACRun w M T S c) :
    c ≤ greedyCost T.card (Fintype.card ι) + Fintype.card X * placeCost T.card (Fintype.card ι) +
      Fintype.card X * placeCost (T.card + m) (Fintype.card ι) := by
  obtain ⟨l, G, hrun, edge, hedge, ord, Le, Se, orph, ce, hcl, es, Lm, Mg, -, hesE, -, os, L', co,
    hos, hpl, rfl⟩ := h
  obtain ⟨hGb, hGS⟩ := search_isGreedyRun_agrees hw hS hthm1 hrun
  have hT2 : 2 ≤ T.card := by have := dac_three_le_card hrun; omega
  set k := Fintype.card ι
  have hplace : ∀ e ∈ edgesOf G T, ∀ x ∈ ord e, x ∉ T ∧ ∃ O, IsPlacement w M T G x O e := by
    intro e he x hx
    obtain ⟨hxT, hxe⟩ := ((hcl e he).2.1 x).1 hx
    obtain ⟨O, hO⟩ := hedge x hxT
    exact ⟨hxT, O, hxe ▸ hO⟩
  -- each cluster has at most `m` species
  have hord : ∀ e ∈ edgesOf G T, (ord e).length ≤ m := by
    intro e he
    rw [← List.toFinset_card_of_nodup (hcl e he).1]
    rcases (ord e).toFinset.eq_empty_or_nonempty with h0 | hne
    · rw [h0, card_empty]
      exact Nat.zero_le _
    · obtain ⟨U, hU, V, hV, hsub, hdisj⟩ := dac_cluster_subset hw hS hthm1 hH hbin hHS hGS hT2
        hne fun x hx => hplace e he x (List.mem_toFinset.1 hx)
      exact ((card_le_card hsub).trans_lt (hm U hU V hV hdisj)).le
  have hce : ∀ e ∈ edgesOf G T, ce e ≤ (ord e).length * placeCost (T.card + m) k := by
    intro e he
    refine (dac_clusterRun_cost_le (hcl e he).2.2).trans
      (Nat.mul_le_mul_left _ (placeCost_mono ?_ _))
    have := hord e he
    omega
  -- the clusters are disjoint
  have hsum : ∑ e ∈ edgesOf G T, (ord e).length ≤ Fintype.card X := by
    calc ∑ e ∈ edgesOf G T, (ord e).length
        = ∑ e ∈ edgesOf G T, (ord e).toFinset.card :=
          sum_congr rfl fun e he => (List.toFinset_card_of_nodup (hcl e he).1).symm
      _ = ((edgesOf G T).biUnion fun e => (ord e).toFinset).card := by
          refine (card_biUnion fun e he e' he' hne => ?_).symm
          rw [Function.onFun, disjoint_left]
          intro x hx hx'
          have h1 := (((hcl e he).2.1 x).1 (List.mem_toFinset.1 hx)).2
          have h2 := (((hcl e' he').2.1 x).1 (List.mem_toFinset.1 hx')).2
          exact hne (h1.symm.trans h2)
      _ ≤ Fintype.card X := card_le_univ _
  -- no orphans
  have horph : ∀ e ∈ edgesOf G T, orph e = [] := fun e he =>
    dac_clusterRun_orphans hw hS hthm1 hGb hGS hT2 (hcl e he).2.2 hGS Subset.rfl
      fun x hx => (hplace e he x hx).2
  have hnil : es.flatMap orph = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro e he
    exact horph e (hesE ▸ List.mem_toFinset.2 he)
  rw [hnil] at hos
  rw [hos.eq_nil] at hpl
  cases hpl
  have h1 : (univ \ T).card ≤ Fintype.card X := card_le_univ _
  have h2 : ∑ e ∈ edgesOf G T, ce e ≤ Fintype.card X * placeCost (T.card + m) k :=
    calc ∑ e ∈ edgesOf G T, ce e
        ≤ ∑ e ∈ edgesOf G T, (ord e).length * placeCost (T.card + m) k := sum_le_sum hce
      _ = (∑ e ∈ edgesOf G T, (ord e).length) * placeCost (T.card + m) k := (sum_mul ..).symm
      _ ≤ Fintype.card X * placeCost (T.card + m) k := Nat.mul_le_mul_right _ hsum
  have h3 := Nat.mul_le_mul_right (placeCost T.card k) h1
  omega

end Condition6

/-! ### One constant column: every placement ties -/

section Constant

/-- The alignment of one column in which every species has the base `A`. -/
private def dacConst (X : Type*) : Fin 1 → X → Nucleotide := fun _ _ => A

/-- With one constant column, every entry of CASTER's table is `0`. -/
private theorem dac_casterTable_eq_zero {R : Finset (Finset X)} {LS : Finset X} {a : X} :
    ∀ t c, casterTable (fun _ : Fin 1 => jcWeight) (dacConst X) R LS a t = some c → c = 0 := by
  intro t c h
  unfold casterTable at h
  split_ifs at h
  rw [← Option.some.inj h]
  simp [tripWeight, sideWeight, dacConst, jcWeight]

omit [Fintype X] in
/-- With every entry of the table `0`, `DPScore(P) ≤ 0`. -/
private theorem dac_dpScore_le_zero {W : Table X} (hW : ∀ t c, W t = some c → c = 0)
    (L P : Finset X) : dpScore W L P ≤ 0 := by
  induction hn : P.card using Nat.strong_induction_on generalizing P with
  | _ n ih =>
    by_cases h1 : P.card = 1
    · rw [dpScore_of_card_eq_one W L h1]
    · rw [dpScore_of_card_ne_one W L h1]
      refine Finset.sup_le fun A hA => ?_
      have e1 := ih _ (hn ▸ card_lt_of_mem_dpSplits hA) A rfl
      have e2 := ih _ (hn ▸ card_sdiff_lt_of_mem_dpSplits hA) (P \ A) rfl
      have e3 : (((W (A, P \ A, L \ P)).getD 0 : ℝ) : WithBot ℝ) ≤ 0 := by
        rcases hWt : W (A, P \ A, L \ P) with _ | c
        · simp
        · simp [hW _ c hWt]
      calc dpScore W L A + dpScore W L (P \ A) + (((W (A, P \ A, L \ P)).getD 0 : ℝ) : WithBot ℝ)
          ≤ 0 + 0 + 0 := add_le_add (add_le_add e1 e2) e3
        _ = 0 := by simp

omit [Fintype X] in
/-- **Ties everywhere.** With every entry of the table `0`, every tree of the search space of the
dynamic program is a tree that it returns under some rule for breaking ties: `DPScore(P) = 0` for
each of its nodes `P`, and each of its splits attains it. -/
private theorem dac_isDPTraceback_of_zero {W : Table X} (hW : ∀ t c, W t = some c → c = 0)
    {L P : Finset X} {R : Finset (Finset X)} {v : ℝ} (h : IsTableTree W L P R v) :
    IsDPTraceback W L P R ∧ dpScore W L P = 0 := by
  induction h with
  | leaf x => exact ⟨.leaf x, dpScore_of_card_eq_one W L (card_singleton x)⟩
  | @node P A R₁ R₂ v₁ v₂ c hA hAP hc h₁ h₂ ih₁ ih₂ =>
    obtain rfl := hW _ _ hc
    have hsplit : A ∈ dpSplits W L P :=
      mem_filter.2 ⟨mem_powerset.2 hAP.subset, hA, hAP, by rw [hc]; rfl⟩
    have hcard : P.card ≠ 1 := by
      intro h1
      have := card_lt_card hAP
      have := card_pos.2 hA
      omega
    have hval : dpScore W L A + dpScore W L (P \ A) +
        (((W (A, P \ A, L \ P)).getD 0 : ℝ) : WithBot ℝ) = 0 := by
      rw [ih₁.2, ih₂.2, hc]
      simp
    have hP : dpScore W L P = 0 := by
      refine le_antisymm (dac_dpScore_le_zero hW L P) ?_
      rw [dpScore_of_card_ne_one W L hcard, ← hval]
      exact le_sup (f := fun A => dpScore W L A + dpScore W L (P \ A) +
        (((W (A, P \ A, L \ P)).getD 0 : ℝ) : WithBot ℝ)) hsplit
    exact ⟨.node (mem_filter.2 ⟨hsplit, by rw [hP, hval]⟩) ih₁.1 ih₂.1, hP⟩

/-- With one constant column, placing `a` above the root of a rooted binary tree whose root has a
leaf as a child is a placement, onto the edge at the root; the new root has the children `L_S` and
`{a}`. -/
private theorem dac_root_placement {LS : Finset X} {R : Finset (Finset X)}
    (hR : IsBinaryClusterTree univ LS R) {a : X} (ha : a ∉ LS)
    (hleaf : ∃ x ∈ LS, {x} ∈ childClusters R LS) :
    IsPlacement (fun _ : Fin 1 => jcWeight) (dacConst X) LS R a (place R LS a)
        (edgeAt R LS LS) ∧
      IsBinaryClusterTree univ (LS ∪ {a}) (place R LS a) ∧
      childClusters (place R LS a) (LS ∪ {a}) = {LS, {a}} := by
  have hb : IsBinaryClusterTree univ (LS ∪ {a}) (place R LS a) :=
    union_singleton a LS ▸ isBinaryClusterTree_place_insert hR hR.self_mem ha
  obtain ⟨v, hv⟩ := isTableTree_of_mem_placements hR ha
    (W := casterTable (fun _ : Fin 1 => jcWeight) (dacConst X) R LS a)
    (fun t ht => (search_casterTable_isSome t).2 ht) (mem_image_of_mem _ hR.self_mem)
  refine ⟨⟨ha, R, hR, fun _ _ => Iff.rfl, hleaf,
    (dac_isDPTraceback_of_zero dac_casterTable_eq_zero hv).1,
    by rw [attachNode_place_of_mem hR hR.self_mem ha]⟩, hb, ?_⟩
  exact childClusters_eq_pair_of_laminar hb.laminar hb.nonempty (self_mem_place R LS a)
    (singleton_mem_place R LS a) (disjoint_singleton_right.2 ha)

/-- An edge `{L, {a}}` with `a` outside `T` restricts to `T` with an empty side: it is no edge of
a tree on `T`. -/
private theorem dac_restrictEdge_not_mem {T L : Finset X} {G : Finset (Finset X)}
    (hG : IsBinaryClusterTree univ T G) {a : X} (haT : a ∉ T) (e : Finset (Finset X)) :
    restrictEdge {L, {a}} T ∉ (edgesOf G T).erase e := by
  intro h
  have h0 : (∅ : Finset X) ∈ restrictEdge {L, {a}} T :=
    mem_image.2 ⟨{a}, mem_insert_of_mem (mem_singleton_self _), singleton_inter_of_notMem haT⟩
  have := (eq_pair_of_mem_edgesOf hG (mem_erase.1 h).2 h0).2.1
  simp at this

/-- **The guide tree, placing every species above the root.** With one constant column, for every
list of at least three distinct species, Algorithm 1 can build a tree on them whose root has a leaf
as a child. -/
private theorem dac_exists_greedyRun :
    ∀ l : List X, l.Nodup → 3 ≤ l.length → ∃ L G, L = l.toFinset ∧
      IsGreedyRun (fun _ : Fin 1 => jcWeight) (dacConst X) l L G ∧
      IsBinaryClusterTree univ L G ∧ ∃ x ∈ L, {x} ∈ childClusters G L := by
  intro l
  induction l using List.reverseRecOn with
  | nil => intro _ h; simp at h
  | append_singleton l a ih =>
    intro hnd hlen
    have hnd' : l.Nodup ∧ a ∉ l := by
      refine ⟨hnd.sublist (List.sublist_append_left l [a]), fun h => ?_⟩
      have := List.nodup_append.1 hnd
      simp at this
      exact this.2 a h rfl
    by_cases h3 : 3 ≤ l.length
    · obtain ⟨L, G, rfl, hrun, hG, hleaf⟩ := ih hnd'.1 h3
      have haL : a ∉ l.toFinset := by simpa using hnd'.2
      obtain ⟨⟨-, R', hR', hsame, hleaf', hO, -⟩, hb, hch⟩ := dac_root_placement hG haL hleaf
      refine ⟨_, _, ?_, IsGreedyRun.step hrun haL hR' hsame hleaf' hO, hb, a,
        mem_union_right _ (mem_singleton_self a), ?_⟩
      · ext x
        simp
      · rw [hch]
        exact mem_insert_of_mem (mem_singleton_self _)
    · obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 (show l.length = 2 by simp at hlen; omega)
      have hxy : x ≠ y := fun h => by subst h; simp at hnd
      have hxa : x ≠ a := fun h => by subst h; simp at hnd
      have hya : y ≠ a := fun h => by subst h; simp at hnd
      have hR := threeLeafTree_isBinaryClusterTree hxy hxa hya
      have hxyR : ({x, y} : Finset X) ∈ threeLeafTree x y a := by simp [threeLeafTree]
      have haR : ({a} : Finset X) ∈ threeLeafTree x y a := by simp [threeLeafTree]
      have hch := childClusters_eq_pair_of_laminar hR.laminar hR.nonempty hxyR haR
        (by simp [Ne.symm hxa, Ne.symm hya])
      have hu : ({x, y} ∪ {a} : Finset X) = {x, y, a} := by
        ext z
        simp only [mem_union, mem_insert, mem_singleton]
        tauto
      rw [hu] at hch
      refine ⟨{x, y, a}, threeLeafTree x y a, by ext z; simp, IsGreedyRun.start hnd hR, hR, a,
        by simp, ?_⟩
      rw [hch]
      exact mem_insert_of_mem (mem_singleton_self _)

/-- **A copy grown above the root.** With one constant column, from a tree on `L ⊇ T` whose root
has a leaf as a child, placing the species of a list one by one above the root makes no orphan,
and the placement on a tree with `t` species costs at least `t`. -/
private theorem dac_exists_clusterRun {T : Finset X} {G : Finset (Finset X)}
    (hG : IsBinaryClusterTree univ T G) (e : Finset (Finset X)) :
    ∀ (l : List X) (L : Finset X) (S : Finset (Finset X)), l.Nodup → (∀ x ∈ l, x ∉ L) →
      IsBinaryClusterTree univ L S → T ⊆ L → (∃ x ∈ L, {x} ∈ childClusters S L) →
      restrictEdge (edgeAt S L L) T ∉ (edgesOf G T).erase e → Agrees S T G →
      ∃ L' S' c, IsBinaryClusterTree univ L' S' ∧ T ⊆ L' ∧ Agrees S' T G ∧
        IsClusterRun (fun _ : Fin 1 => jcWeight) (dacConst X) T G e L S l L' S' [] c ∧
        ∑ i ∈ range l.length, (L.card + i) ≤ c
  | [], L, S, _, _, hS, hTL, _, _, hSG => ⟨L, S, 0, hS, hTL, hSG, .nil, by simp⟩
  | a :: l, L, S, hnd, hl, hS, hTL, hleaf, hk, hSG => by
    rw [List.nodup_cons] at hnd
    have haL : a ∉ L := hl a List.mem_cons_self
    obtain ⟨hp, hb, hch⟩ := dac_root_placement hS haL hleaf
    have haT : a ∉ T := fun h => haL (hTL h)
    have hk' : restrictEdge (edgeAt (place S L a) (L ∪ {a}) (L ∪ {a})) T ∉
        (edgesOf G T).erase e := by
      rw [edgeAt, ite_eq_left rfl, hch]
      exact dac_restrictEdge_not_mem hG haT e
    have hSG' : Agrees (place S L a) T G := fun s hs =>
      (displays_place_iff hS.self_mem fun h => haT (hs h)).trans (hSG s hs)
    obtain ⟨L', S', c, hb', hTL', hSG'', hrun, hc⟩ := dac_exists_clusterRun hG e l (L ∪ {a})
      (place S L a) hnd.2
      (fun x hx => by
        rw [mem_union, mem_singleton, not_or]
        exact ⟨hl x (List.mem_cons_of_mem _ hx), fun h => hnd.1 (h ▸ hx)⟩)
      hb (hTL.trans subset_union_left)
      ⟨a, mem_union_right _ (mem_singleton_self a), by
        rw [hch]; exact mem_insert_of_mem (mem_singleton_self _)⟩ hk' hSG'
    refine ⟨L', S', _, hb', hTL', hSG'', .keep hp hk hrun, ?_⟩
    have hcard : (L ∪ {a}).card = L.card + 1 := by
      rw [union_singleton, card_insert_of_notMem haL]
    rw [hcard] at hc
    have h1 : L.card ≤ placeCost L.card (Fintype.card (Fin 1)) := by
      simpa using le_placeCost L.card (Fintype.card (Fin 1))
    rw [List.length_cons, sum_range_succ']
    have : ∑ i ∈ range l.length, (L.card + (i + 1)) = ∑ i ∈ range l.length, (L.card + 1 + i) :=
      sum_congr rfl fun i _ => by ring
    rw [this]
    simp only [add_zero]
    omega

/-- **The merge of the copies** when all but the copy of `e₀` are the guide tree `G` on `T`:
merging in any order gives the copy of `e₀`. -/
private theorem dac_exists_mergeSeq {T Lf : Finset X} {G Sf e₀ : Finset (Finset X)}
    (hSf : IsBinaryClusterTree univ Lf Sf) (hTLf : T ⊆ Lf) (hSfG : Agrees Sf T G) :
    ∀ (es : List (Finset (Finset X))) (L : Finset X) (S : Finset (Finset X)),
      IsBinaryClusterTree univ L S → T ⊆ L → L ⊆ Lf → Agrees S T G → Agrees Sf L S →
      ∃ Lm Mg, IsMergeSeq (fun e => if e = e₀ then Sf else G)
        (fun e => if e = e₀ then Lf else T) L S es Lm Mg
  | [], L, S, _, _, _, _, _ => ⟨L, S, .nil⟩
  | e :: es, L, S, hS, hTL, hLLf, hSG, hSfS => by
    by_cases h : e = e₀
    · have hu : (if e = e₀ then Lf else T) ∪ L = Lf := by
        simp only [h, ↓reduceIte]
        exact union_eq_left.2 hLLf
      obtain ⟨Lm, Mg, hm⟩ := dac_exists_mergeSeq hSf hTLf hSfG es ((if e = e₀ then Lf else T) ∪ L)
        Sf (by rw [hu]; exact hSf) (by rw [hu]; exact hTLf) (by rw [hu]) hSfG
        (by rw [hu]; exact fun _ _ => Iff.rfl)
      refine ⟨Lm, Mg, .cons ?_ hm⟩
      simp only [h, ↓reduceIte]
      exact ⟨by rw [union_eq_left.2 hLLf]; exact hSf, fun _ _ => Iff.rfl, hSfS⟩
    · have hu : (if e = e₀ then Lf else T) ∪ L = L := by
        simp only [h, ↓reduceIte]
        exact union_eq_right.2 hTL
      obtain ⟨Lm, Mg, hm⟩ := dac_exists_mergeSeq hSf hTLf hSfG es ((if e = e₀ then Lf else T) ∪ L)
        S (by rw [hu]; exact hS) (by rw [hu]; exact hTL) (by rw [hu]; exact hLLf) hSG
        (by rw [hu]; exact hSfS)
      refine ⟨Lm, Mg, .cons ?_ hm⟩
      simp only [h, ↓reduceIte]
      exact ⟨by rw [union_eq_right.2 hTL]; exact hS, hSG, fun _ _ => Iff.rfl⟩

/-- **An expensive run.** With one constant column, on every subsample `T` of at least three
species there is a run that places every species above the root: every species outside `T` lands
on the edge at the root of the guide tree, and the copy of that edge grows to all the species, at a
cost of at least `Σ_{i < n - |T|} (|T| + i)`. -/
private theorem dac_exists_expensive_run {T : Finset X} (hT : 3 ≤ T.card) :
    ∃ S c, IsDACRun (fun _ : Fin 1 => jcWeight) (dacConst X) T S c ∧
      ∑ i ∈ range (univ \ T).card, (T.card + i) ≤ c := by
  obtain ⟨L, G, hL, hrun, hG, hleaf⟩ := dac_exists_greedyRun T.toList (nodup_toList T)
    (by rw [length_toList]; exact hT)
  rw [toList_toFinset] at hL
  subst L
  obtain ⟨e₀, he₀def⟩ : ∃ e₀, e₀ = edgeAt G T T := ⟨_, rfl⟩
  have he₀ : e₀ ∈ edgesOf G T := he₀def ▸ edgeAt_mem_edgesOf hG (by omega) hG.self_mem
  have hplace : ∀ x ∉ T, IsPlacement (fun _ : Fin 1 => jcWeight) (dacConst X) T G x
      (place G T x) e₀ := fun x hx => he₀def ▸ (dac_root_placement hG hx hleaf).1
  have hre : restrictEdge (edgeAt G T T) T = e₀ := by
    rw [← he₀def, restrictEdge]
    refine (image_congr fun P hP => ?_).trans image_id
    exact inter_eq_left.2 (eq_pair_of_mem_edgesOf hG he₀ hP).1
  have hk : restrictEdge (edgeAt G T T) T ∉ (edgesOf G T).erase e₀ := by
    rw [hre]
    exact notMem_erase _ _
  obtain ⟨Lf, Sf, cf, hSf, hTLf, hSfG, hcl, hcf⟩ := dac_exists_clusterRun hG e₀
    (univ \ T).toList T G (nodup_toList _) (fun x hx => (Finset.mem_sdiff.1 (mem_toList.1 hx)).2)
    hG Subset.rfl hleaf hk fun _ _ => Iff.rfl
  have hLf : T ⊆ Lf := hTLf
  obtain ⟨Lm, Mg, hmerge⟩ := dac_exists_mergeSeq (e₀ := e₀) hSf hLf hSfG (edgesOf G T).toList T G
    hG Subset.rfl hLf (fun _ _ => Iff.rfl) hSfG
  refine ⟨Mg, _, ⟨T.toList, G, hrun, fun _ => e₀, fun x hx => ⟨_, hplace x hx⟩,
    fun e => if e = e₀ then (univ \ T).toList else [], fun e => if e = e₀ then Lf else T,
    fun e => if e = e₀ then Sf else G, fun _ => [], fun e => if e = e₀ then cf else 0, ?_,
    (edgesOf G T).toList, Lm, Mg, nodup_toList _, toList_toFinset _, hmerge, [], Lm, 0,
    by simp, .nil, rfl⟩, ?_⟩
  · intro e he
    by_cases h : e = e₀
    · subst h
      simp only [↓reduceIte]
      exact ⟨nodup_toList _, fun x => by simp, hcl⟩
    · simp only [h, ↓reduceIte]
      exact ⟨List.nodup_nil, fun x => by simp [Ne.symm h], .nil⟩
  · rw [sum_ite_eq' (edgesOf G T) e₀, ite_eq_left he₀]
    rw [length_toList] at hcf
    omega

end Constant

/-- **The cost of an expensive run**: for `t ≤ m`, `(t + m)(t + m - 1) ≤ 4 Σ_{i < m} (t + i)`. -/
private theorem dac_sum_ge (t m : ℕ) (h : t ≤ m) :
    (t + m) * (t + m - 1) ≤ 4 * ∑ i ∈ range m, (t + i) := by
  rw [sum_add_distrib, sum_const, card_range, smul_eq_mul]
  have h2 := sum_range_id_mul_two m
  rcases m with _ | m
  · have : t = 0 := by omega
    subst this
    simp
  · rw [show t + (m + 1) - 1 = t + m by omega, show m + 1 - 1 = m by omega] at *
    have h3 := Nat.mul_le_mul_left t h
    nlinarith

/-! ### The claims -/


/-- **The running time of the two-step search** (`supp:dac`), under condition (6) of weighted
ASTRAL's Theorem 5: for all `ε > 0` and `δ > 0` there are `C` and `N` such that, for every `n ≥ N`,
every number `k` of sites, every alignment `M` with symmetric weights `w` and every binary tree `S*`
on the `n` species satisfying condition (6) for the summed quartet weights, with probability at
least `1 - δ` over the subsample, every run of the two-step search (`IsDACRun`) costs at most
`C n^{1.5+ε} (k + 1)`. The bound is on every run; on a subsample of fewer than three species there
is no run. The proof follows that of weighted ASTRAL's Theorem 5
(`Wastral.twoStepPlacement_cost`): under (6) there are no orphans and each cluster lies in a set
`C_{u,v}` of species hanging from a path of `S*`, which Proposition 8
(`Wastral.subsampleProb_exists_pathSpecies_le_exp`) bounds with high probability. -/
theorem dac_cost {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ C : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ (k : ℕ) (α : Type) (w : Fin k → α → α → α → α → ℝ)
      (M : Fin k → Fin n → α) (Sstar : Finset (Finset (Fin n))),
      (∀ j, IsQuartetSymmetric (w j)) → IsBinaryTree Sstar →
      Condition6 (fun q => ∑ j, quartetWeight (w j) q (M j)) Sstar →
      1 - δ ≤ subsampleProb n (fun T => ∀ S c, IsDACRun w M T S c →
        (c : ℝ) ≤ C * (n : ℝ) ^ ((3 : ℝ) / 2 + ε) * (k + 1)) := by
  set η := δ / 2 with hηdef
  have hη : 0 < η := by positivity
  set K := 1 / η with hKdef
  have hK : 0 < K := by positivity
  refine ⟨13 * (K ^ 2 + 2 * K + 4), ?_⟩
  have E3 : ∀ᶠ n : ℕ in atTop, 4 / η ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((eventually_log_add_one_sq_le_rpow hε).and
    (E3.and (eventually_ge_atTop 1)))
  refine ⟨N, fun n hn k α w M Sstar hw hS h6 => ?_⟩
  obtain ⟨hlogε, hnη, hn1⟩ := hN n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  obtain ⟨H, hH, hHS, hbin⟩ := id hS
  set sn := Real.sqrt n with hsn
  have hsn0 : 0 < sn := Real.sqrt_pos.2 hn0
  have hsn1 : 1 ≤ sn := by
    rw [Real.le_sqrt zero_le_one hn0.le, one_pow]
    exact_mod_cast hn1
  have hss : sn * sn = n := Real.mul_self_sqrt hn0.le
  have hlog0 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  set x := 3 * sn * Real.log n with hx
  have hx0 : 0 ≤ x := by positivity
  set m := ⌈x⌉₊ with hm
  set Gd : Finset (Fin n) → Prop := fun T => (T.card : ℝ) < K * sn ∧
    ¬ ∃ U ∈ H, ∃ V ∈ H, m ≤ (pathSpecies H U V).card ∧ Disjoint (pathSpecies H U V) T
  -- the good event has probability at least `1 - 2 η`
  have hbad : subsampleProb n (fun T => ¬ Gd T) ≤ 2 * η := by
    refine (subsampleProb_mono n (F := fun T => K * sn ≤ T.card ∨
      ∃ U ∈ H, ∃ V ∈ H, m ≤ (pathSpecies H U V).card ∧ Disjoint (pathSpecies H U V) T)
      fun T hT => ?_).trans ?_
    · simp only [Gd, not_and_or, not_lt, not_not] at hT
      exact hT
    refine (subsampleProb_or_le n _ _).trans ?_
    have h2 : subsampleProb n (fun T => K * sn ≤ T.card) ≤ η := by
      refine (subsampleProb_card_ge_le n (by positivity)).trans (le_of_eq ?_)
      simp only [K, sn]
      field_simp
    have h3 : subsampleProb n (fun T => ∃ U ∈ H, ∃ V ∈ H, m ≤ (pathSpecies H U V).card ∧
        Disjoint (pathSpecies H U V) T) ≤ η := by
      refine (subsampleProb_exists_pathSpecies_le_exp hn1 hH hbin x).trans ?_
      have hxs : x / sn = 3 * Real.log n := by
        simp only [x]
        field_simp
      rw [hxs]
      have h1 : Real.exp (-(3 * Real.log n)) * n ^ 3 = 1 := by
        rw [Real.exp_neg, Real.exp_ofNat_mul, Real.exp_log hn0]
        field_simp
      have h4n : 4 / (n : ℝ) ≤ η := by
        rw [div_le_iff₀ hn0]
        rw [div_le_iff₀ hη] at hnη
        linarith
      calc 4 * (n : ℝ) ^ 2 * Real.exp (-(3 * Real.log n))
          = (4 : ℝ) / n * (Real.exp (-(3 * Real.log n)) * n ^ 3) := by field_simp
        _ = (4 : ℝ) / n := by rw [h1, mul_one]
        _ ≤ η := h4n
    linarith
  have hgood : 1 - 2 * η ≤ subsampleProb n Gd := by
    have := subsampleProb_add_not n Gd
    linarith
  -- the cost on the good event
  have hcost : ∀ T, Gd T → ∀ S c, IsDACRun w M T S c →
      (c : ℝ) ≤ 13 * (K ^ 2 + 2 * K + 4) * (n : ℝ) ^ ((3 : ℝ) / 2 + ε) * (k + 1) := by
    intro T hT S c hrun
    obtain ⟨hTK, hnoC⟩ := hT
    have hmC : ∀ U ∈ H, ∀ V ∈ H, Disjoint (pathSpecies H U V) T →
        (pathSpecies H U V).card < m := fun U hU V hV hd => by
      by_contra hge
      exact hnoC ⟨U, hU, V, hV, not_lt.1 hge, hd⟩
    have hc := dac_cost_le hw hS (dac_thm1 hS h6) hH hbin hHS hmC hrun
    simp only [Fintype.card_fin] at hc
    set t := T.card
    have ht0 : (0 : ℝ) ≤ t := t.cast_nonneg
    have hc' : (c : ℝ) ≤ 13 * (k + 1) * ((t : ℝ) ^ 2 + 2 * n * t + n * m) := by
      have h4 : c ≤ 13 * t ^ 2 * (k + 1) + n * (13 * t * (k + 1)) +
          n * (13 * (t + m) * (k + 1)) :=
        hc.trans (Nat.add_le_add (Nat.add_le_add (greedyCost_le t k)
          (Nat.mul_le_mul_left _ (placeCost_le t k))) (Nat.mul_le_mul_left _ (placeCost_le _ k)))
      have h5 : (c : ℝ) ≤ 13 * t ^ 2 * (k + 1) + n * (13 * t * (k + 1)) +
          n * (13 * (t + m) * (k + 1)) := by exact_mod_cast h4
      linarith
    have hm1 : (m : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one hx0).le
    have ht2 : (t : ℝ) ^ 2 ≤ K ^ 2 * n := by
      have : (t : ℝ) ^ 2 ≤ (K * sn) ^ 2 := pow_le_pow_left₀ ht0 hTK.le 2
      rwa [mul_pow, sq sn, hss] at this
    set L1 := Real.log n + 1 with hL1def
    have hL1 : 1 ≤ L1 := by linarith
    set A := (n : ℝ) * sn * L1 with hA
    have hnsA : (n : ℝ) * sn ≤ A := by
      have := mul_le_mul_of_nonneg_left hL1 (by positivity : (0 : ℝ) ≤ n * sn)
      linarith
    have hnA : (n : ℝ) ≤ A := by
      have := mul_le_mul_of_nonneg_left hsn1 hn0.le
      linarith
    have hsum : (t : ℝ) ^ 2 + 2 * n * t + n * m ≤ (K ^ 2 + 2 * K + 4) * A := by
      have e1 : (t : ℝ) ^ 2 ≤ K ^ 2 * A :=
        ht2.trans (mul_le_mul_of_nonneg_left hnA (by positivity))
      have e2 : (n : ℝ) * t ≤ K * A := by
        have h1 : (n : ℝ) * t ≤ n * (K * sn) := mul_le_mul_of_nonneg_left hTK.le hn0.le
        have h2 := mul_le_mul_of_nonneg_left hnsA hK.le
        nlinarith
      have e3 : (n : ℝ) * m ≤ 4 * A := by
        have h1 : (n : ℝ) * m ≤ n * (x + 1) := mul_le_mul_of_nonneg_left hm1 hn0.le
        have h2 : (n : ℝ) * sn * Real.log n ≤ A :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        simp only [x] at h1
        nlinarith
      linarith
    have hAp : A ≤ (n : ℝ) ^ ((3 : ℝ) / 2 + ε) := by
      have hpow : (n : ℝ) ^ ((3 : ℝ) / 2 + ε) = n * sn * (n : ℝ) ^ ε := by
        rw [Real.rpow_add hn0, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hn0,
          Real.rpow_one, ← Real.sqrt_eq_rpow]
      rw [hpow]
      have : L1 ≤ (n : ℝ) ^ ε := le_trans (by nlinarith) hlogε
      exact mul_le_mul_of_nonneg_left this (by positivity)
    have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
    calc (c : ℝ) ≤ 13 * (k + 1) * ((t : ℝ) ^ 2 + 2 * n * t + n * m) := hc'
      _ ≤ 13 * (k + 1) * ((K ^ 2 + 2 * K + 4) * A) := by gcongr
      _ ≤ 13 * (k + 1) * ((K ^ 2 + 2 * K + 4) * (n : ℝ) ^ ((3 : ℝ) / 2 + ε)) := by gcongr
      _ = _ := by ring
  calc 1 - δ = 1 - 2 * η := by simp only [η]; ring
    _ ≤ subsampleProb n Gd := hgood
    _ ≤ _ := subsampleProb_mono n fun T hT S c hrun => hcost T hT S c hrun

/-- **The bound needs condition (6)** (`supp:dac`). The paper states the running time
`O(n^{1.5+ε} k)` with no condition. The guarantee needs the condition of weighted ASTRAL's
Theorem 5, condition (6), under which every placement agrees with one tree `S*` (`dac_cost`):
without it, the statement of `dac_cost` is false. An alignment of constant columns makes every
placement a tie, and a run may then put all the other species in one cluster, which costs
`Θ(n² k)`. Here the alignment has one column in which every species has the base `A`, with the
JC69 weights, so that every weight is `0`. On every subsample of at least three species there is
a run that places each species above the root of the current tree: every species outside the
subsample lands on the edge at the root of the guide tree, and one copy grows to all the species,
at a cost of at least `n (n - 1) / 4` when the subsample has at most `n/2` species. The subsample
has at least four and fewer than `n/2` species with probability tending to one. -/
theorem dac_cost_unconditional_false :
    ¬ ∀ ε δ : ℝ, 0 < ε → 0 < δ →
      ∃ C : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ (k : ℕ) (α : Type) (w : Fin k → α → α → α → α → ℝ)
        (M : Fin k → Fin n → α) (Sstar : Finset (Finset (Fin n))),
        (∀ j, IsQuartetSymmetric (w j)) → IsBinaryTree Sstar →
        1 - δ ≤ subsampleProb n (fun T => ∀ S c, IsDACRun w M T S c →
          (c : ℝ) ≤ C * (n : ℝ) ^ ((3 : ℝ) / 2 + ε) * (k + 1)) := by
  intro h
  obtain ⟨C, N, hCN⟩ := h (1 / 4) (1 / 4) (by norm_num) (by norm_num)
  set η : ℝ := 1 / 8 with hηdef
  have hη : 0 < η := by norm_num
  have E1 : ∀ᶠ n : ℕ in atTop, 16 * C < (n : ℝ) ^ ((1 : ℝ) / 4) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      tendsto_natCast_atTop_atTop).eventually_gt_atTop _
  have E2 : ∀ᶠ n : ℕ in atTop, 4 * (Real.log (4 / η) + 1) ≤ Real.sqrt n :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  obtain ⟨N', hN'⟩ := eventually_atTop.1 (E1.and (E2.and (eventually_ge_atTop 256)))
  set n := max N N' with hndef
  obtain ⟨hC, hsq, hn256⟩ := hN' n (le_max_right _ _)
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have : Nonempty (Fin n) := ⟨⟨0, hn1⟩⟩
  obtain ⟨R, hR⟩ := exists_isBinaryClusterTree (univ_nonempty (α := Fin n))
  have hP := hCN n (le_max_left _ _) 1 Nucleotide (fun _ => jcWeight) (dacConst (Fin n))
    (unroot R) (fun _ => isQuartetSymmetric_jcWeight) hR.isBinaryTree_unroot
  set sn := Real.sqrt n with hsn
  have hsn0 : 0 < sn := Real.sqrt_pos.2 hn0
  have hss : sn * sn = n := Real.mul_self_sqrt hn0.le
  have hsn16 : 16 ≤ sn := by
    rw [hsn, Real.le_sqrt (by norm_num) hn0.le]
    have : (256 : ℝ) ≤ n := by exact_mod_cast hn256
    linarith
  -- every subsample of at least four and fewer than `n/2` species has an expensive run
  have hexp : ∀ T : Finset (Fin n), (∀ S c, IsDACRun (fun _ : Fin 1 => jcWeight)
      (dacConst (Fin n)) T S c → (c : ℝ) ≤ C * (n : ℝ) ^ ((3 : ℝ) / 2 + 1 / 4) * ((1 : ℕ) + 1)) →
      T.card < 4 ∨ (n : ℝ) / 2 ≤ T.card := by
    intro T hT
    by_contra hcon
    rw [not_or, not_lt, not_le] at hcon
    obtain ⟨h4, h2⟩ := hcon
    obtain ⟨S, c, hrun, hc⟩ := dac_exists_expensive_run (X := Fin n) (T := T) (by omega)
    have hcle := hT S c hrun
    have hcard : (univ \ T).card = n - T.card := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    have htn : 2 * T.card ≤ n := by
      have : (2 * T.card : ℝ) ≤ n := by linarith
      exact_mod_cast this
    have hsum := dac_sum_ge T.card (n - T.card) (by omega)
    rw [← hcard] at hsum
    rw [show T.card + (univ \ T).card = n by rw [hcard]; omega] at hsum
    have h4c : n * (n - 1) ≤ 4 * c := hsum.trans (Nat.mul_le_mul_left 4 hc)
    have h4c' : (n : ℝ) * ((n : ℝ) - 1) ≤ 4 * c := by
      have : ((n * (n - 1) : ℕ) : ℝ) ≤ ((4 * c : ℕ) : ℝ) := by exact_mod_cast h4c
      rw [Nat.cast_mul, Nat.cast_sub hn1, Nat.cast_one, Nat.cast_mul] at this
      push_cast at this
      linarith
    have hpow : (n : ℝ) ^ ((3 : ℝ) / 2 + 1 / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) = (n : ℝ) ^ 2 := by
      rw [← Real.rpow_add hn0, show (3 : ℝ) / 2 + 1 / 4 + 1 / 4 = 2 by norm_num, Real.rpow_two]
    have hP0 : 0 < (n : ℝ) ^ ((3 : ℝ) / 2 + 1 / 4) := Real.rpow_pos_of_pos hn0 _
    have hlt := mul_lt_mul_of_pos_left hC hP0
    have hn2 : (n : ℝ) / 2 ≤ n - 1 := by
      have : (256 : ℝ) ≤ n := by exact_mod_cast hn256
      linarith
    have hnn : (n : ℝ) * (n / 2) ≤ n * (n - 1) := mul_le_mul_of_nonneg_left hn2 hn0.le
    push_cast at hcle
    nlinarith
  -- the bad event has probability at most `1/4`
  have h1 : subsampleProb n (fun T => T.card < 4) ≤ η := by
    refine (subsampleProb_card_lt_four_le n).trans ?_
    set p := 1 / sn
    have hp0 : 0 ≤ p := by positivity
    have hq0 : 0 ≤ 1 - p := by have := one_div_sqrt_le_one n; linarith
    have hq : (1 - p) ^ (n / 4) ≤ Real.exp (-(p * (n / 4 : ℕ))) := by
      rw [neg_mul_eq_neg_mul, Real.exp_mul_natCast]
      exact pow_le_pow_left₀ hq0 (by linarith [Real.add_one_le_exp (-p)]) _
    have hfl : (n : ℝ) - 3 ≤ 4 * ((n / 4 : ℕ) : ℝ) := by
      have : n ≤ 4 * (n / 4) + 3 := by omega
      have : (n : ℝ) ≤ 4 * ((n / 4 : ℕ) : ℝ) + 3 := by exact_mod_cast this
      linarith
    have hpn : sn / 4 - 1 ≤ p * (n / 4 : ℕ) := by
      simp only [p]
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hsn0]
      nlinarith
    have hlog : Real.log (4 / η) ≤ sn / 4 - 1 := by linarith
    calc 4 * (1 - p) ^ (n / 4) ≤ 4 * Real.exp (-(p * (n / 4 : ℕ))) := by linarith
      _ ≤ 4 * Real.exp (-Real.log (4 / η)) := by
        gcongr
        linarith
      _ = η := by
        rw [Real.exp_neg, Real.exp_log (by positivity)]
        field_simp
  have h2 : subsampleProb n (fun T => (n : ℝ) / 2 ≤ T.card) ≤ η := by
    refine (subsampleProb_card_ge_le n (by positivity)).trans ?_
    rw [div_le_iff₀ (by positivity)]
    simp only [η]
    nlinarith
  have hbad := (subsampleProb_mono n hexp).trans ((subsampleProb_or_le n _ _).trans
    (add_le_add h1 h2))
  push_cast at hP
  linarith

end Caster
