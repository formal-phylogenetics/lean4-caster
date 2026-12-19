module

public import Caster.Bridge
public import Caster.Consistency

/-! # The Challenge's trees and coalescent agree with those of the library

The Challenge restates, with Mathlib's vocabulary only, the trees of `Phylogenetics`, its
multispecies coalescent with coalescence times on `n` taxa, the substitution rates of lean4-wastral,
and the law of a site on a gene tree. This module proves that they agree with the library's.

* **Trees.** The Challenge's quartet trees, unrooted trees, hierarchies and quartet supports are
  those of `Phylogenetics`, with the same definitions (`quartetSupport_eq`,
  `isBinaryTree_iff`, `unroot_eq`). `toLibSpeciesTree` keeps the clusters and the branch lengths of
  a species tree.
* **Timed trees and the coalescent.** `toGeneTree` sends the Challenge's rooted binary tree to the
  gene tree of `Phylogenetics` with the same shape, preserving its leaves, leaf set and clusters;
  `toLibTimedTree` keeps the heights. It commutes with `leaf`, `join`, `mergeLineages`,
  `coalesceIn` and `coalescePopulation`, and preserves the parent heights. By induction on the
  clusters of the species tree, the lineages leaving each population are the library's
  (`map_mscLineages`), so the gene tree of the sources is the library's
  (`toLibTimedTree_mscGeneTree`), with the same lengths in substitution units (`mscSuLength_eq`).
* **Sites.** The pattern law on a rooted tree is the library's, read through `nucEquiv`
  (`treePatternProb_eq`); so the law of the site pattern of a gene is the library's law on the
  input gene tree of the variable-rate model (`sitePatternProb_eq`).

The proofs that the coalescent's definitions commute with the relabelling are adapted from
Wastral/ChallengeBridge.lean of lean4-wastral (commit f3f51d3, Apache-2.0).
-/

@[expose] public noncomputable section

open Finset

namespace Caster.Bridge

/-! ### Rooted and timed trees -/

section Rooted

variable {X : Type*}

/-- The Challenge's rooted binary tree as a gene tree of `Phylogenetics`, with the same shape and
labels. -/
def toGeneTree : CasterChallenge.RootedTree X → Phylogenetics.GeneTree X
  | .leaf x => .leaf x
  | .node l r => .node (toGeneTree l) (toGeneTree r)

/-- The gene tree has the same leaves, from left to right. -/
theorem toGeneTree_leaves : ∀ t : CasterChallenge.RootedTree X, (toGeneTree t).leaves = t.leaves
  | .leaf _ => rfl
  | .node l r => by
    simp only [toGeneTree, Phylogenetics.GeneTree.leaves, CasterChallenge.RootedTree.leaves,
      toGeneTree_leaves l, toGeneTree_leaves r]

variable [DecidableEq X]

/-- The gene tree has the same leaf set. -/
theorem toGeneTree_leafSet (t : CasterChallenge.RootedTree X) :
    (toGeneTree t).leafSet = t.leafSet := by
  simp only [Phylogenetics.GeneTree.leafSet, CasterChallenge.RootedTree.leafSet, toGeneTree_leaves]

/-- The gene tree has the same clusters. -/
theorem toGeneTree_clusters :
    ∀ t : CasterChallenge.RootedTree X, (toGeneTree t).clusters = t.clusters
  | .leaf _ => rfl
  | .node l r => by
    simp only [toGeneTree, Phylogenetics.GeneTree.clusters, CasterChallenge.RootedTree.clusters,
      toGeneTree_leafSet, toGeneTree_clusters l, toGeneTree_clusters r]

/-- The Challenge's timed tree as a timed tree of `Phylogenetics`, with the same tree and
heights. -/
def toLibTimedTree (T : CasterChallenge.TimedTree X) : Phylogenetics.TimedTree X :=
  ⟨toGeneTree T.tree, T.height⟩

omit [DecidableEq X] in
/-- A single lineage is the library's. -/
theorem toLibTimedTree_leaf (x : X) (h : ℝ) :
    toLibTimedTree (CasterChallenge.TimedTree.leaf x h) = Phylogenetics.TimedTree.leaf x h := rfl

/-- Two lineages coalescing give the library's coalescence of the two. -/
theorem toLibTimedTree_join (u v : CasterChallenge.TimedTree X) (t : ℝ) :
    toLibTimedTree (u.join v t) = (toLibTimedTree u).join (toLibTimedTree v) t := by
  simp only [toLibTimedTree, CasterChallenge.TimedTree.join, Phylogenetics.TimedTree.join,
    toGeneTree, toGeneTree_leafSet, toGeneTree_clusters]

/-- The clusters of a timed tree are the library's. -/
theorem toLibTimedTree_clusters (T : CasterChallenge.TimedTree X) :
    (toLibTimedTree T).tree.clusters = T.tree.clusters :=
  toGeneTree_clusters T.tree

/-- The height of the parent of a node is the library's. -/
theorem parentHeight_eq (T : CasterChallenge.TimedTree X) (C : Finset X) :
    T.parentHeight C = (toLibTimedTree T).parentHeight C := by
  simp only [CasterChallenge.TimedTree.parentHeight, Phylogenetics.TimedTree.parentHeight,
    toLibTimedTree_clusters]
  rfl

end Rooted

/-! ### Kingman's coalescent in one population -/

section Population

variable {X : Type*} [DecidableEq X]

/-- The pairs of positions of lineages are the library's. -/
theorem lineagePairs_eq (n : ℕ) :
    CasterChallenge.lineagePairs n = Phylogenetics.lineagePairs n := rfl

/-- Merging two lineages commutes with `toLibTimedTree`. -/
theorem map_mergeLineages (ls : List (CasterChallenge.TimedTree X)) (i j : ℕ) (t : ℝ) :
    (CasterChallenge.mergeLineages ls i j t).map toLibTimedTree =
      Phylogenetics.mergeLineages (ls.map toLibTimedTree) i j t := by
  unfold CasterChallenge.mergeLineages Phylogenetics.mergeLineages
  rw [List.getElem?_map, List.getElem?_map]
  rcases ls[i]? with _ | u <;> rcases ls[j]? with _ | v <;>
    simp [List.eraseIdx_map, toLibTimedTree_join]

/-- Kingman's coalescent in one population commutes with `toLibTimedTree`. -/
theorem map_coalesceIn (wait : ℕ → ℝ) (pick : ℕ → ℕ) (top : WithTop ℝ) (steps : ℕ) (t : ℝ)
    (ls : List (CasterChallenge.TimedTree X)) :
    (CasterChallenge.coalesceIn wait pick top steps t ls).map toLibTimedTree =
      Phylogenetics.coalesceIn wait pick top steps t (ls.map toLibTimedTree) := by
  induction steps generalizing t ls with
  | zero => rfl
  | succ n ih =>
    simp only [CasterChallenge.coalesceIn, Phylogenetics.coalesceIn, Phylogenetics.pairAt,
      List.length_map, lineagePairs_eq]
    split_ifs
    · rw [ih, map_mergeLineages]
    · rfl

/-- Kingman's coalescent up to the top of a population commutes with `toLibTimedTree`. -/
theorem map_coalescePopulation (wait : ℕ → ℝ) (pick : ℕ → ℕ) (top : WithTop ℝ) (t : ℝ)
    (ls : List (CasterChallenge.TimedTree X)) :
    (CasterChallenge.coalescePopulation wait pick top t ls).map toLibTimedTree =
      Phylogenetics.coalescePopulation wait pick top t (ls.map toLibTimedTree) := by
  simp only [CasterChallenge.coalescePopulation, Phylogenetics.coalescePopulation, map_coalesceIn,
    List.length_map]

end Population

/-! ### Species trees and the multispecies coalescent -/

section MSC

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The Challenge's species tree as one of `Phylogenetics`, with the same clusters and branch
lengths. -/
def toLibSpeciesTree (σ : CasterChallenge.SpeciesTree X) : Phylogenetics.SpeciesTree X where
  clusters := σ.clusters
  univ_mem := σ.univ_mem
  singleton_mem := σ.singleton_mem
  nonempty_of_mem := σ.nonempty_of_mem
  laminar := σ.laminar
  length := σ.length
  length_pos := σ.length_pos

@[simp] theorem toLibSpeciesTree_clusters (σ : CasterChallenge.SpeciesTree X) :
    (toLibSpeciesTree σ).clusters = σ.clusters := rfl

/-- A binary species tree is binary in the library's sense. -/
theorem isBinary_toLibSpeciesTree {σ : CasterChallenge.SpeciesTree X} (hσ : σ.IsBinary) :
    (toLibSpeciesTree σ).IsBinary := hσ

/-- The unrooted tree of a rooted one is the library's. -/
theorem unroot_eq (G : Finset (Finset X)) : CasterChallenge.unroot G = Phylogenetics.unroot G := rfl

/-- A binary unrooted tree is one in the library's sense. -/
theorem isBinaryTree_iff (T : Finset (Finset X)) :
    CasterChallenge.IsBinaryTree T ↔ Phylogenetics.IsBinaryTree T := Iff.rfl

/-- The quartet support of a tree is the library's. -/
theorem quartetSupport_eq (w : CasterChallenge.QuartetTree X → ℝ) (T : Finset (Finset X)) :
    CasterChallenge.quartetSupport w T = Phylogenetics.quartetSupport (X := X) w T := rfl

/-- The heights of the species nodes are the library's. -/
theorem speciesHeight_eq (σ : CasterChallenge.SpeciesTree X) (S : Finset X) :
    CasterChallenge.speciesHeight σ S = Phylogenetics.speciesHeight (toLibSpeciesTree σ) S := rfl

/-- The tops of the populations are the library's. -/
theorem populationTop_eq (σ : CasterChallenge.SpeciesTree X) (A : Finset X) :
    CasterChallenge.populationTop σ A = Phylogenetics.populationTop (toLibSpeciesTree σ) A := rfl

/-- The branch of the species tree in which a lineage lies is the library's. -/
theorem mscBranchAt_eq (σ : CasterChallenge.SpeciesTree X) (C : Finset X) (h : ℝ) :
    CasterChallenge.mscBranchAt σ C h = Wastral.mscBranchAt (toLibSpeciesTree σ) C h := rfl

omit [DecidableEq X] in
/-- The waiting times read from the sources are the library's. -/
theorem wait_eq (ω : CasterChallenge.MSCSources X) (A : Finset X) (n : ℕ) :
    ω.wait A n = Phylogenetics.MSCSources.wait ω A n := rfl

omit [DecidableEq X] in
/-- The choices of pairs read from the sources are the library's. -/
theorem pick_eq (ω : CasterChallenge.MSCSources X) (A : Finset X) (n : ℕ) :
    ω.pick A n = Phylogenetics.MSCSources.pick ω A n := rfl

omit [DecidableEq X] in
/-- The law of the sources is the library's. -/
theorem mscSourcesLaw_eq : CasterChallenge.mscSourcesLaw X = Phylogenetics.mscSourcesLaw X := rfl

/-- **The lineages leaving each population are the library's**, by strong induction on the
number of taxa of the cluster: the lineages entering a population are those leaving its children,
and Kingman's coalescent in it commutes with `toLibTimedTree`. -/
theorem map_mscLineages (σ : CasterChallenge.SpeciesTree X) (ω : CasterChallenge.MSCSources X)
    (A : Finset X) :
    (CasterChallenge.mscLineages σ ω A).map toLibTimedTree =
      Phylogenetics.mscLineages (toLibSpeciesTree σ) ω A := by
  induction h : A.card using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    rw [CasterChallenge.mscLineages.eq_1, Phylogenetics.mscLineages.eq_1, map_coalescePopulation,
      List.map_append, List.map_flatMap]
    congr 2
    · split_ifs <;> simp [toLibTimedTree_leaf, speciesHeight_eq]
    · rw [List.flatMap_subtype (g := fun B => (CasterChallenge.mscLineages σ ω B).map
          toLibTimedTree) fun _ _ => rfl,
        List.flatMap_subtype (g := fun B => Phylogenetics.mscLineages (toLibSpeciesTree σ) ω B)
          fun _ _ => rfl, List.unattach_attach, List.unattach_attach]
      refine List.flatMap_congr fun B hB => ?_
      have hBA : B ⊂ A := (Finset.mem_filter.1 (Finset.mem_toList.1 hB)).2.1
      exact ih _ (h ▸ Finset.card_lt_card hBA) B rfl

/-- **The gene tree of the sources is the library's.** -/
theorem toLibTimedTree_mscGeneTree (σ : CasterChallenge.SpeciesTree X)
    (ω : CasterChallenge.MSCSources X) :
    toLibTimedTree (CasterChallenge.mscGeneTree σ ω) =
      Phylogenetics.mscGeneTree (toLibSpeciesTree σ) ω := by
  rw [CasterChallenge.mscGeneTree, Phylogenetics.mscGeneTree, ← map_mscLineages]
  exact List.headD_map.symm

/-- The length in substitution units of an edge of the gene tree is the library's. -/
theorem mscSuLength_eq (σ : CasterChallenge.SpeciesTree X) (ρ : CasterChallenge.MSCRateField X)
    (T : CasterChallenge.TimedTree X) :
    CasterChallenge.mscSuLength σ ρ T =
      Wastral.mscSuLength (toLibSpeciesTree σ) ρ (toLibTimedTree T) := by
  funext C
  simp only [CasterChallenge.mscSuLength, Wastral.mscSuLength, parentHeight_eq]
  rfl

end MSC

/-! ### The law of a site -/

section Sites

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **The pattern law on a rooted tree is the library's**, read through `nucEquiv`: the
assignments of bases to the clusters correspond through `nucEquiv`, and so do the root
frequencies and the transition probabilities. -/
theorem treePatternProb_eq (H : Finset (Finset X)) (len : Finset X → ℝ)
    (π : CasterChallenge.Nucleotide → ℝ)
    (Q : Matrix CasterChallenge.Nucleotide CasterChallenge.Nucleotide ℝ)
    (x : X → CasterChallenge.Nucleotide) :
    CasterChallenge.treePatternProb H len π Q x =
      Phylogenetics.treePatternProb H len (toLibFreq π) (toLibMatrix Q) (nucEquiv ∘ x) := by
  unfold CasterChallenge.treePatternProb Phylogenetics.treePatternProb
  refine Fintype.sum_equiv (Equiv.piCongrRight fun _ => nucEquiv) _ _ fun s => ?_
  simp only [Equiv.piCongrRight_apply, Pi.map_apply, Function.comp_apply,
    EmbeddingLike.apply_eq_iff_eq, toLibFreq_nucEquiv, ← toLibMatrix_transition, toLibMatrix_apply,
    CasterChallenge.transition]
  congr!

/-- **The law of the site pattern of a gene is the library's**, on the input gene tree of the
variable-rate model for the sources `p.1` and the rate field `ρ p.2`. -/
theorem sitePatternProb_eq (σ : CasterChallenge.SpeciesTree X) {Ω' : Type*}
    (ρ : Ω' → CasterChallenge.MSCRateField X) (p : CasterChallenge.MSCSources X × Ω')
    (π : CasterChallenge.Nucleotide → ℝ)
    (Q : Matrix CasterChallenge.Nucleotide CasterChallenge.Nucleotide ℝ)
    (x : X → CasterChallenge.Nucleotide) :
    CasterChallenge.sitePatternProb σ (ρ p.2) p.1 π Q x =
      Caster.sitePatternProb (Wastral.mscVariableGeneTree (toLibSpeciesTree σ) ρ p) (toLibFreq π)
        (toLibMatrix Q) (nucEquiv ∘ x) := by
  rw [CasterChallenge.sitePatternProb, treePatternProb_eq, Caster.sitePatternProb,
    Wastral.mscVariableGeneTree, Wastral.mscSuGeneTree, ← toLibTimedTree_mscGeneTree,
    ← mscSuLength_eq, toLibTimedTree_clusters]

end Sites

end Caster.Bridge
