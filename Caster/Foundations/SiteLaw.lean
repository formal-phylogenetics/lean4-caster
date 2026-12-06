module

public import Caster.Foundations.Substitution
public import Phylogenetics.Hierarchy.Basic

/-!
# The law of a site pattern on a tree

A site evolves along a rooted tree with branch lengths: the state at the root is drawn from `π`,
and each branch, of length `ℓ`, transforms the state of its parent by the transition matrix
`exp (ℓ • Q)`. The *site pattern* is the vector of states at the leaves.

* `quartetPatternProb π Q ℓa ℓb ℓc ℓd ℓx`: the law of the pattern at the leaves `a, b, c, d` of the
  unrooted quartet tree `ab|cd` with pendant lengths `ℓa, …, ℓd` and internal length `ℓx`, rooted
  at the node of `a` and `b` (Zhang, Nielsen, Mirarab 2025, supplementary eq. S24).
* `quartetPairProb`: the law of a pair of sites that evolve independently on the same tree.
* `treePatternProb H len π Q`: the law of the pattern on the rooted tree with clusters `H` and
  length `len A` on the edge above each cluster `A`.
* `treePatternProb_marginal`: summing out the leaves outside a set `S` gives the law on the
  induced tree, whose edges carry the sums of the lengths of the edges they merge, when `π` is
  stationary.
* `treePatternProb_root`: when `Q` is reversible with respect to `π`, the law does not depend on
  the position of the root (the pulley principle): on four leaves it is `quartetPatternProb` with
  the unrooted lengths.
-/

@[expose] public noncomputable section

open Finset

namespace Phylogenetics

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **The pattern law on a quartet tree** (eq. S24): the state at the node of `a` and `b` is drawn
from `π`; the branches transform it independently. -/
def quartetPatternProb (π : α → ℝ) (Q : Matrix α α ℝ) (ℓa ℓb ℓc ℓd ℓx : ℝ)
    (xa xb xc xd : α) : ℝ :=
  ∑ u, ∑ v, π u * transition Q ℓa u xa * transition Q ℓb u xb * transition Q ℓx u v *
    transition Q ℓc v xc * transition Q ℓd v xd

/-- The law of a pair of sites evolving independently on the same quartet tree. -/
def quartetPairProb (π : α → ℝ) (Q : Matrix α α ℝ) (ℓa ℓb ℓc ℓd ℓx : ℝ)
    (xa xb xc xd : α × α) : ℝ :=
  quartetPatternProb π Q ℓa ℓb ℓc ℓd ℓx xa.1 xb.1 xc.1 xd.1 *
    quartetPatternProb π Q ℓa ℓb ℓc ℓd ℓx xa.2 xb.2 xc.2 xd.2

section Tree

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **The pattern law on a rooted tree** with clusters `H` (a hierarchy) and length `len A` on the
edge above each cluster `A`: the sum, over the assignments `s` of states to the clusters that give
the pattern `x` at the leaves, of `π (s univ)` times the transition probabilities along the
edges. -/
def treePatternProb (H : Finset (Finset X)) (len : Finset X → ℝ) (π : α → ℝ) (Q : Matrix α α ℝ)
    (x : X → α) : ℝ :=
  ∑ s : H → α,
    if ∀ (a : X) (h : {a} ∈ H), s ⟨{a}, h⟩ = x a then
      (if h : (univ : Finset X) ∈ H then π (s ⟨univ, h⟩) else 0) *
        ∏ A : H, if hA : A.1 ≠ univ ∧ parentCluster H A.1 ∈ H then
          transition Q (len A.1) (s ⟨parentCluster H A.1, hA.2⟩) (s A) else 1
    else 0

/-- The law of a pair of sites evolving independently on the same rooted tree. -/
def treePairProb (H : Finset (Finset X)) (len : Finset X → ℝ) (π : α → ℝ) (Q : Matrix α α ℝ)
    (x : X → α × α) : ℝ :=
  treePatternProb H len π Q (fun a => (x a).1) * treePatternProb H len π Q (fun a => (x a).2)

/-- The length of the edge above the cluster `C` of the tree induced on `S`: the sum of the
lengths of the edges above the clusters of `H` whose trace on `S` is `C`. -/
def restrictLen (H : Finset (Finset X)) (len : Finset X → ℝ) (S : Finset X) (C : Finset S) : ℝ :=
  ∑ A ∈ H with A ≠ univ ∧ A.subtype (· ∈ S) = C, len A

/-- **Marginalization.** For a stationary `π` and a rate matrix `Q`, summing the pattern law over
the states of the leaves outside `S` gives the pattern law on the induced tree on `S`. -/
theorem treePatternProb_marginal {H : Finset (Finset X)} (hH : IsHierarchy H)
    {len : Finset X → ℝ} (hlen : ∀ A ∈ H, 0 ≤ len A) {π : α → ℝ} {Q : Matrix α α ℝ}
    (hQ : IsRateMatrix Q) (hπ : IsStationary π Q) (S : Finset X) (hS : S.Nonempty)
    (y : S → α) :
    ∑ x : X → α with ∀ a : S, x a = y a, treePatternProb H len π Q x =
      treePatternProb (restrictClusters S H) (restrictLen H len S) π Q y := by
  sorry

/-- The length of the edge of the unrooted tree of `H` with side `A`: the edges above `A` and
above `Aᶜ` (at most one of them, unless they are the two edges at the root, which merge). -/
def unrootedLen (H : Finset (Finset X)) (len : Finset X → ℝ) (A : Finset X) : ℝ :=
  ∑ C ∈ H with C ≠ univ ∧ (C = A ∨ C = Aᶜ), len C

/-- **The pulley principle on four leaves.** For a reversible `Q` with stationary `π`, the
pattern law on a rooted binary tree on the four leaves `a, b, c, d` whose unrooted topology is
`ab|cd` is `quartetPatternProb` with the unrooted lengths of its pendant edges and of its internal
edge: it does not depend on where the root is. -/
theorem treePatternProb_quartet {H : Finset (Finset X)} (hH : IsBinaryHierarchy H)
    {len : Finset X → ℝ} {π : α → ℝ} {Q : Matrix α α ℝ} (hQ : IsRateMatrix Q)
    (hπ : IsStationary π Q) (hrev : IsReversible π Q) {a b c d : X}
    (hX : (univ : Finset X) = {a, b, c, d}) (hd : [a, b, c, d].Nodup)
    (hab : {a, b} ∈ unroot H) (x : X → α) :
    treePatternProb H len π Q x =
      quartetPatternProb π Q (unrootedLen H len {a}) (unrootedLen H len {b})
        (unrootedLen H len {c}) (unrootedLen H len {d}) (unrootedLen H len {a, b})
        (x a) (x b) (x c) (x d) := by
  sorry

end Tree

end Phylogenetics
