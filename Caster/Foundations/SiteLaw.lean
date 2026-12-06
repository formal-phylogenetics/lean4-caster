module

public import Caster.Foundations.Substitution
public import Phylogenetics.Hierarchy.Basic
import Caster.Foundations.SiteLawAux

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
* `treePatternProb_quartet`: when `Q` is reversible with respect to `π`, the law does not depend
  on the position of the root (the pulley principle): on four leaves it is `quartetPatternProb`
  with the unrooted lengths.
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


/-- The law of a pattern `x` is the law with the evidence of `x` at the leaves. -/
private theorem treePatternProb_eq_siteLaw_sum [Inhabited α] {H : Finset (Finset X)}
    (hH : IsHierarchy H) (len : Finset X → ℝ) (π : α → ℝ) (Q : Matrix α α ℝ) (x : X → α) :
    treePatternProb H len π Q x =
      siteLaw_sum H H len π Q (siteLaw_leafEv fun a i => if i = x a then 1 else 0) := by
  unfold treePatternProb siteLaw_sum
  refine sum_congr rfl fun s _ => ?_
  rw [siteLaw_weight_leafEv hH.2.1]
  have ht : ∀ A (h : A ∈ H), siteLaw_ext H s A = s ⟨A, h⟩ := fun A h => dite_eq_left h
  have hT : (∏ A : H, if hA : A.1 ≠ univ ∧ parentCluster H A.1 ∈ H then
        transition Q (len A.1) (s ⟨parentCluster H A.1, hA.2⟩) (s A) else 1) =
      ∏ A ∈ H.erase univ,
        transition Q (len A) (siteLaw_ext H s (parentCluster H A)) (siteLaw_ext H s A) := by
    rw [← filter_ne' H univ, prod_filter, ← prod_coe_sort H]
    refine prod_congr rfl fun A _ => ?_
    by_cases hAu : A.1 = univ
    · simp [hAu]
    · have hP := hH.parentCluster_mem A.2 hAu
      rw [dite_eq_left ⟨hAu, hP⟩, ht _ hP, ht _ A.2]
      simp [hAu]
  have hleaf : (∀ (a : X) (h : {a} ∈ H), s ⟨{a}, h⟩ = x a) ↔
      ∀ a, siteLaw_ext H s {a} = x a :=
    ⟨fun h a => (ht {a} (hH.2.1 a)).trans (h a (hH.2.1 a)),
      fun h a ha => (ht {a} ha).symm.trans (h a)⟩
  rw [dite_eq_left hH.1, hT, ← ht univ hH.1, prod_boole]
  by_cases hx : ∀ a, siteLaw_ext H s {a} = x a
  · rw [ite_eq_left (hleaf.2 hx), ite_eq_left fun a _ => hx a]
    ring
  · rw [ite_eq_right (fun h => hx (hleaf.1 h)), ite_eq_right fun h => hx fun a => h a (mem_univ a)]
    ring

/-- Summing the indicator of the pattern at the leaves over the patterns that agree with `y` on
`S` gives the indicator of `y` on the leaves of `S`. -/
private theorem siteLaw_sum_leaf_indicator (S : Finset X) (y : S → α) (t : Finset X → α) :
    ∑ x : X → α with ∀ a : S, x a = y a, ∏ a, (if t {a} = x a then (1 : ℝ) else 0) =
      ∏ a, siteLaw_restrictEv S y a (t {a}) := by
  have h1 : ∀ x : X → α, ∏ a, (if t {a} = x a then (1 : ℝ) else 0) =
      if x = fun a => t {a} then 1 else 0 := by
    intro x
    rw [prod_boole]
    congr 1
    apply propext
    constructor
    · intro h
      funext a
      exact (h a (mem_univ a)).symm
    · rintro rfl a _
      rfl
  simp_rw [h1]
  rw [sum_ite_eq']
  by_cases hy : ∀ a : S, t {a.1} = y a
  · rw [ite_eq_left (mem_filter.2 ⟨mem_univ _, hy⟩)]
    refine (prod_eq_one fun a _ => ?_).symm
    by_cases ha : a ∈ S
    · simp [siteLaw_restrictEv, ha, hy ⟨a, ha⟩]
    · simp [siteLaw_restrictEv, ha]
  · rw [ite_eq_right fun h => hy (mem_filter.1 h).2]
    push Not at hy
    obtain ⟨a, ha⟩ := hy
    refine (prod_eq_zero (mem_univ a.1) ?_).symm
    simp [siteLaw_restrictEv, a.2, ha]

set_option linter.unusedVariables false in
/-- **Marginalization.** For a stationary `π` and a rate matrix `Q`, summing the pattern law over
the states of the leaves outside `S` gives the pattern law on the induced tree on `S`. By the
pruning recursion: the subtrees with no leaf in `S` carry no evidence since the rows of the
transition matrices sum to one, a chain of clusters with the same trace on `S` acts as one edge of
the summed length (Chapman–Kolmogorov), and the edges above the smallest cluster containing `S`
leave `π` unchanged (stationarity). The lengths need not be nonnegative. -/
theorem treePatternProb_marginal {H : Finset (Finset X)} (hH : IsHierarchy H)
    {len : Finset X → ℝ} (hlen : ∀ A ∈ H, 0 ≤ len A) {π : α → ℝ} {Q : Matrix α α ℝ}
    (hQ : IsRateMatrix Q) (hπ : IsStationary π Q) (S : Finset X) (hS : S.Nonempty)
    (y : S → α) :
    ∑ x : X → α with ∀ a : S, x a = y a, treePatternProb H len π Q x =
      treePatternProb (restrictClusters S H) (restrictLen H len S) π Q y := by
  rcases isEmpty_or_nonempty α with hα | hα
  · have : Nonempty X := ⟨hS.choose⟩
    have : Nonempty (restrictClusters S H) := ⟨⟨univ, (hH.restrict S hS).1⟩⟩
    simp [treePatternProb]
  inhabit α
  have hH' := hH.restrict S hS
  have hL : ∑ x : X → α with ∀ a : S, x a = y a, treePatternProb H len π Q x =
      siteLaw_sum H H len π Q (siteLaw_leafEv (siteLaw_restrictEv S y)) := by
    simp_rw [treePatternProb_eq_siteLaw_sum hH]
    unfold siteLaw_sum
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    simp_rw [siteLaw_weight_leafEv hH.2.1]
    rw [← sum_mul, ← mul_sum]
    congr 2
    exact siteLaw_sum_leaf_indicator S y _
  rw [hL, siteLaw_sum_eq_cond hH, treePatternProb_eq_siteLaw_sum hH', siteLaw_sum_eq_cond hH']
  have huS : ((univ : Finset X) ∩ S).Nonempty := by rwa [univ_inter]
  have htu : (univ : Finset X).subtype (· ∈ S) = univ := by
    ext
    simp
  simp_rw [siteLaw_cond_restrict hH hS len (restrictLen H len S) (fun _ => rfl) hQ y univ hH.1
    huS, htu, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← siteLaw_stationary hπ (siteLaw_chainLen H len S univ) j, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  ring

/-- The length of the edge of the unrooted tree of `H` with side `A`: the edges above `A` and
above `Aᶜ` (at most one of them, unless they are the two edges at the root, which merge). -/
def unrootedLen (H : Finset (Finset X)) (len : Finset X → ℝ) (A : Finset X) : ℝ :=
  ∑ C ∈ H with C ≠ univ ∧ (C = A ∨ C = Aᶜ), len C


/-- In a binary hierarchy, the children of the parent of a cluster `A ≠ univ` are `A` and its
sibling, the rest of the parent. -/
private theorem siteLaw_binary_sibling {H : Finset (Finset X)} (hH : IsBinaryHierarchy H)
    {A : Finset X} (hA : A ∈ H) (hAu : A ≠ univ) :
    parentCluster H A \ A ∈ H ∧
      childClusters H (parentCluster H A) = {A, parentCluster H A \ A} := by
  have hH0 := hH.1
  have hP := hH0.parentCluster_mem hA hAu
  have hAP := hH0.ssubset_parentCluster hA hAu
  have hP2 : 2 ≤ #(parentCluster H A) := by
    have h1 := card_lt_card hAP
    have h2 := card_pos.2 (hH0.2.2.1 A hA)
    omega
  obtain ⟨B, C, hBC, hch⟩ :=
    card_eq_two.1 ((isBinaryHierarchy_iff_card_childClusters.1 hH).2 _ hP hP2)
  have hAch : A ∈ childClusters H (parentCluster H A) :=
    hH0.mem_childClusters_parentCluster hA hAu
  have hBch : B ∈ childClusters H (parentCluster H A) := hch ▸ mem_insert_self _ _
  have hCch : C ∈ childClusters H (parentCluster H A) :=
    hch ▸ mem_insert_of_mem (mem_singleton_self _)
  have hdisj := hH0.disjoint_of_mem_childClusters hBch hCch hBC
  have hsup : B ∪ C = parentCluster H A := by
    have := hH0.sup_childClusters hP2
    rwa [hch, sup_insert, sup_singleton] at this
  rw [hch] at hAch ⊢
  rcases mem_insert.1 hAch with hAB | hAC
  · have : parentCluster H A \ A = C := by
      rw [← hsup, hAB]
      exact union_sdiff_cancel_left hdisj
    rw [this, hAB]
    exact ⟨(mem_childClusters.1 hCch).1, rfl⟩
  · rw [mem_singleton] at hAC
    have : parentCluster H A \ A = B := by
      rw [← hsup, hAC]
      exact union_sdiff_cancel_right hdisj
    rw [this, hAC]
    exact ⟨(mem_childClusters.1 hBch).1, pair_comm _ _⟩

omit [DecidableEq X] in
/-- A set that crosses a cluster of a hierarchy (meets it, and neither contains the other) is not
a cluster. -/
private theorem siteLaw_not_mem_of_cross {H : Finset (Finset X)} (hH : IsHierarchy H)
    {A C : Finset X} (hA : A ∈ H) {p q r : X} (hpA : p ∈ A) (hpC : p ∈ C) (hqA : q ∉ A)
    (hqC : q ∈ C) (hrA : r ∈ A) (hrC : r ∉ C) : C ∉ H := by
  intro hC
  rcases hH.2.2.2 C hC A hA with h | h | h
  · exact hqA (h hqC)
  · exact hrC (h hrA)
  · exact disjoint_left.1 h hpC hpA

/-- The unrooted length of a side `A`: the length of the edge above `A`, if `A` is a cluster,
plus that of the edge above `Aᶜ`, if `Aᶜ` is one. -/
private theorem siteLaw_unrootedLen_eq (H : Finset (Finset X)) (len : Finset X → ℝ)
    {A : Finset X} (hA : A ≠ univ) (hA' : A.Nonempty) :
    unrootedLen H len A = (if A ∈ H then len A else 0) + (if Aᶜ ∈ H then len Aᶜ else 0) := by
  have hAc : Aᶜ ≠ univ := fun h => hA'.ne_empty ((compl_eq_univ_iff A).1 h)
  have hne : A ≠ Aᶜ := by
    obtain ⟨z, hz⟩ := hA'
    intro h
    have hz' := hz
    rw [h, mem_compl] at hz'
    exact hz' hz
  calc unrootedLen H len A =
      ∑ C ∈ H, ((if C = A then len C else 0) + (if C = Aᶜ then len C else 0)) := by
        rw [unrootedLen, sum_filter]
        refine sum_congr rfl fun C _ => ?_
        by_cases h1 : C = A
        · subst h1
          simp [hA, hne]
        · by_cases h2 : C = Aᶜ
          · subst h2
            simp [hAc, hne.symm]
          · simp [h1, h2]
    _ = _ := by rw [sum_add_distrib, sum_ite_eq', sum_ite_eq']

/-- The unrooted length of a side is that of its complement. -/
private theorem siteLaw_unrootedLen_compl (H : Finset (Finset X)) (len : Finset X → ℝ)
    (A : Finset X) : unrootedLen H len Aᶜ = unrootedLen H len A := by
  unfold unrootedLen
  congr 1
  ext C
  simp only [mem_filter, compl_compl]
  tauto

/-- `quartetPatternProb` is symmetric in the leaves `c` and `d`. -/
private theorem quartetPatternProb_swap (π : α → ℝ) (Q : Matrix α α ℝ) (ℓa ℓb ℓc ℓd ℓx : ℝ)
    (xa xb xc xd : α) :
    quartetPatternProb π Q ℓa ℓb ℓd ℓc ℓx xa xb xd xc =
      quartetPatternProb π Q ℓa ℓb ℓc ℓd ℓx xa xb xc xd := by
  unfold quartetPatternProb
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  ring

/-- For a reversible `Q`, `quartetPatternProb` is symmetric in the pairs `a, b` and `c, d`:
detailed balance moves the root across the internal edge. -/
private theorem quartetPatternProb_swap_pairs {π : α → ℝ} {Q : Matrix α α ℝ}
    (hrev : IsReversible π Q) (ℓa ℓb ℓc ℓd ℓx : ℝ) (xa xb xc xd : α) :
    quartetPatternProb π Q ℓc ℓd ℓa ℓb ℓx xc xd xa xb =
      quartetPatternProb π Q ℓa ℓb ℓc ℓd ℓx xa xb xc xd := by
  unfold quartetPatternProb
  rw [sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  have h := siteLaw_reversible hrev ℓx u v
  linear_combination (transition Q ℓa u xa * transition Q ℓb u xb * transition Q ℓc v xc *
    transition Q ℓd v xd) * h.symm

/-- The pattern law on the rooted quartet `((a, b), (c, d))` with the root on the internal edge,
of lengths `ℓ₁` above `ab` and `ℓ₂` above `cd`: detailed balance moves the root to the node of
`a` and `b`, and Chapman–Kolmogorov merges the two edges. -/
private theorem siteLaw_quartet_balanced {π : α → ℝ} {Q : Matrix α α ℝ}
    (hrev : IsReversible π Q) (ℓ₁ ℓ₂ ℓa ℓb ℓc ℓd : ℝ) (xa xb xc xd : α) :
    ∑ r, π r * ((∑ u, transition Q ℓ₁ r u * (transition Q ℓa u xa * transition Q ℓb u xb)) *
      (∑ v, transition Q ℓ₂ r v * (transition Q ℓc v xc * transition Q ℓd v xd))) =
    quartetPatternProb π Q ℓa ℓb ℓc ℓd (ℓ₁ + ℓ₂) xa xb xc xd := by
  calc _ = ∑ r, ∑ u, ∑ v, π r * transition Q ℓ₁ r u * transition Q ℓa u xa *
        transition Q ℓb u xb * transition Q ℓ₂ r v * transition Q ℓc v xc *
        transition Q ℓd v xd := by
        refine sum_congr rfl fun r _ => ?_
        rw [sum_mul_sum, mul_sum]
        refine sum_congr rfl fun u _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun v _ => ?_
        ring
    _ = ∑ u, ∑ v, ∑ r, π r * transition Q ℓ₁ r u * transition Q ℓa u xa *
        transition Q ℓb u xb * transition Q ℓ₂ r v * transition Q ℓc v xc *
        transition Q ℓd v xd := by
        rw [sum_comm]
        refine sum_congr rfl fun u _ => ?_
        rw [sum_comm]
    _ = _ := by
        unfold quartetPatternProb
        refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
        simp only [siteLaw_transition_add, mul_sum, sum_mul]
        refine sum_congr rfl fun r _ => ?_
        have h := siteLaw_reversible hrev ℓ₁ u r
        linear_combination (transition Q ℓa u xa * transition Q ℓb u xb *
          transition Q ℓ₂ r v * transition Q ℓc v xc * transition Q ℓd v xd) * h.symm

/-- The pattern law on the rooted caterpillar `(((a, b), c), d)`, with lengths `ℓab` above `ab`
and `ℓP` above `abc`: detailed balance moves the root to the node of `a` and `b`, and
Chapman–Kolmogorov merges the edges above `abc` and `d`. -/
private theorem siteLaw_quartet_caterpillar {π : α → ℝ} {Q : Matrix α α ℝ}
    (hrev : IsReversible π Q) (ℓP ℓab ℓa ℓb ℓc ℓd : ℝ) (xa xb xc xd : α) :
    ∑ r, π r * ((∑ w, transition Q ℓP r w *
      ((∑ u, transition Q ℓab w u * (transition Q ℓa u xa * transition Q ℓb u xb)) *
        transition Q ℓc w xc)) * transition Q ℓd r xd) =
    quartetPatternProb π Q ℓa ℓb ℓc (ℓd + ℓP) ℓab xa xb xc xd := by
  calc _ = ∑ r, ∑ w, ∑ u, π r * transition Q ℓP r w * transition Q ℓab w u *
        transition Q ℓa u xa * transition Q ℓb u xb * transition Q ℓc w xc *
        transition Q ℓd r xd := by
        refine sum_congr rfl fun r _ => ?_
        simp only [mul_sum, sum_mul]
        refine sum_congr rfl fun w _ => sum_congr rfl fun u _ => ?_
        ring
    _ = ∑ u, ∑ w, ∑ r, π r * transition Q ℓP r w * transition Q ℓab w u *
        transition Q ℓa u xa * transition Q ℓb u xb * transition Q ℓc w xc *
        transition Q ℓd r xd := by
        rw [sum_congr rfl fun r _ => sum_comm, sum_comm]
        exact sum_congr rfl fun u _ => sum_comm
    _ = _ := by
        unfold quartetPatternProb
        refine sum_congr rfl fun u _ => sum_congr rfl fun w _ => ?_
        rw [add_comm ℓd ℓP]
        simp only [siteLaw_transition_add, mul_sum]
        refine sum_congr rfl fun r _ => ?_
        have h₁ := siteLaw_reversible hrev ℓab u w
        have h₂ := siteLaw_reversible hrev ℓP w r
        linear_combination (transition Q ℓa u xa * transition Q ℓb u xb *
          transition Q ℓc w xc * transition Q ℓd r xd) *
            (transition Q ℓP w r * h₁.symm + transition Q ℓab w u * h₂.symm)


/-- The pulley principle on a rooted binary tree on `a, b, c, d` in which `{a, b}` is a cluster
whose parent contains `c`: the root is on the internal edge (the parent is the root, with the
children `{a, b}` and `{c, d}`), or on the pendant edge of `d` (the parent is `{a, b, c}`). -/
private theorem siteLaw_quartet_core [Inhabited α] {H : Finset (Finset X)}
    (hH : IsBinaryHierarchy H) (len : Finset X → ℝ) {π : α → ℝ} {Q : Matrix α α ℝ}
    (hrev : IsReversible π Q) {a b c d : X} (hall : ∀ z, z = a ∨ z = b ∨ z = c ∨ z = d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (habH : {a, b} ∈ H) (hcP : c ∈ parentCluster H {a, b}) (x : X → α) :
    treePatternProb H len π Q x =
      quartetPatternProb π Q (unrootedLen H len {a}) (unrootedLen H len {b})
        (unrootedLen H len {c}) (unrootedLen H len {d}) (unrootedLen H len {a, b})
        (x a) (x b) (x c) (x d) := by
  have hH0 := hH.1
  rw [treePatternProb_eq_siteLaw_sum hH0, siteLaw_sum_eq_cond hH0]
  set L := siteLaw_cond H H len Q (siteLaw_leafEv fun z i => if i = x z then 1 else 0) with hL
  have hsu : ∀ p q : X, p ≠ q → ({p} : Finset X) ≠ univ := by
    intro p q hpq h
    have : q ∈ ({p} : Finset X) := by
      rw [h]
      exact mem_univ q
    exact hpq (mem_singleton.1 this).symm
  have hleaf : ∀ z (ℓ : ℝ) (i : α), ∑ j, transition Q ℓ i j * L {z} j = transition Q ℓ i (x z) := by
    intro z ℓ i
    simp [L, siteLaw_cond_leaf hH0]
  have hnode : ∀ A B C : Finset X, (∀ z, {z} ≠ A) → childClusters H A = {B, C} → B ≠ C →
      ∀ i, L A i = (∑ j, transition Q (len B) i j * L B j) *
        (∑ j, transition Q (len C) i j * L C j) := by
    intro A B C hA hch hBC i
    rw [hL, siteLaw_cond_node len Q _ hA, hch, prod_pair hBC]
  have hns : ∀ A : Finset X, ∀ p q, p ∈ A → q ∈ A → p ≠ q → ∀ z, {z} ≠ A := by
    intro A p q hp hq hpq z hz
    rw [← hz, mem_singleton] at hp hq
    exact hpq (hp.trans hq.symm)
  have hLpair : ∀ p q : X, p ≠ q → ∀ i,
      L {p, q} i = transition Q (len {p}) i (x p) * transition Q (len {q}) i (x q) := by
    intro p q hpq i
    have hch : childClusters H {p, q} = {{p}, {q}} :=
      hH0.childClusters_eq_pair (hH0.2.1 p) (hH0.2.1 q) (disjoint_singleton.2 hpq)
        (insert_eq p {q}).symm
    rw [hnode {p, q} {p} {q} (hns _ p q (by simp) (by simp) hpq) hch
      (fun h => hpq (singleton_inj.1 h)), hleaf, hleaf]
  have hcross := @siteLaw_not_mem_of_cross X _ H hH0
  have habu : ({a, b} : Finset X) ≠ univ := fun h => by
    have : c ∈ ({a, b} : Finset X) := h ▸ mem_univ c
    simp [hac.symm, hbc.symm] at this
  set P := parentCluster H {a, b} with hPdef
  have hP : P ∈ H := hH0.parentCluster_mem habH habu
  have habP : {a, b} ⊂ P := hH0.ssubset_parentCluster habH habu
  have haP : a ∈ P := habP.subset (by simp)
  have hbP : b ∈ P := habP.subset (by simp)
  obtain ⟨hsibH, hchP⟩ := siteLaw_binary_sibling hH habH habu
  have hula : unrootedLen H len {a} = len {a} := by
    rw [siteLaw_unrootedLen_eq H len (hsu a b hab)
      (singleton_nonempty a), ite_eq_left (hH0.2.1 a),
      ite_eq_right (hcross habH (p := b) (q := c) (r := a) (by simp) (by simp [hab.symm])
        (by simp [hac.symm, hbc.symm]) (by simp [hac.symm]) (by simp) (by simp)), add_zero]
  have hulb : unrootedLen H len {b} = len {b} := by
    rw [siteLaw_unrootedLen_eq H len (hsu b a hab.symm)
      (singleton_nonempty b), ite_eq_left (hH0.2.1 b),
      ite_eq_right (hcross habH (p := a) (q := c) (r := b) (by simp) (by simp [hab])
        (by simp [hac.symm, hbc.symm]) (by simp [hbc.symm]) (by simp) (by simp)), add_zero]
  by_cases hdP : d ∈ P
  · -- the root is on the internal edge
    have hPu : P = univ := eq_univ_of_forall fun z => by
      rcases hall z with rfl | rfl | rfl | rfl <;> assumption
    have hsib : P \ {a, b} = {c, d} := by
      ext z
      rw [hPu]
      rcases hall z with rfl | rfl | rfl | rfl <;>
        simp [hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm,
          hcd.symm]
    have hcdH : {c, d} ∈ H := hsib ▸ hsibH
    have hcompl : ({a, b} : Finset X)ᶜ = {c, d} := by
      rw [← hsib, hPu, compl_eq_univ_sdiff]
    have hchU : childClusters H univ = {{a, b}, {c, d}} := by
      rw [← hPu, hchP, hsib]
    have hne : ({a, b} : Finset X) ≠ {c, d} := fun h => by
      have : a ∈ ({c, d} : Finset X) := h ▸ mem_insert_self a {b}
      simp [hac, had] at this
    have hLU : ∀ r, L univ r =
        (∑ j, transition Q (len {a, b}) r j *
          (transition Q (len {a}) j (x a) * transition Q (len {b}) j (x b))) *
        (∑ j, transition Q (len {c, d}) r j *
          (transition Q (len {c}) j (x c) * transition Q (len {d}) j (x d))) := by
      intro r
      rw [hnode univ {a, b} {c, d} (hns univ a b (mem_univ a) (mem_univ b) hab) hchU hne]
      simp_rw [hLpair a b hab, hLpair c d hcd]
    have hulc : unrootedLen H len {c} = len {c} := by
      rw [siteLaw_unrootedLen_eq H len (hsu c a hac.symm)
        (singleton_nonempty c), ite_eq_left (hH0.2.1 c),
        ite_eq_right (hcross hcdH (p := d) (q := a) (r := c) (by simp) (by simp [hcd.symm])
          (by simp [hac, had]) (by simp [hac]) (by simp) (by simp)), add_zero]
    have huld : unrootedLen H len {d} = len {d} := by
      rw [siteLaw_unrootedLen_eq H len (hsu d a had.symm)
        (singleton_nonempty d), ite_eq_left (hH0.2.1 d),
        ite_eq_right (hcross hcdH (p := c) (q := a) (r := d) (by simp) (by simp [hcd])
          (by simp [hac, had]) (by simp [had]) (by simp) (by simp)), add_zero]
    have hulab : unrootedLen H len {a, b} = len {a, b} + len {c, d} := by
      rw [siteLaw_unrootedLen_eq H len habu (insert_nonempty a {b}), ite_eq_left habH, hcompl,
        ite_eq_left hcdH]
    simp_rw [hLU]
    rw [hula, hulb, hulc, huld, hulab]
    exact siteLaw_quartet_balanced hrev _ _ _ _ _ _ _ _ _ _
  · -- the root is on the pendant edge of `d`
    have hPeq : P = {a, b, c} := by
      ext z
      rcases hall z with rfl | rfl | rfl | rfl <;>
        simp [haP, hbP, hcP, hdP, had.symm, hbd.symm, hcd.symm]
    have hPu : P ≠ univ := fun h => hdP (h ▸ mem_univ d)
    have hsib : P \ {a, b} = {c} := by
      ext z
      rw [hPeq]
      rcases hall z with rfl | rfl | rfl | rfl <;>
        simp [hab, hac, hbc, hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm]
    have hchP' : childClusters H P = {{a, b}, {c}} := by rw [hchP, hsib]
    have hne : ({a, b} : Finset X) ≠ {c} := fun h => by
      have : a ∈ ({c} : Finset X) := h ▸ mem_insert_self a {b}
      simp [hac] at this
    have hLP : ∀ w, L P w =
        (∑ j, transition Q (len {a, b}) w j *
          (transition Q (len {a}) j (x a) * transition Q (len {b}) j (x b))) *
        transition Q (len {c}) w (x c) := by
      intro w
      rw [hnode P {a, b} {c} (hns P a b haP hbP hab) hchP' hne, hleaf]
      simp_rw [hLpair a b hab]
    obtain ⟨hsib2H, hchR⟩ := siteLaw_binary_sibling hH hP hPu
    have hPR : P ⊂ parentCluster H P := hH0.ssubset_parentCluster hP hPu
    have hRu : parentCluster H P = univ := by
      obtain ⟨z, hzR, hzP⟩ := exists_of_ssubset hPR
      have hdR : d ∈ parentCluster H P := by
        rcases hall z with rfl | rfl | rfl | rfl
        · exact absurd haP hzP
        · exact absurd hbP hzP
        · exact absurd hcP hzP
        · exact hzR
      exact eq_univ_of_forall fun z => by
        rcases hall z with rfl | rfl | rfl | rfl
        · exact hPR.subset haP
        · exact hPR.subset hbP
        · exact hPR.subset hcP
        · exact hdR
    have hsib2 : parentCluster H P \ P = {d} := by
      ext z
      rw [hRu, hPeq]
      rcases hall z with rfl | rfl | rfl | rfl <;>
        simp [hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm,
          hcd.symm]
    have hchU : childClusters H univ = {P, {d}} := by rw [← hRu, hchR, hsib2]
    have hne' : P ≠ {d} := fun h => by
      have : a ∈ ({d} : Finset X) := h ▸ haP
      simp [had] at this
    have hLU : ∀ r, L univ r =
        (∑ w, transition Q (len P) r w * L P w) * transition Q (len {d}) r (x d) := by
      intro r
      rw [hnode univ P {d} (hns univ a b (mem_univ a) (mem_univ b) hab) hchU hne', hleaf]
    have hcompl_d : ({d} : Finset X)ᶜ = P := by
      rw [← hsib2, hRu]
      ext z
      simp
    have hcompl : ({a, b} : Finset X)ᶜ = {c, d} := by
      ext z
      rcases hall z with rfl | rfl | rfl | rfl <;>
        simp [hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm,
          hcd.symm]
    have hulc : unrootedLen H len {c} = len {c} := by
      rw [siteLaw_unrootedLen_eq H len (hsu c a hac.symm)
        (singleton_nonempty c), ite_eq_left (hH0.2.1 c),
        ite_eq_right (hcross hP (p := a) (q := d) (r := c) haP (by simp [hac]) hdP
          (by simp [hcd.symm]) hcP (by simp)), add_zero]
    have huld : unrootedLen H len {d} = len {d} + len P := by
      rw [siteLaw_unrootedLen_eq H len (hsu d a had.symm)
        (singleton_nonempty d), ite_eq_left (hH0.2.1 d), hcompl_d, ite_eq_left hP]
    have hulab : unrootedLen H len {a, b} = len {a, b} := by
      rw [siteLaw_unrootedLen_eq H len habu (insert_nonempty a {b}), ite_eq_left habH, hcompl,
        ite_eq_right (hcross hP (p := c) (q := d) (r := a) hcP (by simp) hdP (by simp) haP
          (by simp [hac, had])), add_zero]
    simp_rw [hLU, hLP]
    rw [hula, hulb, hulc, huld, hulab]
    exact siteLaw_quartet_caterpillar hrev _ _ _ _ _ _ _ _ _ _

set_option linter.unusedVariables false in
/-- **The pulley principle on four leaves.** For a reversible `Q` with stationary `π`, the
pattern law on a rooted binary tree on the four leaves `a, b, c, d` whose unrooted topology is
`ab|cd` is `quartetPatternProb` with the unrooted lengths of its pendant edges and of its internal
edge: it does not depend on where the root is. The root is on the internal edge or on a pendant
edge; in each case the pruning recursion computes the law, detailed balance moves the root to the
node of `a` and `b`, and Chapman–Kolmogorov merges the two edges at the root. Reversibility alone
is used. -/
theorem treePatternProb_quartet {H : Finset (Finset X)} (hH : IsBinaryHierarchy H)
    {len : Finset X → ℝ} {π : α → ℝ} {Q : Matrix α α ℝ} (hQ : IsRateMatrix Q)
    (hπ : IsStationary π Q) (hrev : IsReversible π Q) {a b c d : X}
    (hX : (univ : Finset X) = {a, b, c, d}) (hd : [a, b, c, d].Nodup)
    (hab : {a, b} ∈ unroot H) (x : X → α) :
    treePatternProb H len π Q x =
      quartetPatternProb π Q (unrootedLen H len {a}) (unrootedLen H len {b})
        (unrootedLen H len {c}) (unrootedLen H len {d}) (unrootedLen H len {a, b})
        (x a) (x b) (x c) (x d) := by
  rcases isEmpty_or_nonempty α with hα | hα
  · have : Nonempty H := ⟨⟨univ, hH.1.1⟩⟩
    simp [treePatternProb, quartetPatternProb]
  inhabit α
  have hab' : a ≠ b := by
    rintro rfl
    simp at hd
  have hac : a ≠ c := by
    rintro rfl
    simp at hd
  have had : a ≠ d := by
    rintro rfl
    simp at hd
  have hbc : b ≠ c := by
    rintro rfl
    simp at hd
  have hbd : b ≠ d := by
    rintro rfl
    simp at hd
  have hcd : c ≠ d := by
    rintro rfl
    simp at hd
  have hall : ∀ z, z = a ∨ z = b ∨ z = c ∨ z = d := fun z => by
    have := mem_univ z
    rw [hX] at this
    simpa using this
  rcases mem_unroot.1 hab with ⟨habH, habu⟩ | ⟨hcdH, -⟩
  · obtain ⟨z, hzP, hzab⟩ := exists_of_ssubset (hH.1.ssubset_parentCluster habH habu)
    obtain rfl | rfl | rfl | rfl := hall z
    · simp at hzab
    · simp at hzab
    · exact siteLaw_quartet_core hH len hrev hall hab' hac had hbc hbd hcd habH hzP x
    · rw [← quartetPatternProb_swap]
      exact siteLaw_quartet_core hH len hrev (fun z => by have := hall z; tauto) hab' had hac
        hbd hbc hcd.symm habH hzP x
  · have hcompl : ({a, b} : Finset X)ᶜ = {c, d} := by
      ext z
      obtain rfl | rfl | rfl | rfl := hall z <;>
        simp [hab', hac, had, hbc, hbd, hcd, hab'.symm, hac.symm, had.symm, hbc.symm, hbd.symm,
          hcd.symm]
    rw [hcompl] at hcdH
    have hcdu : ({c, d} : Finset X) ≠ univ := by
      intro h
      have : a ∈ ({c, d} : Finset X) := by
        rw [h]
        exact mem_univ a
      simp [hac, had] at this
    have hul : unrootedLen H len {c, d} = unrootedLen H len {a, b} := by
      rw [← hcompl, siteLaw_unrootedLen_compl]
    obtain ⟨z, hzP, hzcd⟩ := exists_of_ssubset (hH.1.ssubset_parentCluster hcdH hcdu)
    have hall' : ∀ z, z = c ∨ z = d ∨ z = a ∨ z = b := fun z => by
      have := hall z
      tauto
    obtain rfl | rfl | rfl | rfl := hall z
    · rw [← quartetPatternProb_swap_pairs hrev, ← hul]
      exact siteLaw_quartet_core hH len hrev hall' hcd hac.symm hbc.symm had.symm hbd.symm hab'
        hcdH hzP x
    · rw [← quartetPatternProb_swap_pairs hrev, ← quartetPatternProb_swap, ← hul]
      exact siteLaw_quartet_core hH len hrev (fun z => by have := hall z; tauto) hcd hbc.symm
        hac.symm hbd.symm had.symm hab'.symm hcdH hzP x
    · simp at hzcd
    · simp at hzcd

end Tree

end Phylogenetics
