module

public import Mathlib

/-! # CASTER (Zhang, Nielsen, Mirarab 2025): the statements of record

C. Zhang, R. Nielsen, S. Mirarab, *CASTER: Direct species tree inference from whole-genome
alignments*, Science 387 (2025) eadk9688, with its Supplementary Materials.

The paper's main results, with `sorry` proofs, in Mathlib's vocabulary, in the namespace
`CasterChallenge`. This module imports only Lean and Mathlib. The definitions are those of
`Caster/Defs.lean`, copied between the markers below; its module docstring states their
conventions.

* `theorem1_site`, `theorem1_pair` (Theorem 1): maximizing CASTER's score is a statistically
  consistent estimator of the species tree topology, for CASTER-site (JC69 and F84) and CASTER-pair
  (the LM models), with genes independent and identically distributed (Remark 2).
* `prop2_site`, `prop2_pair` (Proposition 2): on one gene tree `ab|cd`, the expected weight of
  `ab|cd` exceeds those of `ac|bd` and `ad|bc`, which are equal, by `γ e^{-α Σℓ} (1 - e^{-β ℓx})`.
* `lemma1` (Lemma 1): LM1 lumps into purines and pyrimidines, with the rates `Q*` of eq. S3.
* `printed_not_prop2`: with the F84 weights as printed in Fig. 1D, an alternative topology can have
  the larger expected weight, without incomplete lineage sorting.
* `figS1_unique_false`, `figS1_unique`: the caption of fig. S1 claims that `-1/2` is the only
  weight for three-base sites with positive gaps on the Felsenstein and Farris zone trees for all
  `1 ≤ r < 12`; another weight has them, and over all `r ≥ 1` the claim holds.
-/

@[expose] public noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace CasterChallenge

open Finset MeasureTheory ProbabilityTheory
open scoped Classical

/-! ### Substitution models -/

/-- The four nucleotides. -/
inductive Nucleotide
  | A
  | G
  | C
  | T
  deriving DecidableEq

namespace Nucleotide

instance : Fintype Nucleotide where
  elems := {A, G, C, T}
  complete x := by cases x <;> decide

/-- The purines are `A` and `G`. -/
def IsPurine : Nucleotide → Bool
  | A => true
  | G => true
  | C => false
  | T => false

instance : MeasurableSpace Nucleotide := ⊤

end Nucleotide

open Nucleotide

/-- The transition matrix along a branch of length `ℓ`: `exp (ℓ • Q)`. -/
def transition (Q : Matrix Nucleotide Nucleotide ℝ) (ℓ : ℝ) : Matrix Nucleotide Nucleotide ℝ :=
  NormedSpace.exp (ℓ • Q)

/-- `π_R = π_A + π_G`. -/
def piR (π : Nucleotide → ℝ) : ℝ := π A + π G

/-- `π_Y = π_C + π_T`. -/
def piY (π : Nucleotide → ℝ) : ℝ := π C + π T

/-- The matrix with the given off-diagonal entries and rows summing to zero. -/
def withDiagonal (q : Nucleotide → Nucleotide → ℝ) : Matrix Nucleotide Nucleotide ℝ :=
  fun x y => if x = y then -∑ z ∈ univ.erase x, q x z else q x y

/-- JC69 (eq. S22). -/
def jc69Rate : Matrix Nucleotide Nucleotide ℝ := fun x y => if x = y then -1 else 1 / 3

/-- The normalization `λ` of F84 (eq. S35). -/
def f84Lambda (π : Nucleotide → ℝ) (κ : ℝ) : ℝ :=
  piR π * piY π /
    ((1 - π A ^ 2 - π G ^ 2 - π C ^ 2 - π T ^ 2) * piR π * piY π +
      2 * κ * (π A * π G * piY π + π C * π T * piR π))

/-- F84 (eq. S34). -/
def f84Rate (π : Nucleotide → ℝ) (κ : ℝ) : Matrix Nucleotide Nucleotide ℝ :=
  f84Lambda π κ • withDiagonal fun x y =>
    if x.IsPurine = y.IsPurine then
      (if y.IsPurine then κ * π y / piR π else κ * π y / piY π) + π y
    else π y

/-- `Ω` of eq. S2. -/
def lmOmega (π : Nucleotide → ℝ) : ℝ := 2 * (π A * π C - π G * π T) / (piR π * piY π)

/-- `Φ` of eq. S2. -/
def lmPhi (π : Nucleotide → ℝ) : ℝ := 2 * (π G * π C - π A * π T) / (piR π * piY π)

/-- The off-diagonal rates of LM1 (eq. S1). -/
def lm1Off (π : Nucleotide → ℝ) (α β γ δ : ℝ) : Nucleotide → Nucleotide → ℝ
  | A, G => π G * γ
  | A, C => π C * (α - β + lmOmega π * β)
  | A, T => π T * (α + β + lmPhi π * β)
  | G, A => π A * γ
  | G, C => π C * (α + β - lmPhi π * β)
  | G, T => π T * (α - β - lmOmega π * β)
  | C, A => π A * (α - β + lmOmega π * β)
  | C, G => π G * (α + β - lmPhi π * β)
  | C, T => π T * δ
  | T, A => π A * (α + β + lmPhi π * β)
  | T, G => π G * (α - β - lmOmega π * β)
  | T, C => π C * δ
  | _, _ => 0

/-- LM1 (eq. S1). -/
def lm1Rate (π : Nucleotide → ℝ) (α β γ δ : ℝ) : Matrix Nucleotide Nucleotide ℝ :=
  withDiagonal (lm1Off π α β γ δ)

/-- The exchange of `G` and `T`. -/
def swapGT : Nucleotide → Nucleotide
  | G => T
  | T => G
  | x => x

/-- The exchange of `G` and `C`. -/
def swapGC : Nucleotide → Nucleotide
  | G => C
  | C => G
  | x => x

/-- LM2: LM1 with `G` and `T` exchanged. -/
def lm2Rate (π : Nucleotide → ℝ) (α β γ δ : ℝ) : Matrix Nucleotide Nucleotide ℝ :=
  fun x y => lm1Rate (π ∘ swapGT) α β γ δ (swapGT x) (swapGT y)

/-- LM3: LM1 with `G` and `C` exchanged. -/
def lm3Rate (π : Nucleotide → ℝ) (α β γ δ : ℝ) : Matrix Nucleotide Nucleotide ℝ :=
  fun x y => lm1Rate (π ∘ swapGC) α β γ δ (swapGC x) (swapGC y)

/-- Positive frequencies summing to one. -/
def IsPosDistribution (π : Nucleotide → ℝ) : Prop := (∀ x, 0 < π x) ∧ ∑ x, π x = 1

/-- Admissible LM1 parameters: positive frequencies and positive off-diagonal rates. -/
def IsLM1Param (π : Nucleotide → ℝ) (α β γ δ : ℝ) : Prop :=
  IsPosDistribution π ∧ ∀ x y, x ≠ y → 0 < lm1Off π α β γ δ x y

/-- The uniform frequencies. -/
def uniformFreq : Nucleotide → ℝ := fun _ => 1 / 4

/-- The lumped frequencies `Π*` of eq. S3 (`true = R`). -/
def lumpedFreq (π : Nucleotide → ℝ) : Bool → ℝ
  | true => piR π
  | false => piY π

/-- The lumped rates `Q*` of eq. S3. -/
def lumpedRate (π : Nucleotide → ℝ) (α β : ℝ) : Matrix Bool Bool ℝ :=
  let rRY := piY π * α + (π A - π G) * (π C - π T) / piR π * β
  let rYR := piR π * α + (π A - π G) * (π C - π T) / piY π * β
  fun u v =>
    match u, v with
    | true, true => -rRY
    | true, false => rRY
    | false, true => rYR
    | false, false => -rYR

/-- The probability that the chain with transition matrix `P`, started from `π`, visits the blocks
`b 0, …, b n` (Kemeny, Snell). -/
def pathProb {α β : Type*} [Fintype α] [DecidableEq β] (P : Matrix α α ℝ) (π : α → ℝ)
    (κ : α → β) (n : ℕ) (b : Fin (n + 1) → β) : ℝ :=
  ∑ x : Fin (n + 1) → α,
    if ∀ i, κ (x i) = b i then π (x 0) * ∏ i : Fin n, P (x i.castSucc) (x i.succ) else 0

/-- Lumpability (Kemeny, Snell, Definition 6.3.1). -/
def IsLumpable {α β : Type*} [Fintype α] [DecidableEq β] (P : Matrix α α ℝ) (κ : α → β) : Prop :=
  ∃ Pb : Matrix β β ℝ, ∀ (π : α → ℝ) (n : ℕ) (b : Fin (n + 1) → β),
    pathProb P π κ n b =
      (∑ x ∈ univ.filter (κ · = b 0), π x) * ∏ i : Fin n, Pb (b i.castSucc) (b i.succ)

/-- The probability of moving from `x` into the block `B`. -/
def toBlock {α β : Type*} [Fintype α] [DecidableEq β] (P : Matrix α α ℝ) (κ : α → β) (x : α)
    (B : β) : ℝ :=
  ∑ y ∈ univ.filter (κ · = B), P x y

/-- The transition matrix of the lumped chain along a branch of length `ℓ`. -/
def lumpedTransition (Q : Matrix Bool Bool ℝ) (ℓ : ℝ) : Matrix Bool Bool ℝ :=
  NormedSpace.exp (ℓ • Q)

/-! ### Weights -/

/-- Whether a nucleotide is a purine. -/
def isR (x : Nucleotide) : Prop := x.IsPurine = true

/-- Whether a nucleotide is a pyrimidine. -/
def isY (x : Nucleotide) : Prop := x.IsPurine = false

/-- The JC69 weights for `ab|cd` (Fig. 1C). -/
def jcWeight (xa xb xc xd : Nucleotide) : ℝ :=
  if xa = xb ∧ xc = xd ∧ xa ≠ xc then 1
  else if (xa = xb ∧ xc ≠ xd ∧ xc ≠ xa ∧ xd ≠ xa) ∨ (xc = xd ∧ xa ≠ xb ∧ xa ≠ xc ∧ xb ≠ xc) then
    -1 / 2
  else 0

/-- The F84 weights for `ab|cd`, as eq. S31 expands them. -/
def f84Weight (π : Nucleotide → ℝ) (xa xb xc xd : Nucleotide) : ℝ :=
  ∑ χ ∈ ({A, G} : Finset Nucleotide), ∑ ψ ∈ ({C, T} : Finset Nucleotide),
    (piR π ^ 2 * piY π ^ 2 *
        ((if xa = χ ∧ xb = χ ∧ xc = ψ ∧ xd = ψ then 1 else 0) +
          (if xa = ψ ∧ xb = ψ ∧ xc = χ ∧ xd = χ then 1 else 0)) -
      π χ ^ 2 * piY π ^ 2 *
        ((if isR xa ∧ isR xb ∧ xc = ψ ∧ xd = ψ then 1 else 0) +
          (if xa = ψ ∧ xb = ψ ∧ isR xc ∧ isR xd then 1 else 0)) -
      piR π ^ 2 * π ψ ^ 2 *
        ((if xa = χ ∧ xb = χ ∧ isY xc ∧ isY xd then 1 else 0) +
          (if isY xa ∧ isY xb ∧ xc = χ ∧ xd = χ then 1 else 0)) +
      π χ ^ 2 * π ψ ^ 2 *
        ((if isR xa ∧ isR xb ∧ isY xc ∧ isY xd then 1 else 0) +
          (if isY xa ∧ isY xb ∧ isR xc ∧ isR xd then 1 else 0)))

/-- The F84 weights as printed in Fig. 1D. -/
def f84PrintedWeight (π : Nucleotide → ℝ) (xa xb xc xd : Nucleotide) : ℝ :=
  let f : Nucleotide → Nucleotide → Nucleotide → Nucleotide → ℝ := fun r₁ r₂ y₁ y₂ =>
    if isR r₁ ∧ isR r₂ ∧ isY y₁ ∧ isY y₂ then
      (if r₁ = r₂ then
          (if y₁ = y₂ then 4 * π A * π G * π C * π T else -2 * π C * π T * (π A ^ 2 + π G ^ 2))
        else
          (if y₁ = y₂ then -2 * π A * π G * (π C ^ 2 + π T ^ 2)
            else (π A ^ 2 + π G ^ 2) * (π C ^ 2 + π T ^ 2)))
    else 0
  f xa xb xc xd + f xc xd xa xb

/-- The classes `R` (`true`) and `Y` of LM1. -/
def classRY : Nucleotide → Bool := Nucleotide.IsPurine

/-- The classes `W = {A, T}` (`true`) and `S` of LM2. -/
def classWS : Nucleotide → Bool := fun x => (swapGT x).IsPurine

/-- The classes `M = {A, C}` (`true`) and `K` of LM3. -/
def classMK : Nucleotide → Bool := fun x => (swapGC x).IsPurine

/-- The weights of CASTER-pair for the classes `κ` and `p = π_R π_Y` (fig. S2). -/
def lmWeight (κ : Nucleotide → Bool) (p : ℝ) (xa xb xc xd : Nucleotide × Nucleotide) : ℝ :=
  let d₁ := fun u v : Nucleotide × Nucleotide => if κ u.1 ≠ κ v.1 then (1 : ℝ) else 0
  let d₂ := fun u v : Nucleotide × Nucleotide => if κ u.2 ≠ κ v.2 then (1 : ℝ) else 0
  d₁ xa xb * d₂ xc xd + d₂ xa xb * d₁ xc xd - 4 * p * (d₁ xa xb + d₁ xc xd)

/-- The weights of fig. S2A, S2B, S2C. -/
def lm1Weight (π : Nucleotide → ℝ) := lmWeight classRY (piR π * piY π)
def lm2Weight (π : Nucleotide → ℝ) := lmWeight classWS ((π A + π T) * (π C + π G))
def lm3Weight (π : Nucleotide → ℝ) := lmWeight classMK ((π A + π C) * (π G + π T))

/-- The weights for `ac|bd` given those for `ab|cd`. -/
def toACBD {α : Type*} (w : α → α → α → α → ℝ) : α → α → α → α → ℝ :=
  fun xa xb xc xd => w xa xc xb xd

/-- The weights for `ad|bc` given those for `ab|cd`. -/
def toADBC {α : Type*} (w : α → α → α → α → ℝ) : α → α → α → α → ℝ :=
  fun xa xb xc xd => w xa xd xb xc

/-! ### One gene tree on four leaves -/

/-- The pattern law on the quartet tree `ab|cd` (eq. S24). -/
def quartetPatternProb {α : Type*} [Fintype α] (π : α → ℝ) (Q : Matrix α α ℝ)
    (ℓa ℓb ℓc ℓd ℓx : ℝ) (xa xb xc xd : α) : ℝ :=
  ∑ u, ∑ v, π u * NormedSpace.exp (ℓa • Q) u xa * NormedSpace.exp (ℓb • Q) u xb *
    NormedSpace.exp (ℓx • Q) u v * NormedSpace.exp (ℓc • Q) v xc * NormedSpace.exp (ℓd • Q) v xd

/-- The expected weight of a site on the gene tree `ab|cd`. -/
def expectedSiteWeight (π : Nucleotide → ℝ) (Q : Matrix Nucleotide Nucleotide ℝ)
    (ℓa ℓb ℓc ℓd ℓx : ℝ) (w : Nucleotide → Nucleotide → Nucleotide → Nucleotide → ℝ) : ℝ :=
  ∑ xa, ∑ xb, ∑ xc, ∑ xd, quartetPatternProb π Q ℓa ℓb ℓc ℓd ℓx xa xb xc xd * w xa xb xc xd

/-- The expected weight of a pair of independent sites on the gene tree `ab|cd`. -/
def expectedPairWeight (π : Nucleotide → ℝ) (Q : Matrix Nucleotide Nucleotide ℝ)
    (ℓa ℓb ℓc ℓd ℓx : ℝ)
    (w : Nucleotide × Nucleotide → Nucleotide × Nucleotide → Nucleotide × Nucleotide →
      Nucleotide × Nucleotide → ℝ) : ℝ :=
  ∑ xa, ∑ xb, ∑ xc, ∑ xd,
    quartetPatternProb π Q ℓa ℓb ℓc ℓd ℓx xa.1 xb.1 xc.1 xd.1 *
      quartetPatternProb π Q ℓa ℓb ℓc ℓd ℓx xa.2 xb.2 xc.2 xd.2 * w xa xb xc xd

/-- The JC69 weights with `x` in place of `-1/2` (fig. S1). -/
def jcWeightX (x : ℝ) (xa xb xc xd : Nucleotide) : ℝ :=
  if xa = xb ∧ xc = xd ∧ xa ≠ xc then 1
  else if (xa = xb ∧ xc ≠ xd ∧ xc ≠ xa ∧ xd ≠ xa) ∨ (xc = xd ∧ xa ≠ xb ∧ xa ≠ xc ∧ xb ≠ xc) then x
  else 0

/-- The gap of fig. S1 on Felsenstein's zone tree. -/
def felsenstein (x r : ℝ) : ℝ :=
  expectedSiteWeight uniformFreq jc69Rate (0.1 * r) 0.1 (0.1 * r) 0.1 0.1 (jcWeightX x) -
    expectedSiteWeight uniformFreq jc69Rate (0.1 * r) 0.1 (0.1 * r) 0.1 0.1 (toACBD (jcWeightX x))

/-- The gap of fig. S1 on Farris's zone tree. -/
def farris (x r : ℝ) : ℝ :=
  expectedSiteWeight uniformFreq jc69Rate (0.1 * r) (0.1 * r) 0.1 0.1 0.1 (jcWeightX x) -
    expectedSiteWeight uniformFreq jc69Rate (0.1 * r) (0.1 * r) 0.1 0.1 0.1 (toACBD (jcWeightX x))

/-! ### Trees -/

section Trees

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- A hierarchy of clusters on `X`. -/
def IsHierarchy (H : Finset (Finset X)) : Prop :=
  univ ∈ H ∧ (∀ x : X, {x} ∈ H) ∧ (∀ A ∈ H, A.Nonempty) ∧
    ∀ A ∈ H, ∀ B ∈ H, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

/-- The children of a cluster. -/
def childClusters (H : Finset (Finset X)) (A : Finset X) : Finset (Finset X) :=
  H.filter fun B => B ⊂ A ∧ ∀ C ∈ H, B ⊂ C → ¬ C ⊂ A

/-- The parent of a cluster: the smallest cluster strictly containing it. -/
def parentCluster (H : Finset (Finset X)) (A : Finset X) : Finset X :=
  (H.filter (A ⊂ ·)).inf id

/-- The unrooted tree of a rooted tree: the sides of its splits. -/
def unroot (G : Finset (Finset X)) : Finset (Finset X) :=
  G.erase univ ∪ (G.erase univ).image compl

/-- A binary unrooted tree. -/
def IsBinaryTree (T : Finset (Finset X)) : Prop :=
  ∃ H : Finset (Finset X), IsHierarchy H ∧ unroot H = T ∧
    ∀ A ∈ H, 2 ≤ A.card → (childClusters H A).card = 2

/-- A resolved quartet tree: the pair of its cherries. -/
def IsQuartetTree (s : Finset (Finset X)) : Prop :=
  s.card = 2 ∧ (∀ B ∈ s, B.card = 2) ∧ ∀ B ∈ s, ∀ C ∈ s, B ≠ C → Disjoint B C

/-- The quartet trees on `X`. -/
abbrev QuartetTree (X : Type*) [DecidableEq X] := {s : Finset (Finset X) // IsQuartetTree s}

instance : Fintype (QuartetTree X) := Fintype.ofFinite _

/-- The four taxa of a quartet tree. -/
def QuartetTree.taxa (s : QuartetTree X) : Finset X := s.val.sup id

/-- The tree displays the quartet tree. -/
def Displays (T : Finset (Finset X)) (s : QuartetTree X) : Prop := ∃ A ∈ T, A ∩ s.taxa ∈ s.val

/-- The weighted quartet score of `T`. -/
def quartetSupport (w : QuartetTree X → ℝ) (T : Finset (Finset X)) : ℝ :=
  ∑ s, if Displays T s then w s else 0

/-- The weight of the quartet tree `s` on the column `m`, averaged over the listings of its
cherries. -/
def quartetWeight {α : Type*} (w : α → α → α → α → ℝ) (s : QuartetTree X) (m : X → α) : ℝ :=
  (1 / 8) * ∑ abcd : X × X × X × X,
    if ({abcd.1, abcd.2.1} ∈ s.val ∧ {abcd.2.2.1, abcd.2.2.2} ∈ s.val ∧ abcd.1 ≠ abcd.2.1 ∧
        abcd.2.2.1 ≠ abcd.2.2.2 ∧ ({abcd.1, abcd.2.1} : Finset X) ≠ {abcd.2.2.1, abcd.2.2.2})
    then w (m abcd.1) (m abcd.2.1) (m abcd.2.2.1) (m abcd.2.2.2) else 0

/-- A rooted species tree: a hierarchy with a positive length (in coalescent units) on the branch
above every cluster but the root. -/
structure SpeciesTree (X : Type*) [Fintype X] [DecidableEq X] where
  clusters : Finset (Finset X)
  univ_mem : (univ : Finset X) ∈ clusters
  singleton_mem : ∀ x : X, {x} ∈ clusters
  nonempty_of_mem : ∀ A ∈ clusters, A.Nonempty
  laminar : ∀ A ∈ clusters, ∀ B ∈ clusters, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B
  length : Finset X → ℝ
  length_pos : ∀ A ∈ clusters, A ≠ univ → 0 < length A

/-- A binary species tree. -/
def SpeciesTree.IsBinary (σ : SpeciesTree X) : Prop :=
  ∀ A ∈ σ.clusters, 2 ≤ A.card → ∃ B ∈ σ.clusters, ∃ C ∈ σ.clusters, Disjoint B C ∧ B ∪ C = A

end Trees

/-- A rooted binary tree with leaves labelled by `X`. -/
inductive RootedTree (X : Type*) where
  | leaf (x : X)
  | node (l r : RootedTree X)

namespace RootedTree

variable {X : Type*} [DecidableEq X]

/-- The labels of the leaves. -/
def leaves : RootedTree X → List X
  | leaf x => [x]
  | node l r => l.leaves ++ r.leaves

/-- The set of the labels of the leaves. -/
def leafSet (t : RootedTree X) : Finset X := t.leaves.toFinset

/-- The clusters. -/
def clusters : RootedTree X → Finset (Finset X)
  | leaf x => {{x}}
  | node l r => insert (l.leafSet ∪ r.leafSet) (l.clusters ∪ r.clusters)

end RootedTree

/-- A rooted binary tree with the height of each node. -/
structure TimedTree (X : Type*) where
  tree : RootedTree X
  height : Finset X → ℝ

namespace TimedTree

variable {X : Type*} [DecidableEq X]

/-- A single lineage sampled at height `h`. -/
def leaf (x : X) (h : ℝ) : TimedTree X := ⟨.leaf x, fun _ => h⟩

/-- Two lineages coalescing at height `t`. -/
def join (u v : TimedTree X) (t : ℝ) : TimedTree X where
  tree := .node u.tree v.tree
  height C :=
    if C = u.tree.leafSet ∪ v.tree.leafSet then t
    else if C ∈ u.tree.clusters then u.height C else v.height C

/-- The height of the parent of the node with cluster `C`. -/
def parentHeight (T : TimedTree X) (C : Finset X) : ℝ :=
  sInf (T.height '' {D | D ∈ T.tree.clusters ∧ C ⊂ D})

end TimedTree

/-! ### The multispecies coalescent with coalescence times -/

section Coalescent

variable {X : Type*} [DecidableEq X]

/-- The pairs `(i, j)`, `i < j < n`, in a fixed order. -/
def lineagePairs (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun j => (List.range j).map fun i => (i, j)

/-- The lineages after those at positions `i < j` coalesce at height `t`. -/
def mergeLineages (ls : List (TimedTree X)) (i j : ℕ) (t : ℝ) : List (TimedTree X) :=
  match ls[i]?, ls[j]? with
  | some u, some v => (ls.eraseIdx j).eraseIdx i ++ [u.join v t]
  | _, _ => ls

/-- Kingman's coalescent in one population, for at most `steps` coalescences. -/
def coalesceIn (wait : ℕ → ℝ) (pick : ℕ → ℕ) (top : WithTop ℝ) :
    ℕ → ℝ → List (TimedTree X) → List (TimedTree X)
  | 0, _, ls => ls
  | steps + 1, t, ls =>
    if 2 ≤ ls.length ∧ ((t + wait ls.length : ℝ) : WithTop ℝ) < top then
      let p := (lineagePairs ls.length).getD (pick ls.length) (0, 1)
      coalesceIn wait pick top steps (t + wait ls.length)
        (mergeLineages ls p.1 p.2 (t + wait ls.length))
    else ls

/-- Kingman's coalescent in one population, entered by the lineages `ls` at height `t`. -/
def coalescePopulation (wait : ℕ → ℝ) (pick : ℕ → ℕ) (top : WithTop ℝ) (t : ℝ)
    (ls : List (TimedTree X)) : List (TimedTree X) :=
  coalesceIn wait pick top ls.length t ls

end Coalescent

/-- The rate `C(n, 2)`. -/
def coalescenceRate (n : ℕ) : ℝ := (n.choose 2 : ℕ)

section Sources

variable (X : Type*) [Fintype X]

/-- The independent sources of the coalescent of one gene on `n` taxa: for each set `A` of taxa and
each number `k + 2` of lineages, a waiting time and the index of the coalescing pair. -/
abbrev MSCSources : Type _ :=
  (Finset X → Fin (Fintype.card X) → ℝ) ×
    (Finset X → (k : Fin (Fintype.card X)) → Fin (((k : ℕ) + 2).choose 2))

/-- The law of the sources: independent exponential waiting times of rate `C(k + 2, 2)` and
independent uniform choices of pairs. -/
def mscSourcesLaw : Measure (MSCSources X) :=
  (Measure.pi fun _ : Finset X => Measure.pi fun k : Fin (Fintype.card X) =>
      expMeasure (coalescenceRate ((k : ℕ) + 2))).prod
    (Measure.pi fun _ : Finset X => Measure.pi fun k : Fin (Fintype.card X) =>
      uniformOn (Set.univ : Set (Fin (((k : ℕ) + 2).choose 2))))

variable {X}

/-- The waiting time of population `A` with `n` lineages. -/
def MSCSources.wait (ω : MSCSources X) (A : Finset X) (n : ℕ) : ℝ :=
  if h : 2 ≤ n ∧ n - 2 < Fintype.card X then ω.1 A ⟨n - 2, h.2⟩ else 0

/-- The index of the pair that coalesces in population `A` with `n` lineages. -/
def MSCSources.pick (ω : MSCSources X) (A : Finset X) (n : ℕ) : ℕ :=
  if h : 2 ≤ n ∧ n - 2 < Fintype.card X then (ω.2 A ⟨n - 2, h.2⟩ : ℕ) else 0

end Sources

section MSC

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The height of the most recent common ancestor of `S` in `σ`, the root at height `0`. -/
def speciesHeight (σ : SpeciesTree X) (S : Finset X) : ℝ :=
  -∑ B ∈ σ.clusters with S ⊆ B ∧ B ≠ univ, σ.length B

/-- The top of the population of `A`: `⊤` for the root. -/
def populationTop (σ : SpeciesTree X) (A : Finset X) : WithTop ℝ :=
  if A = univ then ⊤ else ((speciesHeight σ A + σ.length A : ℝ) : WithTop ℝ)

/-- The lineages leaving the population of the cluster `A`. -/
def mscLineages (σ : SpeciesTree X) (ω : MSCSources X) (A : Finset X) : List (TimedTree X) :=
  coalescePopulation (ω.wait A) (ω.pick A) (populationTop σ A) (speciesHeight σ A)
    ((if A.card = 1 then A.toList.map fun x => TimedTree.leaf x (speciesHeight σ A) else []) ++
      (childClusters σ.clusters A).toList.attach.flatMap fun B => mscLineages σ ω B.1)
termination_by A.card
decreasing_by
  rename_i B
  have hB := (Finset.mem_filter.1 (Finset.mem_toList.1 B.2)).2.1
  exact Finset.card_lt_card hB

/-- The gene tree of one gene: the lineage leaving the root population. -/
def mscGeneTree (σ : SpeciesTree X) (ω : MSCSources X) : TimedTree X :=
  (mscLineages σ ω univ).headD (.leaf (σ.nonempty_of_mem univ σ.univ_mem).choose 0)

/-- A rate field: substitutions per coalescent unit on the branch above each species node, at each
height. -/
abbrev MSCRateField (X : Type*) : Type _ := Finset X → ℝ → ℝ

/-- The branch of `σ` in which the lineage of the gene node with cluster `C` lies at height `h`. -/
def mscBranchAt (σ : SpeciesTree X) (C : Finset X) (h : ℝ) : Finset X :=
  (σ.clusters.filter fun D => C ⊆ D ∧ speciesHeight σ D ≤ h).sup id

/-- The length, in substitution units, of the edge above the node with cluster `C` of `T`. -/
def mscSuLength (σ : SpeciesTree X) (ρ : MSCRateField X) (T : TimedTree X) (C : Finset X) : ℝ :=
  ∫ h in T.height C..T.parentHeight C, ρ (mscBranchAt σ C h) h

/-- The pattern law on a rooted tree with clusters `H` and edge lengths `len`. -/
def treePatternProb {α : Type*} [Fintype α] (H : Finset (Finset X)) (len : Finset X → ℝ)
    (π : α → ℝ) (Q : Matrix α α ℝ) (x : X → α) : ℝ :=
  ∑ s : H → α,
    if ∀ (a : X) (h : {a} ∈ H), s ⟨{a}, h⟩ = x a then
      (if h : (univ : Finset X) ∈ H then π (s ⟨univ, h⟩) else 0) *
        ∏ A : H, if hA : A.1 ≠ univ ∧ parentCluster H A.1 ∈ H then
          NormedSpace.exp (len A.1 • Q) (s ⟨parentCluster H A.1, hA.2⟩) (s A) else 1
    else 0

/-- The law of the site pattern of a gene with sources and rate field `p`. -/
def sitePatternProb (σ : SpeciesTree X) (ρ : MSCRateField X) (ω : MSCSources X)
    (π : Nucleotide → ℝ) (Q : Matrix Nucleotide Nucleotide ℝ) (x : X → Nucleotide) : ℝ :=
  treePatternProb (mscGeneTree σ ω).tree.clusters (mscSuLength σ ρ (mscGeneTree σ ω)) π Q x

end MSC

/-! ### Schemes, data and the score -/

section Data

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The model of one gene for single sites, with its weights. -/
structure SiteScheme where
  π : Nucleotide → ℝ
  Q : Matrix Nucleotide Nucleotide ℝ
  w : Nucleotide → Nucleotide → Nucleotide → Nucleotide → ℝ

/-- CASTER-site's schemes: JC69 with Fig. 1C, or F84 with eq. S31. -/
def SiteScheme.IsCaster (s : SiteScheme) : Prop :=
  (s.π = uniformFreq ∧ s.Q = jc69Rate ∧ s.w = jcWeight) ∨
    ∃ κ, 0 ≤ κ ∧ IsPosDistribution s.π ∧ s.Q = f84Rate s.π κ ∧ s.w = f84Weight s.π

/-- The conditions of Remark 2 on the rates of a gene. -/
structure IsRateLaw {Ω' : Type*} [MeasurableSpace Ω'] (ν : Measure Ω') (ρ : Ω' → MSCRateField X) :
    Prop where
  probability : IsProbabilityMeasure ν
  measurable : ∀ D, Measurable fun p : Ω' × ℝ => ρ p.1 D p.2
  pos : ∀ ω D h, 0 < ρ ω D h
  intervalIntegrable : ∀ ω D a b, IntervalIntegrable (ρ ω D) volume a b

/-- The conditions of Remark 2 on the scheme of a gene. -/
structure IsSiteSchemeLaw {Ω' : Type*} [MeasurableSpace Ω'] (s : Ω' → SiteScheme) : Prop where
  caster : ∀ ω, (s ω).IsCaster
  measurable_π : ∀ x, Measurable fun ω => (s ω).π x
  measurable_Q : ∀ x y, Measurable fun ω => (s ω).Q x y
  measurable_w : ∀ xa xb xc xd, Measurable fun ω => (s ω).w xa xb xc xd

/-- The law of a pattern, as a measure. -/
def patternMeasure {α : Type*} [Fintype α] [MeasurableSpace α] (p : α → ℝ) : Measure α :=
  ∑ x, ENNReal.ofReal (p x) • Measure.dirac x

/-- The law of the data of one gene for CASTER-site. -/
def siteGeneLaw (σ : SpeciesTree X) {Ω' : Type*} [MeasurableSpace Ω'] (ν : Measure Ω')
    (ρ : Ω' → MSCRateField X) (s : Ω' → SiteScheme) :
    Measure ((MSCSources X × Ω') × (X → Nucleotide)) :=
  ((mscSourcesLaw X).prod ν).bind fun p =>
    (Measure.dirac p).prod
      (patternMeasure fun x => sitePatternProb σ (ρ p.2) p.1 (s p.2).π (s p.2).Q x)

/-- CASTER's score of `T` after `k` genes (Eq. 1). -/
def siteScore {Ω' : Type*} (s : Ω' → SiteScheme) (k : ℕ)
    (g : ℕ → (MSCSources X × Ω') × (X → Nucleotide)) (T : Finset (Finset X)) : ℝ :=
  ∑ i ∈ range k, quartetSupport (fun q => quartetWeight (s (g i).1.2).w q (g i).2) T

/-- `S` is the only binary tree of largest score. -/
def IsUniqueMax (score : Finset (Finset X) → ℝ) (S : Finset (Finset X)) : Prop :=
  ∀ T, IsBinaryTree T → T ≠ S → score T < score S

/-- The model of one gene for pairs of sites, with its weights. -/
structure PairScheme where
  π : Nucleotide → ℝ
  Q : Matrix Nucleotide Nucleotide ℝ
  w : Nucleotide × Nucleotide → Nucleotide × Nucleotide → Nucleotide × Nucleotide →
    Nucleotide × Nucleotide → ℝ

/-- CASTER-pair's schemes: LM1, LM2 or LM3 with fig. S2. -/
def PairScheme.IsCaster (s : PairScheme) : Prop :=
  ∃ α β γ δ,
    (IsLM1Param s.π α β γ δ ∧ s.Q = lm1Rate s.π α β γ δ ∧ s.w = lm1Weight s.π) ∨
    (IsLM1Param (s.π ∘ swapGT) α β γ δ ∧ s.Q = lm2Rate s.π α β γ δ ∧ s.w = lm2Weight s.π) ∨
    (IsLM1Param (s.π ∘ swapGC) α β γ δ ∧ s.Q = lm3Rate s.π α β γ δ ∧ s.w = lm3Weight s.π)

/-- The conditions of Remark 2 on the scheme of a gene, for CASTER-pair. -/
structure IsPairSchemeLaw {Ω' : Type*} [MeasurableSpace Ω'] (s : Ω' → PairScheme) : Prop where
  caster : ∀ ω, (s ω).IsCaster
  measurable_π : ∀ x, Measurable fun ω => (s ω).π x
  measurable_Q : ∀ x y, Measurable fun ω => (s ω).Q x y
  measurable_w : ∀ xa xb xc xd, Measurable fun ω => (s ω).w xa xb xc xd

/-- The law of the data of one gene for CASTER-pair: two independent sites on its gene tree. -/
def pairGeneLaw (σ : SpeciesTree X) {Ω' : Type*} [MeasurableSpace Ω'] (ν : Measure Ω')
    (ρ : Ω' → MSCRateField X) (s : Ω' → PairScheme) :
    Measure ((MSCSources X × Ω') × (X → Nucleotide × Nucleotide)) :=
  ((mscSourcesLaw X).prod ν).bind fun p =>
    (Measure.dirac p).prod
      (patternMeasure fun x =>
        sitePatternProb σ (ρ p.2) p.1 (s p.2).π (s p.2).Q (fun a => (x a).1) *
          sitePatternProb σ (ρ p.2) p.1 (s p.2).π (s p.2).Q (fun a => (x a).2))

/-- CASTER-pair's score. -/
def pairScore {Ω' : Type*} (s : Ω' → PairScheme) (k : ℕ)
    (g : ℕ → (MSCSources X × Ω') × (X → Nucleotide × Nucleotide)) (T : Finset (Finset X)) : ℝ :=
  ∑ i ∈ range k, quartetSupport (fun q => quartetWeight (s (g i).1.2).w q (g i).2) T

end Data

end CasterChallenge
-- END SHARED DEFINITIONS

namespace CasterChallenge

open Finset MeasureTheory ProbabilityTheory Filter Topology Nucleotide
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **Theorem 1**, for CASTER-site: on a binary species tree `σ`, with genes independent and
identically distributed (each with its sources of the coalescent, its parameters drawn from `ν`
satisfying Remark 2, and one site on its gene tree), the probability that the unrooted species tree
is the only binary tree that maximizes CASTER's score tends to one. -/
theorem theorem1_site {σ : SpeciesTree X} (hσ : σ.IsBinary) {Ω' : Type*} [MeasurableSpace Ω']
    {ν : Measure Ω'} {ρ : Ω' → MSCRateField X} {s : Ω' → SiteScheme}
    (hρ : IsRateLaw ν ρ) (hs : IsSiteSchemeLaw s) :
    Tendsto (fun k => Measure.infinitePi (fun _ : ℕ => siteGeneLaw σ ν ρ s)
        {g | IsUniqueMax (siteScore s k g) (unroot σ.clusters)}) atTop (𝓝 1) := by
  sorry

/-- **Theorem 1**, for CASTER-pair under the LM models. -/
theorem theorem1_pair {σ : SpeciesTree X} (hσ : σ.IsBinary) {Ω' : Type*} [MeasurableSpace Ω']
    {ν : Measure Ω'} {ρ : Ω' → MSCRateField X} {s : Ω' → PairScheme}
    (hρ : IsRateLaw ν ρ) (hs : IsPairSchemeLaw s) :
    Tendsto (fun k => Measure.infinitePi (fun _ : ℕ => pairGeneLaw σ ν ρ s)
        {g | IsUniqueMax (pairScore s k g) (unroot σ.clusters)}) atTop (𝓝 1) := by
  sorry

/-- **Proposition 2**, for single sites under JC69 and F84 with their weights. -/
theorem prop2_site {π : Nucleotide → ℝ} {Q : Matrix Nucleotide Nucleotide ℝ}
    {w : Nucleotide → Nucleotide → Nucleotide → Nucleotide → ℝ}
    (h : (π = uniformFreq ∧ Q = jc69Rate ∧ w = jcWeight) ∨
      ∃ κ, 0 ≤ κ ∧ IsPosDistribution π ∧ Q = f84Rate π κ ∧ w = f84Weight π) :
    ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ ∀ ℓa ℓb ℓc ℓd ℓx : ℝ,
      expectedSiteWeight π Q ℓa ℓb ℓc ℓd ℓx w -
          γ * Real.exp (-α * (ℓa + ℓb + ℓc + ℓd)) * (1 - Real.exp (-β * ℓx)) =
        expectedSiteWeight π Q ℓa ℓb ℓc ℓd ℓx (toACBD w) ∧
      expectedSiteWeight π Q ℓa ℓb ℓc ℓd ℓx (toACBD w) =
        expectedSiteWeight π Q ℓa ℓb ℓc ℓd ℓx (toADBC w) := by
  sorry

/-- **Proposition 2**, for pairs of sites under the LM models with their weights. -/
theorem prop2_pair {π : Nucleotide → ℝ} {Q : Matrix Nucleotide Nucleotide ℝ}
    {w : Nucleotide × Nucleotide → Nucleotide × Nucleotide → Nucleotide × Nucleotide →
      Nucleotide × Nucleotide → ℝ}
    (h : ∃ α β γ δ,
      (IsLM1Param π α β γ δ ∧ Q = lm1Rate π α β γ δ ∧ w = lm1Weight π) ∨
      (IsLM1Param (π ∘ swapGT) α β γ δ ∧ Q = lm2Rate π α β γ δ ∧ w = lm2Weight π) ∨
      (IsLM1Param (π ∘ swapGC) α β γ δ ∧ Q = lm3Rate π α β γ δ ∧ w = lm3Weight π)) :
    ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ ∀ ℓa ℓb ℓc ℓd ℓx : ℝ,
      expectedPairWeight π Q ℓa ℓb ℓc ℓd ℓx w -
          γ * Real.exp (-α * (ℓa + ℓb + ℓc + ℓd)) * (1 - Real.exp (-β * ℓx)) =
        expectedPairWeight π Q ℓa ℓb ℓc ℓd ℓx (toACBD w) ∧
      expectedPairWeight π Q ℓa ℓb ℓc ℓd ℓx (toACBD w) =
        expectedPairWeight π Q ℓa ℓb ℓc ℓd ℓx (toADBC w) := by
  sorry

/-- **Lemma 1**: lumping LM1 into purines and pyrimidines, for every branch length the transition
matrix is lumpable (Kemeny and Snell) and the lumped chain has the transition matrix of `Q*`, whose
stationary distribution is `Π*` (eq. S3). -/
theorem lemma1 {π : Nucleotide → ℝ} {α β γ δ : ℝ} (hπ : IsPosDistribution π) :
    (∀ t : ℝ, IsLumpable (transition (lm1Rate π α β γ δ) t) classRY) ∧
    (∀ (t : ℝ) (x : Nucleotide) (c : Bool),
      toBlock (transition (lm1Rate π α β γ δ) t) classRY x c =
        lumpedTransition (lumpedRate π α β) t (classRY x) c) ∧
    ∀ v, ∑ u, lumpedFreq π u * lumpedRate π α β u v = 0 := by
  sorry

/-- **The F84 weights printed in Fig. 1D fail Proposition 2**: with some positive frequencies,
`κ = 0` (F81) and a gene tree `ab|cd`, the printed weights give `ac|bd` a larger expected weight
than `ab|cd`. -/
theorem printed_not_prop2 :
    ∃ (π : Nucleotide → ℝ) (ℓa ℓb ℓc ℓd ℓx : ℝ), IsPosDistribution π ∧ 0 < ℓa ∧ 0 < ℓb ∧ 0 < ℓc ∧
      0 < ℓd ∧ 0 < ℓx ∧
      expectedSiteWeight π (f84Rate π 0) ℓa ℓb ℓc ℓd ℓx (f84PrintedWeight π) <
        expectedSiteWeight π (f84Rate π 0) ℓa ℓb ℓc ℓd ℓx (toACBD (f84PrintedWeight π)) := by
  sorry

/-- **Fig. S1's uniqueness claim fails on its range**: a weight other than `-1/2` has positive
gaps on both zone trees for every `r ∈ [1, 12)`. -/
theorem figS1_unique_false :
    ∃ x : ℝ, x ≠ -1 / 2 ∧ ∀ r, 1 ≤ r → r < 12 → 0 < felsenstein x r ∧ 0 < farris x r := by
  sorry

/-- **Fig. S1's uniqueness over all `r ≥ 1`**: `-1/2` is the only weight with positive gaps on
both zone trees for every `r ≥ 1`. -/
theorem figS1_unique (x : ℝ) :
    (∀ r, 1 ≤ r → 0 < felsenstein x r ∧ 0 < farris x r) ↔ x = -1 / 2 := by
  sorry

end CasterChallenge
