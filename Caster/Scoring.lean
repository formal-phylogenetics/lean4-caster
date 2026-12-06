module

public import Caster.Weights
public import Phylogenetics.Tree.AstralDP

/-!
# Tripartition scoring (supplementary eq. S5-S10)

Zhang, Nielsen, Mirarab (2025), supplementary "Tripartition scoring". For a tripartition
`(P₁|P₂|P₃)` and a column `m` of the alignment, `W(P₁; P₂, P₃)` sums the weights of the quartet trees
`ad|bc` with `a, d ∈ P₁`, `b ∈ P₂`, `c ∈ P₃` (eq. S5), and `W(P₁|P₂|P₃)` adds the three choices of the
part holding the cherry and sums over the columns (eq. S6). Over the tripartitions of the internal
nodes of a tree, every quartet tree is counted twice (eq. S7). The sums are computed from the
numbers of species of each part with each letter (eq. S8-S10).

* `sideWeight w m P₁ P₂ P₃` (eq. S5), `tripWeight w M P₁ P₂ P₃` (eq. S6).
* `tripWeight_eq_tripartitionWeight`: `tripWeight` is the tripartition weight of
  lean4-phylogenetics (`Phylogenetics.tripartitionWeight`) for the summed quartet weights.
* `eq_S7` (`supp:S7`): twice the score of the unrooted tree of a rooted binary tree is the sum of
  `tripWeight` over its internal nodes other than the root.
* `count P m x`: the number of species of `P` with the letter `x` in the column `m` (the counters
  `Σ_j[i, x]` of eq. S8).
* `eq_S8` (`supp:S8`), `eq_S9` (`supp:S9`), `eq_S10` (`supp:S10`): the closed forms of
  `W(P₁; P₂, P₃)` for JC69, F84 and LM1 from the counters; `eq_S10_lm23`: the same for LM2 and LM3.
-/

@[expose] public noncomputable section

open Finset Phylogenetics Phylogenetics.Nucleotide
open scoped Classical

namespace Caster

variable {X : Type*} [Fintype X] [DecidableEq X] {α : Type*}

/-- **Eq. S5**: `W(P₁; P₂, P₃)`, the total weight on the column `m` of the quartet trees `ad|bc` with
`{a, d} ⊆ P₁` (unordered), `b ∈ P₂` and `c ∈ P₃`. -/
def sideWeight (w : α → α → α → α → ℝ) (m : X → α) (P₁ P₂ P₃ : Finset X) : ℝ :=
  ∑ ad ∈ P₁.powersetCard 2, ∑ b ∈ P₂, ∑ c ∈ P₃,
    (1 / 2) * ∑ a ∈ ad, ∑ d ∈ ad.erase a, w (m a) (m d) (m b) (m c)

/-- **Eq. S6**: `W(P₁|P₂|P₃)`, summed over the columns of the alignment `M`, column `j` with its
weights `w j`. -/
def tripWeight {ι : Type*} [Fintype ι] (w : ι → α → α → α → α → ℝ) (M : ι → X → α)
    (P₁ P₂ P₃ : Finset X) : ℝ :=
  ∑ j, (sideWeight (w j) (M j) P₁ P₂ P₃ + sideWeight (w j) (M j) P₂ P₃ P₁ +
    sideWeight (w j) (M j) P₃ P₁ P₂)

/-- For a symmetric weight and pairwise disjoint parts, `W(P₁|P₂|P₃)` is the tripartition weight of
lean4-phylogenetics for the quartet weights summed over the columns. -/
theorem tripWeight_eq_tripartitionWeight {ι : Type*} [Fintype ι] {w : ι → α → α → α → α → ℝ}
    (hw : ∀ j, IsQuartetSymmetric (w j)) (M : ι → X → α) {P₁ P₂ P₃ : Finset X}
    (h₁₂ : Disjoint P₁ P₂) (h₁₃ : Disjoint P₁ P₃) (h₂₃ : Disjoint P₂ P₃) :
    tripWeight w M P₁ P₂ P₃ =
      tripartitionWeight (fun s => ∑ j, quartetWeight (w j) s (M j)) P₁ P₂ P₃ := by
  sorry

/-- **Eq. S7** (`supp:S7`): "counting all quartets constrained to elements of `P(S*)` covers `T(S*)`
exactly twice". For a rooted binary tree `H` with children `l U`, `r U` at each cluster `U` with at
least two taxa, twice CASTER's score of its unrooted tree is the sum of `W(l U|r U|Uᶜ)` over its
internal nodes other than the root (for any binary rooting; rooted at a leaf, as in Algorithm 1,
they are the internal nodes of the unrooted tree). -/
theorem eq_S7 {ι : Type*} [Fintype ι] {w : ι → α → α → α → α → ℝ}
    (hw : ∀ j, IsQuartetSymmetric (w j)) (M : ι → X → α)
    {H : Finset (Finset X)} (hH : IsHierarchy H) {l r : Finset X → Finset X}
    (hlr : ∀ U ∈ H, 2 ≤ U.card → l U ≠ r U ∧ childClusters H U = {l U, r U}) :
    casterScore w M (unroot H) =
      (1 / 2) * ∑ U ∈ H.filter (fun U => 2 ≤ U.card ∧ U ≠ univ), tripWeight w M (l U) (r U) Uᶜ := by
  sorry

/-- The counter `Σ_j[i, x]`: the number of species of `P` with the letter `x` in the column `m`. -/
def count (P : Finset X) (m : X → α) (x : α) : ℕ := #(P.filter (m · = x))

/-- **Eq. S8** (`supp:S8`): for JC69, from the counters `cⱼ = count Pⱼ m`,
`W(P₁; P₂, P₃) = Σ_X C(c₁ X, 2) Σ_{Y ≠ X} c₂ Y c₃ Y
  - 1/2 Σ_X C(c₁ X, 2) Σ_{Y ≠ X} Σ_{Z ∉ {X, Y}} c₂ Y c₃ Z
  - 1/2 Σ_X Σ_{{Y, Z} ⊆ Σ - {X}} c₁ Y c₁ Z c₂ X c₃ X`. -/
theorem eq_S8 (m : X → Nucleotide) {P₁ P₂ P₃ : Finset X} (h₁₂ : Disjoint P₁ P₂)
    (h₁₃ : Disjoint P₁ P₃) (h₂₃ : Disjoint P₂ P₃) :
    sideWeight jcWeight m P₁ P₂ P₃ =
      (∑ x, ((count P₁ m x).choose 2 : ℝ) *
          ∑ y ∈ univ.erase x, (count P₂ m y : ℝ) * count P₃ m y) -
        (1 / 2) * (∑ x, ((count P₁ m x).choose 2 : ℝ) *
          ∑ y ∈ univ.erase x, ∑ z ∈ (univ.erase x).erase y, (count P₂ m y : ℝ) * count P₃ m z) -
        (1 / 2) * (∑ x, ∑ yz ∈ (univ.erase x).powersetCard 2,
          (∏ y ∈ yz, (count P₁ m y : ℝ)) * count P₂ m x * count P₃ m x) := by
  sorry

/-- **Eq. S9** (`supp:S9`): for F84, `W(P₁; P₂, P₃)` is
`(2 π_A π_G (C(c₁A, 2) + C(c₁G, 2)) - (π_A² + π_G²) c₁A c₁G)
   × (2 π_C π_T (c₂C c₃C + c₂T c₃T) - (π_C² + π_T²)(c₂C c₃T + c₂T c₃C))`
plus the same with purines and pyrimidines exchanged. -/
theorem eq_S9 (π : Nucleotide → ℝ) (m : X → Nucleotide) {P₁ P₂ P₃ : Finset X}
    (h₁₂ : Disjoint P₁ P₂) (h₁₃ : Disjoint P₁ P₃) (h₂₃ : Disjoint P₂ P₃) :
    let c := fun (P : Finset X) (x : Nucleotide) => (count P m x : ℝ)
    let ch := fun (P : Finset X) (x : Nucleotide) => ((count P m x).choose 2 : ℝ)
    sideWeight (f84Weight π) m P₁ P₂ P₃ =
      (2 * π A * π G * (ch P₁ A + ch P₁ G) - (π A ^ 2 + π G ^ 2) * c P₁ A * c P₁ G) *
          (2 * π C * π T * (c P₂ C * c P₃ C + c P₂ T * c P₃ T) -
            (π C ^ 2 + π T ^ 2) * (c P₂ C * c P₃ T + c P₂ T * c P₃ C)) +
        (2 * π C * π T * (ch P₁ C + ch P₁ T) - (π C ^ 2 + π T ^ 2) * c P₁ C * c P₁ T) *
          (2 * π A * π G * (c P₂ A * c P₃ A + c P₂ G * c P₃ G) -
            (π A ^ 2 + π G ^ 2) * (c P₂ A * c P₃ G + c P₂ G * c P₃ A)) := by
  sorry

/-- The counters of eq. S10 for the classes `κ`: the number of species of `P` whose first site is in
the class `c₁` (when `c₁ = some _`) and whose second site is in the class `c₂`; `none` stands for
`N`, any letter (so that `RN = classCount κ P m (some true) none`, `NN = |P|`). -/
def classCount (κ : Nucleotide → Bool) (P : Finset X) (m : X → Nucleotide × Nucleotide)
    (c₁ c₂ : Option Bool) : ℕ :=
  #(P.filter fun v => (c₁.all fun c => κ (m v).1 = c) ∧ (c₂.all fun c => κ (m v).2 = c))

/-- **Eq. S10** (`supp:S10`): for LM1 (`R`, `Y`), with `RN_j, YN_j, NR_j, NY_j, NN_j` the counters of
part `j`, `W(P₁; P₂, P₃)` is
`RN₁ YN₁ (NR₂ NY₃ + NY₂ NR₃) + NR₁ NY₁ (RN₂ YN₃ + YN₂ RN₃) - 4 π_R π_Y RN₁ YN₁ NN₂ NN₃
 - 4 π_R π_Y C(NN₁, 2) (RN₂ YN₃ + YN₂ RN₃)`. -/
theorem eq_S10 (π : Nucleotide → ℝ) (m : X → Nucleotide × Nucleotide) {P₁ P₂ P₃ : Finset X}
    (h₁₂ : Disjoint P₁ P₂) (h₁₃ : Disjoint P₁ P₃) (h₂₃ : Disjoint P₂ P₃) :
    let n := fun (P : Finset X) (c₁ c₂ : Option Bool) => (classCount classRY P m c₁ c₂ : ℝ)
    let p := piR π * piY π
    sideWeight (lm1Weight π) m P₁ P₂ P₃ =
      n P₁ (some true) none * n P₁ (some false) none *
          (n P₂ none (some true) * n P₃ none (some false) +
            n P₂ none (some false) * n P₃ none (some true)) +
        n P₁ none (some true) * n P₁ none (some false) *
          (n P₂ (some true) none * n P₃ (some false) none +
            n P₂ (some false) none * n P₃ (some true) none) -
        4 * p * n P₁ (some true) none * n P₁ (some false) none * n P₂ none none * n P₃ none none -
        4 * p * ((P₁.card.choose 2 : ℕ) : ℝ) *
          (n P₂ (some true) none * n P₃ (some false) none +
            n P₂ (some false) none * n P₃ (some true) none) := by
  sorry

/-- **Eq. S10 for LM2 and LM3** (`supp:S10`, "can be similarly computed"): the same formula with the classes
`W, S` and `M, K`. -/
theorem eq_S10_lm23 (π : Nucleotide → ℝ) (m : X → Nucleotide × Nucleotide) {P₁ P₂ P₃ : Finset X}
    (h₁₂ : Disjoint P₁ P₂) (h₁₃ : Disjoint P₁ P₃) (h₂₃ : Disjoint P₂ P₃) :
    (let n := fun (P : Finset X) (c₁ c₂ : Option Bool) => (classCount classWS P m c₁ c₂ : ℝ)
     let p := (π A + π T) * (π C + π G)
     sideWeight (lm2Weight π) m P₁ P₂ P₃ =
      n P₁ (some true) none * n P₁ (some false) none *
          (n P₂ none (some true) * n P₃ none (some false) +
            n P₂ none (some false) * n P₃ none (some true)) +
        n P₁ none (some true) * n P₁ none (some false) *
          (n P₂ (some true) none * n P₃ (some false) none +
            n P₂ (some false) none * n P₃ (some true) none) -
        4 * p * n P₁ (some true) none * n P₁ (some false) none * n P₂ none none * n P₃ none none -
        4 * p * ((P₁.card.choose 2 : ℕ) : ℝ) *
          (n P₂ (some true) none * n P₃ (some false) none +
            n P₂ (some false) none * n P₃ (some true) none)) ∧
    (let n := fun (P : Finset X) (c₁ c₂ : Option Bool) => (classCount classMK P m c₁ c₂ : ℝ)
     let p := (π A + π C) * (π G + π T)
     sideWeight (lm3Weight π) m P₁ P₂ P₃ =
      n P₁ (some true) none * n P₁ (some false) none *
          (n P₂ none (some true) * n P₃ none (some false) +
            n P₂ none (some false) * n P₃ none (some true)) +
        n P₁ none (some true) * n P₁ none (some false) *
          (n P₂ (some true) none * n P₃ (some false) none +
            n P₂ (some false) none * n P₃ (some true) none) -
        4 * p * n P₁ (some true) none * n P₁ (some false) none * n P₂ none none * n P₃ none none -
        4 * p * ((P₁.card.choose 2 : ℕ) : ℝ) *
          (n P₂ (some true) none * n P₃ (some false) none +
            n P₂ (some false) none * n P₃ (some true) none)) := by
  sorry

end Caster
