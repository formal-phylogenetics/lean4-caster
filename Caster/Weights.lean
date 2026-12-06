module

public import Caster.Models
public import Caster.Foundations.SiteLaw
public import Phylogenetics.Tree.Defs
import Phylogenetics.Tree.Splits

/-!
# CASTER's weights and its objective

Zhang, Nielsen, Mirarab (2025): Fig. 1C (JC69), Fig. 1D and supplementary eq. S9, S31 (F84),
fig. S2 (LM1, LM2, LM3), the table of supplementary p. S5, and Eq. 1 (supplementary eq. S4).

A weight is a function of the pattern `(x_a, x_b, x_c, x_d)` at the four species of a quartet
for the topology `ab|cd`; the topologies `ac|bd` and `ad|bc` take it at `(x_a, x_c, x_b, x_d)` and
`(x_a, x_d, x_b, x_c)`.

* `jcWeight` (Fig. 1C): `+1` for `XX|YY`, `-1/2` for `XX|YZ` and `YZ|XX`, `0` otherwise.
* `f84Weight` (eq. S31, S9): the weights the proof of Proposition 2 expands, and
  `f84Weight_eq_phi`: their product form
  `φ_R(x_a, x_b) φ_Y(x_c, x_d) + φ_Y(x_a, x_b) φ_R(x_c, x_d)`.
* `f84PrintedWeight` (Fig. 1D and the table of p. S5, as printed), `f84Printed_ne`: the printed
  table differs from eq. S31 on the columns `R₁R₂|Y₁Y₁` and `R₁R₁|Y₁Y₂`, which it exchanges.
* `lm1Weight`, `lm2Weight`, `lm3Weight` (fig. S2): weights of a pair of sites.
* `quartetWeight w s m`: the weight of the quartet tree `s` on the column `m`.
* `quartetSupport_add`, `sum_quartetSupport`: the quartet support is linear in the weights.
* `casterScore w S M` (Eq. 1): the sum over the columns of `M` and over the quartet trees of `S`;
  `eq1`: the same as a sum over the four-element sets of species.
-/

@[expose] public noncomputable section

open Finset Phylogenetics Phylogenetics.Nucleotide
open scoped Classical

namespace Caster

/-! ### JC69 -/

/-- **The JC69 weights for `ab|cd`** (Fig. 1C): `+1` for `XX|YY`, `-1/2` for `XX|YZ` and for
`YZ|XX`, and `0` for every other pattern (`X, Y, Z` distinct). -/
def jcWeight (xa xb xc xd : Nucleotide) : ℝ :=
  if xa = xb ∧ xc = xd ∧ xa ≠ xc then 1
  else if (xa = xb ∧ xc ≠ xd ∧ xc ≠ xa ∧ xd ≠ xa) ∨ (xc = xd ∧ xa ≠ xb ∧ xa ≠ xc ∧ xb ≠ xc) then
    -1 / 2
  else 0

/-! ### F84 -/

/-- The frequency `π_X` of a nucleotide, written `π_X`, `π_Ψ` in eq. S31-S32. -/
abbrev freq (π : Nucleotide → ℝ) (x : Nucleotide) : ℝ := π x

/-- Whether a nucleotide is a purine, as a proposition. -/
def isR (x : Nucleotide) : Prop := x.IsPurine = true

/-- Whether a nucleotide is a pyrimidine. -/
def isY (x : Nucleotide) : Prop := x.IsPurine = false

instance (x : Nucleotide) : Decidable (isR x) := inferInstanceAs (Decidable (_ = _))
instance (x : Nucleotide) : Decidable (isY x) := inferInstanceAs (Decidable (_ = _))

/-- **The F84 weights for `ab|cd`** as the proof of Proposition 2 expands them (eq. S31): for each
purine `χ` and pyrimidine `ψ`,
`π_R² π_Y² [χχ|ψψ or ψψ|χχ] - π_χ² π_Y² [RR|ψψ or ψψ|RR] - π_R² π_ψ² [χχ|YY or YY|χχ]
 + π_χ² π_ψ² [RR|YY or YY|RR]`, where `R` and `Y` stand for any purine and any pyrimidine. The third
line of eq. S31 prints `P(c + t, c + t, ψ, ψ)` (and eq. S32 `P(c + t, ψ, c + t, ψ)`) where `χ` is
meant, the reading of the representative table of p. S37 and of eq. S9. -/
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

/-- `φ_R(x, y)`: `2 π_A π_G` for two equal purines, `-(π_A² + π_G²)` for two distinct purines,
`0` otherwise. -/
def phiR (π : Nucleotide → ℝ) (x y : Nucleotide) : ℝ :=
  if isR x ∧ isR y then (if x = y then 2 * π A * π G else -(π A ^ 2 + π G ^ 2)) else 0

/-- `φ_Y(x, y)`: the same for pyrimidines. -/
def phiY (π : Nucleotide → ℝ) (x y : Nucleotide) : ℝ :=
  if isY x ∧ isY y then (if x = y then 2 * π C * π T else -(π C ^ 2 + π T ^ 2)) else 0

/-- **The product form of the F84 weights** (`supp:S9`, eq. S9):
`w = φ_R(x_a, x_b) φ_Y(x_c, x_d) + φ_Y(x_a, x_b) φ_R(x_c, x_d)`. -/
theorem f84Weight_eq_phi (π : Nucleotide → ℝ) (xa xb xc xd : Nucleotide) :
    f84Weight π xa xb xc xd = phiR π xa xb * phiY π xc xd + phiY π xa xb * phiR π xc xd := by
  have hAG : (A : Nucleotide) ∉ ({G} : Finset Nucleotide) := by decide
  have hCT : (C : Nucleotide) ∉ ({T} : Finset Nucleotide) := by decide
  simp only [f84Weight, Finset.sum_insert hAG, Finset.sum_singleton, Finset.sum_insert hCT, piR,
    piY]
  cases xa <;> cases xb <;> cases xc <;> cases xd <;>
    simp [phiR, phiY, isR, isY, Nucleotide.IsPurine] <;> ring

/-- **The F84 weights of Fig. 1D, as printed** (also the table of p. S5): two purines on one side
of `ab|cd` and two pyrimidines on the other: `4 π_A π_G π_C π_T` when both pairs are equal
(`R₁R₁|Y₁Y₁`), `-2 π_A π_G (π_C² + π_T²)` when the purines differ (`R₁R₂|Y₁Y₁`),
`-2 π_C π_T (π_A² + π_G²)` when the pyrimidines differ (`R₁R₁|Y₁Y₂`),
`(π_A² + π_G²)(π_C² + π_T²)` when both differ, and `0` for the other patterns. -/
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

/-- **The printed table and eq. S31 disagree** (E1). They differ exactly on the patterns
`R₁R₂|Y₁Y₁` and `R₁R₁|Y₁Y₂` (and their mirror images), whose weights the printed table exchanges;
the two agree everywhere if and only if `π_A π_G (π_C² + π_T²) = π_C π_T (π_A² + π_G²)`. -/
theorem f84Printed_ne (π : Nucleotide → ℝ) :
    (f84PrintedWeight π A G C C = -2 * π A * π G * (π C ^ 2 + π T ^ 2) ∧
      f84Weight π A G C C = -2 * π C * π T * (π A ^ 2 + π G ^ 2) ∧
      f84PrintedWeight π A A C T = -2 * π C * π T * (π A ^ 2 + π G ^ 2) ∧
      f84Weight π A A C T = -2 * π A * π G * (π C ^ 2 + π T ^ 2)) ∧
    ((f84PrintedWeight π = f84Weight π) ↔
      π A * π G * (π C ^ 2 + π T ^ 2) = π C * π T * (π A ^ 2 + π G ^ 2)) := by
  have h1 : f84PrintedWeight π A G C C = -2 * π A * π G * (π C ^ 2 + π T ^ 2) := by
    simp [f84PrintedWeight, isR, isY, Nucleotide.IsPurine]
  have h2 : f84Weight π A G C C = -2 * π C * π T * (π A ^ 2 + π G ^ 2) := by
    rw [f84Weight_eq_phi]; simp [phiR, phiY, isR, isY, Nucleotide.IsPurine]; ring
  have h3 : f84PrintedWeight π A A C T = -2 * π C * π T * (π A ^ 2 + π G ^ 2) := by
    simp [f84PrintedWeight, isR, isY, Nucleotide.IsPurine]
  have h4 : f84Weight π A A C T = -2 * π A * π G * (π C ^ 2 + π T ^ 2) := by
    rw [f84Weight_eq_phi]; simp [phiR, phiY, isR, isY, Nucleotide.IsPurine]; ring
  refine ⟨⟨h1, h2, h3, h4⟩, fun h => ?_, fun h => ?_⟩
  · have h' := congrFun (congrFun (congrFun (congrFun h A) G) C) C
    rw [h1, h2] at h'
    linear_combination (-1 / 2 : ℝ) * h'
  · -- on `R₁R₂|Y₁Y₁` the two differ by `-2` times the difference of the two sides of `h`, on
    -- `R₁R₁|Y₁Y₂` by `2` times it, and they agree on every other pattern
    funext xa xb xc xd
    rw [f84Weight_eq_phi]
    cases xa <;> cases xb <;> cases xc <;> cases xd <;>
      simp [f84PrintedWeight, phiR, phiY, isR, isY, Nucleotide.IsPurine] <;>
      first | ring1 | linear_combination 2 * h | linear_combination (-2) * h

/-! ### LM models: pairs of sites -/

/-- Whether the first sites of the two pairs fall in different classes of `κ` (`RN, YN` or
`YN, RN` for LM1). -/
def differFst {β : Type*} (κ : β → Bool) (u v : β × β) : ℝ :=
  if κ u.1 ≠ κ v.1 then 1 else 0

/-- Whether the second sites of the two pairs fall in different classes. -/
def differSnd {β : Type*} (κ : β → Bool) (u v : β × β) : ℝ :=
  if κ u.2 ≠ κ v.2 then 1 else 0

/-- **The weights of CASTER-pair for an LM model** (fig. S2), for the classes `κ` and the product
`p = π_R π_Y` of their frequencies. Each column of fig. S2 is a pattern, and a pair of columns
matching several patterns gets the sum of their weights: `+1` for the eight patterns
`RN YN | NR NY`, …, in which the first sites separate `a` from `b` and the second sites `c` from
`d`, or the reverse, and `-4 π_R π_Y` for the four patterns `RN YN | NN NN`, …, in which the first
sites separate `a` from `b`, or `c` from `d`. -/
def lmWeight {β : Type*} (κ : β → Bool) (p : ℝ) (xa xb xc xd : β × β) : ℝ :=
  differFst κ xa xb * differSnd κ xc xd + differSnd κ xa xb * differFst κ xc xd -
    4 * p * (differFst κ xa xb + differFst κ xc xd)

/-- The weights of fig. S2A (LM1: `R`, `Y`). -/
def lm1Weight (π : Nucleotide → ℝ) : Nucleotide × Nucleotide → Nucleotide × Nucleotide →
    Nucleotide × Nucleotide → Nucleotide × Nucleotide → ℝ :=
  lmWeight classRY (piR π * piY π)

/-- The weights of fig. S2B (LM2: `W = {A, T}`, `S = {C, G}`). -/
def lm2Weight (π : Nucleotide → ℝ) : Nucleotide × Nucleotide → Nucleotide × Nucleotide →
    Nucleotide × Nucleotide → Nucleotide × Nucleotide → ℝ :=
  lmWeight classWS ((π A + π T) * (π C + π G))

/-- The weights of fig. S2C (LM3: `M = {A, C}`, `K = {G, T}`). -/
def lm3Weight (π : Nucleotide → ℝ) : Nucleotide × Nucleotide → Nucleotide × Nucleotide →
    Nucleotide × Nucleotide → Nucleotide × Nucleotide → ℝ :=
  lmWeight classMK ((π A + π C) * (π G + π T))

/-- **One, two or four distinct bases under JC69** (`main:jc69-informative`): a pattern with one
base, or with four distinct bases, gets weight `0` for every topology; a pattern with two bases,
two of each, supports one topology with `+1` and gives the others `0`; a pattern with two bases,
three of one and one of the other, gets `0` for every topology (the main text says that "sites with
exactly two distinct nucleotide bases for a quartet clearly support one of the topologies", which
holds for the patterns `XX|YY` only). -/
theorem jcWeight_informative (xa xb xc xd : Nucleotide) :
    ((xa = xb ∧ xb = xc ∧ xc = xd) ∨ [xa, xb, xc, xd].Nodup →
      jcWeight xa xb xc xd = 0 ∧ jcWeight xa xc xb xd = 0 ∧ jcWeight xa xd xb xc = 0) ∧
    (xa = xb ∧ xc = xd ∧ xa ≠ xc →
      jcWeight xa xb xc xd = 1 ∧ jcWeight xa xc xb xd = 0 ∧ jcWeight xa xd xb xc = 0) ∧
    ((xa = xb ∧ xb = xc ∧ xc ≠ xd) ∨ (xa = xb ∧ xb = xd ∧ xd ≠ xc) ∨ (xa = xc ∧ xc = xd ∧ xd ≠ xb) ∨
        (xb = xc ∧ xc = xd ∧ xd ≠ xa) →
      jcWeight xa xb xc xd = 0 ∧ jcWeight xa xc xb xd = 0 ∧ jcWeight xa xd xb xc = 0) := by
  cases xa <;> cases xb <;> cases xc <;> cases xd <;> norm_num [jcWeight]

/-- **The signs of the F84 weights** (`main:f84-signs`): with positive frequencies summing to one, a
pattern has a nonzero weight for `ab|cd` only if it has two purines on one side and two pyrimidines
on the other; with three distinct bases its weight is negative, with two or four positive. -/
theorem f84Weight_signs {π : Nucleotide → ℝ} (hπ : IsPosDistribution π)
    (xa xb xc xd : Nucleotide) :
    (f84Weight π xa xb xc xd ≠ 0 →
      (isR xa ∧ isR xb ∧ isY xc ∧ isY xd) ∨ (isY xa ∧ isY xb ∧ isR xc ∧ isR xd)) ∧
    ((isR xa ∧ isR xb ∧ isY xc ∧ isY xd) ∨ (isY xa ∧ isY xb ∧ isR xc ∧ isR xd) →
      ((xa = xb) ≠ (xc = xd) → f84Weight π xa xb xc xd < 0) ∧
      ((xa = xb) = (xc = xd) → 0 < f84Weight π xa xb xc xd)) := by
  have hA := hπ.1 A
  have hG := hπ.1 G
  have hC := hπ.1 C
  have hT := hπ.1 T
  have h1 : 0 < 2 * π A * π G := by positivity
  have h2 : 0 < 2 * π C * π T := by positivity
  have h3 : 0 < π A ^ 2 + π G ^ 2 := by positivity
  have h4 : 0 < π C ^ 2 + π T ^ 2 := by positivity
  have p1 := mul_pos h1 h2
  have p2 := mul_pos h3 h4
  have p3 := mul_pos h1 h4
  have p4 := mul_pos h3 h2
  rw [f84Weight_eq_phi]
  cases xa <;> cases xb <;> cases xc <;> cases xd <;>
    simp [phiR, phiY, isR, isY, Nucleotide.IsPurine] <;> nlinarith

/-! ### Weights of the other topologies -/

variable {α : Type*}

/-- The weights for `ac|bd` given those for `ab|cd`. -/
def toACBD (w : α → α → α → α → ℝ) : α → α → α → α → ℝ := fun xa xb xc xd => w xa xc xb xd

/-- The weights for `ad|bc` given those for `ab|cd`. -/
def toADBC (w : α → α → α → α → ℝ) : α → α → α → α → ℝ := fun xa xb xc xd => w xa xd xb xc

/-- A weight is symmetric under the relabellings that fix the topology `ab|cd`: exchanging `a`
and `b`, `c` and `d`, and the two cherries. -/
def IsQuartetSymmetric (w : α → α → α → α → ℝ) : Prop :=
  (∀ xa xb xc xd, w xa xb xc xd = w xb xa xc xd) ∧
    (∀ xa xb xc xd, w xa xb xc xd = w xa xb xd xc) ∧
    ∀ xa xb xc xd, w xa xb xc xd = w xc xd xa xb

theorem isQuartetSymmetric_jcWeight : IsQuartetSymmetric jcWeight := by
  refine ⟨fun xa xb xc xd => ?_, fun xa xb xc xd => ?_, fun xa xb xc xd => ?_⟩ <;>
    cases xa <;> cases xb <;> cases xc <;> cases xd <;> rfl

/-- `φ_R` is symmetric. -/
private theorem weights_phiR_comm (π : Nucleotide → ℝ) (x y : Nucleotide) :
    phiR π x y = phiR π y x := by
  cases x <;> cases y <;> rfl

/-- `φ_Y` is symmetric. -/
private theorem weights_phiY_comm (π : Nucleotide → ℝ) (x y : Nucleotide) :
    phiY π x y = phiY π y x := by
  cases x <;> cases y <;> rfl

theorem isQuartetSymmetric_f84Weight (π : Nucleotide → ℝ) :
    IsQuartetSymmetric (f84Weight π) := by
  refine ⟨fun xa xb xc xd => ?_, fun xa xb xc xd => ?_, fun xa xb xc xd => ?_⟩ <;>
    rw [f84Weight_eq_phi, f84Weight_eq_phi]
  · rw [weights_phiR_comm π xa, weights_phiY_comm π xa]
  · rw [weights_phiR_comm π xc, weights_phiY_comm π xc]
  · ring

theorem isQuartetSymmetric_lmWeight {β : Type*} (κ : β → Bool) (p : ℝ) :
    IsQuartetSymmetric (lmWeight κ p) := by
  have hF : ∀ u v : β × β, differFst κ u v = differFst κ v u := fun u v => by
    unfold differFst; by_cases h : κ u.1 = κ v.1 <;> simp [h, eq_comm]
  have hS : ∀ u v : β × β, differSnd κ u v = differSnd κ v u := fun u v => by
    unfold differSnd; by_cases h : κ u.2 = κ v.2 <;> simp [h, eq_comm]
  refine ⟨fun xa xb xc xd => ?_, fun xa xb xc xd => ?_, fun xa xb xc xd => ?_⟩ <;>
    unfold lmWeight
  · rw [hF xa, hS xa]
  · rw [hF xc, hS xc]
  · ring

/-! ### The objective -/

section Objective

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The weight of the quartet tree `s` on the column `m`: the weight of the pattern `(m a, m b,
m c, m d)` for any listing `a, b | c, d` of its cherries, averaged over the eight listings. For a
weight symmetric under the relabellings that fix `ab|cd` it is the weight at any listing
(`quartetWeight_eq`). -/
def quartetWeight (w : α → α → α → α → ℝ) (s : QuartetTree X) (m : X → α) : ℝ :=
  (1 / 8) * ∑ abcd : X × X × X × X,
    if ({abcd.1, abcd.2.1} ∈ s.val ∧ {abcd.2.2.1, abcd.2.2.2} ∈ s.val ∧ abcd.1 ≠ abcd.2.1 ∧
        abcd.2.2.1 ≠ abcd.2.2.2 ∧ ({abcd.1, abcd.2.1} : Finset X) ≠ {abcd.2.2.1, abcd.2.2.2})
    then w (m abcd.1) (m abcd.2.1) (m abcd.2.2.1) (m abcd.2.2.2) else 0

omit [Fintype X] in
/-- Two pairs are equal exactly when their elements agree in some order. -/
private theorem weights_pair_eq_pair {x y u v : X} :
    ({x, y} : Finset X) = {u, v} ↔ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  rw [← Finset.coe_inj, Finset.coe_pair, Finset.coe_pair, Set.pair_eq_pair_iff]

/-- For a symmetric weight, the weight of the quartet tree `ab|cd` is
`w (m a) (m b) (m c) (m d)`. -/
theorem quartetWeight_eq {w : α → α → α → α → ℝ} (hw : IsQuartetSymmetric w) {s : QuartetTree X}
    {a b c d : X} (hab : ({a, b} : Finset X) ∈ s.val) (hcd : ({c, d} : Finset X) ∈ s.val)
    (hne : [a, b, c, d].Nodup) (m : X → α) :
    quartetWeight w s m = w (m a) (m b) (m c) (m d) := by
  obtain ⟨hw1, hw2, hw3⟩ := hw
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hne
  obtain ⟨⟨hab', hac, had⟩, ⟨hbc, hbd⟩, hcd'⟩ := hne
  have hpair : ({a, b} : Finset X) ≠ {c, d} := by
    rw [Ne, weights_pair_eq_pair]; tauto
  have hs : s.val = {{a, b}, {c, d}} := by
    symm
    apply eq_of_subset_of_card_le
    · intro B hB
      rcases mem_insert.1 hB with rfl | hB
      · exact hab
      · rw [mem_singleton.1 hB]; exact hcd
    · rw [s.property.1, card_pair hpair]
  have hmem : ∀ x y : X, ({x, y} : Finset X) ∈ s.val ↔
      ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) ∨ ((x = c ∧ y = d) ∨ (x = d ∧ y = c)) := by
    intro x y
    rw [hs, mem_insert, mem_singleton, weights_pair_eq_pair, weights_pair_eq_pair]
  -- the eight listings of the cherries of `s`
  let L : Finset (X × X × X × X) := {(a, b, c, d), (b, a, c, d), (a, b, d, c), (b, a, d, c),
    (c, d, a, b), (d, c, a, b), (c, d, b, a), (d, c, b, a)}
  have hL : (univ.filter fun abcd : X × X × X × X => {abcd.1, abcd.2.1} ∈ s.val ∧
      {abcd.2.2.1, abcd.2.2.2} ∈ s.val ∧ abcd.1 ≠ abcd.2.1 ∧
      abcd.2.2.1 ≠ abcd.2.2.2 ∧
      ({abcd.1, abcd.2.1} : Finset X) ≠ {abcd.2.2.1, abcd.2.2.2}) = L := by
    ext ⟨x, y, u, v⟩
    simp only [mem_filter, mem_univ, true_and, hmem, Ne, weights_pair_eq_pair, L, mem_insert,
      mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩),
        (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), -, -, h⟩ <;> simp_all
    · rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩) <;> simp_all [eq_comm]
  unfold quartetWeight
  rw [← Finset.sum_filter, hL]
  simp only [L]
  rw [sum_insert (by simp [*, eq_comm]), sum_insert (by simp [*, eq_comm]),
    sum_insert (by simp [*, eq_comm]), sum_insert (by simp [*, eq_comm]),
    sum_insert (by simp [*, eq_comm]), sum_insert (by simp [*, eq_comm]),
    sum_insert (by simp [*, eq_comm]), sum_singleton]
  -- each listing has the weight of `(a, b, c, d)`, by the symmetries
  have e1 := hw1 (m a) (m b) (m c) (m d)
  have e2 := hw2 (m a) (m b) (m c) (m d)
  have e3 := hw2 (m b) (m a) (m c) (m d)
  have e4 := hw3 (m a) (m b) (m c) (m d)
  have e5 := hw1 (m c) (m d) (m a) (m b)
  have e6 := hw2 (m c) (m d) (m a) (m b)
  have e7 := hw2 (m d) (m c) (m a) (m b)
  simp only
  linarith

/-- The quartet support is additive in the weights. -/
theorem quartetSupport_add (w w' : QuartetTree X → ℝ) (T : Finset (Finset X)) :
    quartetSupport w T + quartetSupport w' T = quartetSupport (fun q => w q + w' q) T := by
  unfold quartetSupport
  rw [← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  split_ifs <;> simp

/-- The quartet support of a sum of weights over a finite set is the sum of their quartet
supports. -/
theorem sum_quartetSupport {ι : Type*} (S : Finset ι) (w : ι → QuartetTree X → ℝ)
    (T : Finset (Finset X)) :
    ∑ i ∈ S, quartetSupport (w i) T = quartetSupport (fun q => ∑ i ∈ S, w i q) T := by
  unfold quartetSupport
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  split_ifs <;> simp

/-- **CASTER's objective** (Eq. 1, eq. S4): the sum, over the columns `M j` of the alignment and
over the quartet trees of the candidate tree `S`, of the weight of the quartet tree on the column.
The weights `w j` of column `j` may depend on the column (on the base frequencies of its gene,
`w_i` in eq. S4). -/
def casterScore {ι : Type*} [Fintype ι] (w : ι → α → α → α → α → ℝ) (M : ι → X → α)
    (S : Finset (Finset X)) : ℝ :=
  ∑ j, quartetSupport (fun s => quartetWeight (w j) s (M j)) S

/-- **Eq. 1 and eq. S4 agree** (`eq:1`, `supp:S4-eq1`): the score is the sum, over the four-element
sets `q` of species and the columns, of the weight of the quartet tree that `S` displays on `q`
(none, for an unresolved `q`). -/
theorem eq1 {ι : Type*} [Fintype ι] (w : ι → α → α → α → α → ℝ) (M : ι → X → α)
    (S : Finset (Finset X)) :
    casterScore w M S =
      ∑ q ∈ (univ : Finset X).powersetCard 4, ∑ j,
        ∑ s ∈ treesOn q, if Displays S s then quartetWeight (w j) s (M j) else 0 := by
  unfold casterScore
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold quartetSupport
  -- the quartet trees, grouped by their sets of taxa
  symm
  exact Finset.sum_fiberwise_of_maps_to (g := QuartetTree.taxa)
    (fun s _ => by simp [mem_powersetCard, s.card_taxa]) _

/-- A binary tree displays exactly one quartet tree on each four-element set of species, so that
Eq. 1 sums one weight per quartet and column (`eq:1`). -/
theorem existsUnique_displays {S : Finset (Finset X)} (hS : IsBinaryTree S) {q : Finset X}
    (hq : q.card = 4) : ∃! s, s ∈ treesOn q ∧ Displays S s := by
  obtain ⟨s, hs, hd⟩ := hS.exists_displays hq
  refine ⟨s, ⟨hs, hd⟩, fun s' hs' => ?_⟩
  obtain ⟨H, hH, hHS, -⟩ := hS
  exact IsUnrootedTree.displays_unique ⟨H, hH, hHS⟩ hs'.2 hd
    (by rw [mem_treesOn.1 hs'.1, mem_treesOn.1 hs])

end Objective

end Caster
