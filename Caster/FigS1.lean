module

public import Caster.Prop2

/-!
# The weight of three-base sites under JC69 (main text p. 8, fig. S1)

Zhang, Nielsen, Mirarab (2025), Materials and methods: "Suppose we completely ignore three-nucleotide
sites ... Farris zone trees are recovered correctly with a large gap ... but Felsenstein zone trees
are recovered incorrectly. ... as we decrease the three-nucleotide vote from 0 toward -1/2 we
start to favor the right topology for Felsenstein's zone while retaining positive scores for
Farris'. Further decreasing the weights results in the wrong tree for Farris, leaving us with -1/2
as a viable weight"; and fig. S1.

`jcWeightX x`: the JC69 weights with `x` in place of `-1/2` for the patterns `XX|YZ` and `YZ|XX`.
`felsenstein x r` and `farris x r`: the expected gap `E[w(ab|cd) - w(ac|bd)]` per site under JC69
on the gene trees of fig. S1A: Felsenstein's zone, pendant lengths `0.1 r, 0.1, 0.1 r, 0.1` for
`a, b, c, d` and internal length `0.1`; Farris's zone, pendant lengths `0.1 r, 0.1 r, 0.1, 0.1`.

* `figS1_zero` (`figS1:zero`): with `x = 0`, the Farris tree has a positive gap for every
  `r ∈ [1, 12)`, and the Felsenstein tree a negative one for some `r`.
* `figS1_toward_half` (`figS1:zero`): for `x ∈ [-1/2, 0]` the Farris tree keeps a positive gap,
  and a weight that recovers the Felsenstein tree keeps recovering it down to `-1/2`.
* `figS1_minus_one` (`figS1:minus-one`): with `x = -1`, the Farris tree has a negative gap for
  some `r ∈ [1, 12)`.
* `figS1_equal`, `figS1_half` (`figS1:equal`, `figS1:half`): `felsenstein (-1/2) r =
  farris (-1/2) r`, and both are positive, for every `r`.
* `figS1_unique_false` (`figS1:unique`, E5): the caption's "`-1/2` is the only weight `x` that
  leads to positive gap scores for both Felsenstein and Farris trees across all `r` values"
  (`1 ≤ r < 12`) is false: `x = -49/100` gives positive gaps on the whole range.
* `figS1_unique` (deviation): over all `r ≥ 1`, `-1/2` is the only such weight.
-/

@[expose] public noncomputable section

open Finset Phylogenetics Phylogenetics.Nucleotide

namespace Caster

/-- The JC69 weights with the weight `x` for the patterns `XX|YZ` and `YZ|XX` (`-1/2` in
Fig. 1C). -/
def jcWeightX (x : ℝ) (xa xb xc xd : Nucleotide) : ℝ :=
  if xa = xb ∧ xc = xd ∧ xa ≠ xc then 1
  else if (xa = xb ∧ xc ≠ xd ∧ xc ≠ xa ∧ xd ≠ xa) ∨ (xc = xd ∧ xa ≠ xb ∧ xa ≠ xc ∧ xb ≠ xc) then x
  else 0

theorem jcWeightX_neg_half : jcWeightX (-1 / 2) = jcWeight := by
  funext xa xb xc xd
  unfold jcWeightX jcWeight
  split_ifs <;> rfl

/-- The expected gap of fig. S1 on Felsenstein's zone tree. -/
def felsenstein (x r : ℝ) : ℝ :=
  expectedSiteWeight uniformFreq jc69Rate (0.1 * r) 0.1 (0.1 * r) 0.1 0.1 (jcWeightX x) -
    expectedSiteWeight uniformFreq jc69Rate (0.1 * r) 0.1 (0.1 * r) 0.1 0.1 (toACBD (jcWeightX x))

/-- The expected gap of fig. S1 on Farris's zone tree. -/
def farris (x r : ℝ) : ℝ :=
  expectedSiteWeight uniformFreq jc69Rate (0.1 * r) (0.1 * r) 0.1 0.1 0.1 (jcWeightX x) -
    expectedSiteWeight uniformFreq jc69Rate (0.1 * r) (0.1 * r) 0.1 0.1 0.1 (toACBD (jcWeightX x))

/-! ### The closed forms of the gaps -/

/-- A sum over the four nucleotides, written out. -/
private theorem figS1_sum_nuc (f : Nucleotide → ℝ) : ∑ x, f x = f A + f G + f C + f T := by
  simp [Finset.sum, Finset.univ, Fintype.elems, Nucleotide.enumList]
  ring

set_option maxHeartbeats 0 in
/-- **The JC69 gap of the weights `jcWeightX x`** on the quartet tree `ab|cd` with pendant lengths
`ℓa, ℓb, ℓc, ℓd` and internal length `ℓx`: writing `p_i = e^{-4/3 ℓ_i}`,
`E[w(ab|cd) - w(ac|bd)] = 3/16 ((2x + 1)(p_a p_b + p_c p_d - p_a p_c p_x - p_b p_d p_x) +
2(1 - 2x) p_a p_b p_c p_d (1 - p_x))`. The proof sums the pattern law of eq. S24, with the JC69
transition probabilities of eq. S22, over the patterns on which the two weights differ. -/
theorem figS1_gap (x ℓa ℓb ℓc ℓd ℓx : ℝ) :
    expectedSiteWeight uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx (jcWeightX x) -
        expectedSiteWeight uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx (toACBD (jcWeightX x)) =
      3 / 16 * ((2 * x + 1) * (Real.exp (-(4 / 3) * ℓa) * Real.exp (-(4 / 3) * ℓb) +
          Real.exp (-(4 / 3) * ℓc) * Real.exp (-(4 / 3) * ℓd) -
          Real.exp (-(4 / 3) * ℓa) * Real.exp (-(4 / 3) * ℓc) * Real.exp (-(4 / 3) * ℓx) -
          Real.exp (-(4 / 3) * ℓb) * Real.exp (-(4 / 3) * ℓd) * Real.exp (-(4 / 3) * ℓx)) +
        2 * (1 - 2 * x) * (Real.exp (-(4 / 3) * ℓa) * Real.exp (-(4 / 3) * ℓb) *
          Real.exp (-(4 / 3) * ℓc) * Real.exp (-(4 / 3) * ℓd) *
          (1 - Real.exp (-(4 / 3) * ℓx)))) := by
  simp only [expectedSiteWeight, ← Finset.sum_sub_distrib, ← mul_sub]
  simp only [figS1_sum_nuc, toACBD, jcWeightX, reduceCtorEq, ne_eq, not_true_eq_false,
    not_false_eq_true, and_true, and_false, true_and, false_and, or_false, false_or, ↓reduceIte,
    sub_self, sub_zero, zero_sub, mul_zero, add_zero, zero_add, mul_neg]
  simp only [quartetPatternProb, figS1_sum_nuc, eq_S22, uniformFreq, ↓reduceIte, reduceCtorEq]
  generalize Real.exp (-(4 / 3) * ℓa) = pa
  generalize Real.exp (-(4 / 3) * ℓb) = pb
  generalize Real.exp (-(4 / 3) * ℓc) = pc
  generalize Real.exp (-(4 / 3) * ℓd) = pd
  generalize Real.exp (-(4 / 3) * ℓx) = px
  ring

/-- `e^{-4/3 · 0.1}`: the JC69 factor of a branch of length `0.1`. -/
private def figS1E : ℝ := Real.exp (-(4 / 3) * 0.1)

/-- `e^{-4/3 · 0.1 r}`: the JC69 factor of a branch of length `0.1 r`. -/
private def figS1U (r : ℝ) : ℝ := Real.exp (-(4 / 3) * (0.1 * r))

/-- `e^{-4/3 Σℓ}(1 - e^{-4/3 ℓx})`, the same on both trees of fig. S1A. -/
private def figS1D (r : ℝ) : ℝ := figS1U r ^ 2 * figS1E ^ 2 * (1 - figS1E)

/-- Minus the coefficient of `(2x + 1)` in the first-order part of the gap on Felsenstein's tree. -/
private def figS1AFel (r : ℝ) : ℝ := figS1E * (figS1E ^ 2 - 2 * figS1U r + figS1U r ^ 2)

/-- The coefficient of `(2x + 1)` in the first-order part of the gap on Farris's tree. -/
private def figS1AFar (r : ℝ) : ℝ := figS1U r ^ 2 + figS1E ^ 2 - 2 * figS1U r * figS1E ^ 2

/-- The gap on Felsenstein's tree: `3/16 (4D - (2x + 1)(A + 2D))`. -/
private theorem figS1_felsenstein_eq (x r : ℝ) :
    felsenstein x r = 3 / 16 * (4 * figS1D r - (2 * x + 1) * (figS1AFel r + 2 * figS1D r)) := by
  unfold felsenstein figS1D figS1AFel figS1U figS1E
  rw [figS1_gap]
  ring

/-- The gap on Farris's tree: `3/16 (4D + (2x + 1)(A - 2D))`. -/
private theorem figS1_farris_eq (x r : ℝ) :
    farris x r = 3 / 16 * (4 * figS1D r + (2 * x + 1) * (figS1AFar r - 2 * figS1D r)) := by
  unfold farris figS1D figS1AFar figS1U figS1E
  rw [figS1_gap]
  ring

private theorem figS1E_pos : 0 < figS1E := Real.exp_pos _

private theorem figS1E_bounds : 13 / 15 ≤ figS1E ∧ figS1E ≤ 15 / 17 := by
  have h1 := Real.add_one_le_exp (-(4 / 3) * 0.1)
  have h2 := Real.add_one_le_exp ((4 / 3) * 0.1)
  have h3 : figS1E * Real.exp ((4 / 3) * 0.1) = 1 := by
    rw [figS1E, ← Real.exp_add]; norm_num
  have h4 := figS1E_pos
  constructor
  · rw [figS1E]; norm_num at h1 ⊢; linarith
  · norm_num at h2 h3; nlinarith

private theorem figS1U_pos (r : ℝ) : 0 < figS1U r := Real.exp_pos _

/-- `e^{-2r/15} (1 + 2r/15) ≤ 1`. -/
private theorem figS1U_mul_le (r : ℝ) : figS1U r * (1 + 2 * r / 15) ≤ 1 := by
  have h1 := Real.add_one_le_exp (2 * r / 15)
  have h2 : figS1U r * Real.exp (2 * r / 15) = 1 := by
    rw [figS1U, ← Real.exp_add]; norm_num; ring_nf
  have h3 := figS1U_pos r
  nlinarith

/-- For `r ≤ 12`, `e^{-2r/15} ≥ e^{-24/15} = (e^{-2/15})^12`. -/
private theorem figS1U_ge (r : ℝ) (hr : r ≤ 12) : figS1E ^ 12 ≤ figS1U r := by
  rw [figS1E, figS1U, ← Real.exp_mul_natCast, Real.exp_le_exp]
  norm_num
  linarith

private theorem figS1D_pos (r : ℝ) : 0 < figS1D r := by
  have := figS1E_bounds
  have := figS1U_pos r
  unfold figS1D
  apply mul_pos (by positivity)
  linarith

/-- `U² + E² - 2UE² = (U - E²)² + E²(1 - E²) > 0`. -/
private theorem figS1AFar_pos (r : ℝ) : 0 < figS1AFar r := by
  have hE := figS1E_bounds
  have hE0 := figS1E_pos
  unfold figS1AFar
  nlinarith [sq_nonneg (figS1U r - figS1E ^ 2), mul_pos (pow_pos hE0 2)
    (show 0 < 1 - figS1E ^ 2 by nlinarith)]

/-- The length ratio `r₀ = 15 log 2 ∈ [1, 12)`, at which `e^{-2 r₀/15} = 1/4`. -/
private theorem figS1_r₀ :
    1 ≤ 15 * Real.log 2 ∧ 15 * Real.log 2 < 12 ∧ figS1U (15 * Real.log 2) = 1 / 4 := by
  have hlo := Real.one_sub_inv_le_log_of_pos (x := 2) two_pos
  have hhi : Real.log 2 < 0.8 := by
    rw [Real.log_lt_iff_lt_exp two_pos]
    have := Real.quadratic_le_exp_of_nonneg (x := 0.8) (by norm_num)
    norm_num at this ⊢
    linarith
  refine ⟨by norm_num at hlo; linarith, by norm_num at hhi; linarith, ?_⟩
  rw [figS1U, show -(4 / 3) * (0.1 * (15 * Real.log 2)) = -(2 * Real.log 2) by norm_num; ring,
    Real.exp_neg, Real.exp_ofNat_mul, Real.exp_log two_pos]
  norm_num

/-! ### The claims of fig. S1 -/

/-- **Ignoring three-base sites** (`figS1:zero`): with `x = 0`, Farris trees are recovered (a
positive gap for every `r ∈ [1, 12)`) and Felsenstein trees are not (a negative gap for some
`r ∈ [1, 12)`). -/
theorem figS1_zero :
    (∀ r, 1 ≤ r → r < 12 → 0 < farris 0 r) ∧ ∃ r, 1 ≤ r ∧ r < 12 ∧ felsenstein 0 r < 0 := by
  sorry

/-- **From `0` toward `-1/2`** (`figS1:zero`): "as we decrease the three-nucleotide vote from `0`
toward `-1/2` we start to favor the right topology for Felsenstein's zone while retaining positive
scores for Farris'". For `x ∈ [-1/2, 0]` Farris trees keep a positive gap; and once a weight
`x ∈ [-1/2, 0]` recovers a Felsenstein tree, every weight between it and `-1/2` recovers it too. -/
theorem figS1_toward_half :
    (∀ x, -1 / 2 ≤ x → x ≤ 0 → ∀ r, 1 ≤ r → r < 12 → 0 < farris x r) ∧
      ∀ r, 0 ≤ r → ∀ x x', -1 / 2 ≤ x' → x' ≤ x → 0 < felsenstein x r → 0 < felsenstein x' r := by
  sorry

/-- **Below `-1/2`** (`figS1:minus-one`): with `x = -1`, a Farris tree has a negative gap for
some `r ∈ [1, 12)`. -/
theorem figS1_minus_one : ∃ r, 1 ≤ r ∧ r < 12 ∧ farris (-1) r < 0 := by
  sorry

/-- **Fig. S1, caption** (`figS1:equal`): `Felsenstein(-0.5, r) = Farris(-0.5, r)` for all `r`. -/
theorem figS1_equal (r : ℝ) : felsenstein (-1 / 2) r = farris (-1 / 2) r := by
  sorry

/-- **`-1/2` recovers both** (`figS1:half`): for every `r ≥ 0`, both gaps are positive with
`x = -1/2`. -/
theorem figS1_half (r : ℝ) (hr : 0 ≤ r) : 0 < felsenstein (-1 / 2) r ∧ 0 < farris (-1 / 2) r := by
  sorry

/-- **The caption's uniqueness claim fails on its range** (`figS1:unique`, E5): with
`x = -49/100`, both gaps are positive for every `r ∈ [1, 12)`. -/
theorem figS1_unique_false :
    ∃ x : ℝ, x ≠ -1 / 2 ∧ ∀ r, 1 ≤ r → r < 12 → 0 < felsenstein x r ∧ 0 < farris x r := by
  sorry

/-- **Uniqueness over all `r ≥ 1`** (`figS1:unique`, its closest correct statement): `-1/2` is
the only weight with positive gaps on both trees for every `r ≥ 1`. -/
theorem figS1_unique (x : ℝ) :
    (∀ r, 1 ≤ r → 0 < felsenstein x r ∧ 0 < farris x r) ↔ x = -1 / 2 := by
  sorry

end Caster
