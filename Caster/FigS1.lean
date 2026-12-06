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
  sorry

/-- The expected gap of fig. S1 on Felsenstein's zone tree. -/
def felsenstein (x r : ℝ) : ℝ :=
  expectedSiteWeight uniformFreq jc69Rate (0.1 * r) 0.1 (0.1 * r) 0.1 0.1 (jcWeightX x) -
    expectedSiteWeight uniformFreq jc69Rate (0.1 * r) 0.1 (0.1 * r) 0.1 0.1 (toACBD (jcWeightX x))

/-- The expected gap of fig. S1 on Farris's zone tree. -/
def farris (x r : ℝ) : ℝ :=
  expectedSiteWeight uniformFreq jc69Rate (0.1 * r) (0.1 * r) 0.1 0.1 0.1 (jcWeightX x) -
    expectedSiteWeight uniformFreq jc69Rate (0.1 * r) (0.1 * r) 0.1 0.1 0.1 (toACBD (jcWeightX x))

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
