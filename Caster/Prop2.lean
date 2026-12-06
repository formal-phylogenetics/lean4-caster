module

public import Caster.Weights

/-!
# Proposition 2: expected weights on one gene tree

Zhang, Nielsen, Mirarab (2025), supplementary Proposition 2 (eq. S21) and its proof (eq. S22-S48).
For a gene tree with unrooted topology `ab|cd`, pendant lengths `ℓa, ℓb, ℓc, ℓd` and internal
length `ℓx` (in substitution units), the expected weight of `ab|cd` exceeds those of `ac|bd` and
`ad|bc`, which are equal, by `γ e^{-α (ℓa + ℓb + ℓc + ℓd)} (1 - e^{-β ℓx})`, with constants
`α, β, γ > 0` of the substitution model.

* `expectedSiteWeight`, `expectedPairWeight`: the expectation of a weight under eq. S24, for one
  site and for a pair of independent sites.
* `prop2_jc69`: JC69 (eq. S22-S30) with `α = β = 4/3`, `γ = 3/4`; `eq_S30`: the gap of the
  representative patterns of eq. S28-S29, `1/8 e^{-4/3 Σℓ}(1 - e^{-4/3 ℓx})`, which eq. S30 states
  as the gap of the whole expectation (E2).
* `prop2_f84`: F84 (eq. S31-S35) with `α = λ(1 + κ)`, `β = λ`, `γ = 8 π_A π_C π_G π_T π_R π_Y`;
  `eq_S33`: the gap of the representative weights of p. S37 (`χ = A`, `ψ = C`),
  `2 π_A π_C π_G π_T π_R π_Y e^{-λ(1+κ)Σℓ}(1 - e^{-λ ℓx})`, which eq. S33 states as the gap of the
  whole expectation (E3).
* `prop2_lm1` (eq. S36-S46): LM1 with `α = λ`, `β = 2λ`, `γ = 8 π_R² π_Y²`, where `λ` is the total
  rate of the lumped two-state chain of Lemma 1; `eq_S44`, `eq_S45`: the expected weights
  themselves; `prop2_lm1_coupled` (eq. S47-S48): the same by the chain on `RR, RY, YR, YY`.
* `prop2_lm2`, `prop2_lm3`: LM2 and LM3, by relabelling.
* `prop2_site`, `prop2_pair` (`prop2`, `eq:S17`): the statement of the paper, for each of the
  models: constants `α, β, γ > 0` such that the excess is `P(Σℓ) Q(ℓx)` with
  `P(x) = γ e^{-αx}` and `Q(x) = 1 - e^{-βx}`.
-/

@[expose] public noncomputable section

open Finset Phylogenetics Phylogenetics.Nucleotide

namespace Caster

/-- The expected weight of one site on the gene tree `ab|cd` (eq. S24, S25). -/
def expectedSiteWeight (π : Nucleotide → ℝ) (Q : Matrix Nucleotide Nucleotide ℝ)
    (ℓa ℓb ℓc ℓd ℓx : ℝ) (w : Nucleotide → Nucleotide → Nucleotide → Nucleotide → ℝ) : ℝ :=
  ∑ xa, ∑ xb, ∑ xc, ∑ xd, quartetPatternProb π Q ℓa ℓb ℓc ℓd ℓx xa xb xc xd * w xa xb xc xd

/-- The expected weight of a pair of sites, evolving independently on the gene tree `ab|cd`. -/
def expectedPairWeight (π : Nucleotide → ℝ) (Q : Matrix Nucleotide Nucleotide ℝ)
    (ℓa ℓb ℓc ℓd ℓx : ℝ)
    (w : Nucleotide × Nucleotide → Nucleotide × Nucleotide → Nucleotide × Nucleotide →
      Nucleotide × Nucleotide → ℝ) : ℝ :=
  ∑ xa, ∑ xb, ∑ xc, ∑ xd, quartetPairProb π Q ℓa ℓb ℓc ℓd ℓx xa xb xc xd * w xa xb xc xd

/-! ### JC69 -/

/-- **Proposition 2 under JC69** (`prop2`, eq. S21 with eq. S30 corrected): on the gene tree `ab|cd`, the
expected JC69 weight of `ab|cd` exceeds those of `ac|bd` and `ad|bc` by
`3/4 e^{-4/3 (ℓa + ℓb + ℓc + ℓd)} (1 - e^{-4/3 ℓx})`. -/
theorem prop2_jc69 (ℓa ℓb ℓc ℓd ℓx : ℝ) :
    expectedSiteWeight uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx jcWeight -
        3 / 4 * Real.exp (-(4 / 3) * (ℓa + ℓb + ℓc + ℓd)) * (1 - Real.exp (-(4 / 3) * ℓx)) =
      expectedSiteWeight uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx (toACBD jcWeight) ∧
    expectedSiteWeight uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx (toACBD jcWeight) =
      expectedSiteWeight uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx (toADBC jcWeight) := by
  sorry

/-- The transition matrix of JC69 (`eq:S22`): `1/4 + 3/4 e^{-4t/3}` on the diagonal and
`1/4 - 1/4 e^{-4t/3}` off it. -/
theorem eq_S22 (t : ℝ) (x y : Nucleotide) :
    transition jc69Rate t x y =
      if x = y then 1 / 4 + 3 / 4 * Real.exp (-(4 / 3) * t) else 1 / 4 - 1 / 4 * Real.exp (-(4 / 3) * t) := by
  sorry

/-- The representative patterns of eq. S28 for `ab|cd`: `+1` for `aa|cc` and `cc|aa`, `-1` for
`aa|cg`, `aa|gc`, `cg|aa`, `gc|aa` (the table of p. S35). -/
def jcRepWeight (xa xb xc xd : Nucleotide) : ℝ :=
  (if (xa, xb, xc, xd) = (A, A, C, C) ∨ (xa, xb, xc, xd) = (C, C, A, A) then 1 else 0) -
    (if (xa, xb, xc, xd) = (A, A, C, G) ∨ (xa, xb, xc, xd) = (A, A, G, C) ∨
        (xa, xb, xc, xd) = (C, G, A, A) ∨ (xa, xb, xc, xd) = (G, C, A, A) then 1 else 0)

/-- **Eq. S30, as printed, holds for the representative patterns** (`eq:S30`): their gap is
`1/8 e^{-4/3 Σℓ}(1 - e^{-4/3 ℓx})`; the gap of the full weights is six times larger
(`prop2_jc69`), so eq. S30 understates the constant `γ` of Proposition 2 (E2). -/
theorem eq_S30 (ℓa ℓb ℓc ℓd ℓx : ℝ) :
    expectedSiteWeight uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx jcRepWeight -
        expectedSiteWeight uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx (toACBD jcRepWeight) =
      1 / 8 * Real.exp (-(4 / 3) * (ℓa + ℓb + ℓc + ℓd)) * (1 - Real.exp (-(4 / 3) * ℓx)) ∧
    expectedSiteWeight uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx jcWeight -
        expectedSiteWeight uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx (toACBD jcWeight) =
      6 * (expectedSiteWeight uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx jcRepWeight -
        expectedSiteWeight uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx (toACBD jcRepWeight)) := by
  sorry

/-! ### F84 -/

/-- **Proposition 2 under F84** (`prop2`, eq. S21 with eq. S33 corrected): on the gene tree `ab|cd`, for
positive frequencies and `κ ≥ 0`, the expected weight of `ab|cd` exceeds those of `ac|bd` and
`ad|bc` by `8 π_A π_C π_G π_T π_R π_Y e^{-λ(1+κ)(ℓa + ℓb + ℓc + ℓd)} (1 - e^{-λ ℓx})`, with `λ` of
eq. S35. -/
theorem prop2_f84 {π : Nucleotide → ℝ} (hπ : IsPosDistribution π) {κ : ℝ} (hκ : 0 ≤ κ)
    (ℓa ℓb ℓc ℓd ℓx : ℝ) :
    expectedSiteWeight π (f84Rate π κ) ℓa ℓb ℓc ℓd ℓx (f84Weight π) -
        8 * π A * π C * π G * π T * piR π * piY π *
          Real.exp (-(f84Lambda π κ * (1 + κ)) * (ℓa + ℓb + ℓc + ℓd)) *
          (1 - Real.exp (-f84Lambda π κ * ℓx)) =
      expectedSiteWeight π (f84Rate π κ) ℓa ℓb ℓc ℓd ℓx (toACBD (f84Weight π)) ∧
    expectedSiteWeight π (f84Rate π κ) ℓa ℓb ℓc ℓd ℓx (toACBD (f84Weight π)) =
      expectedSiteWeight π (f84Rate π κ) ℓa ℓb ℓc ℓd ℓx (toADBC (f84Weight π)) := by
  sorry

/-- The representative F84 weights of the table of p. S37 (`χ = A`, `ψ = C`): the summand of
eq. S31 for `χ = A`, `ψ = C`. -/
def f84RepWeight (π : Nucleotide → ℝ) (xa xb xc xd : Nucleotide) : ℝ :=
  piR π ^ 2 * piY π ^ 2 *
      ((if xa = A ∧ xb = A ∧ xc = C ∧ xd = C then 1 else 0) +
        (if xa = C ∧ xb = C ∧ xc = A ∧ xd = A then 1 else 0)) -
    π A ^ 2 * piY π ^ 2 *
      ((if isR xa ∧ isR xb ∧ xc = C ∧ xd = C then 1 else 0) +
        (if xa = C ∧ xb = C ∧ isR xc ∧ isR xd then 1 else 0)) -
    piR π ^ 2 * π C ^ 2 *
      ((if xa = A ∧ xb = A ∧ isY xc ∧ isY xd then 1 else 0) +
        (if isY xa ∧ isY xb ∧ xc = A ∧ xd = A then 1 else 0)) +
    π A ^ 2 * π C ^ 2 *
      ((if isR xa ∧ isR xb ∧ isY xc ∧ isY xd then 1 else 0) +
        (if isY xa ∧ isY xb ∧ isR xc ∧ isR xd then 1 else 0))

/-- **Eq. S33, as printed, holds for the representative weights** (`eq:S33`): their gap is
`2 π_A π_C π_G π_T π_R π_Y e^{-λ(1+κ)Σℓ}(1 - e^{-λ ℓx})`, a quarter of the gap of the full
weights (E3). -/
theorem eq_S33 {π : Nucleotide → ℝ} (hπ : IsPosDistribution π) {κ : ℝ} (hκ : 0 ≤ κ)
    (ℓa ℓb ℓc ℓd ℓx : ℝ) :
    expectedSiteWeight π (f84Rate π κ) ℓa ℓb ℓc ℓd ℓx (f84RepWeight π) -
        expectedSiteWeight π (f84Rate π κ) ℓa ℓb ℓc ℓd ℓx (toACBD (f84RepWeight π)) =
      2 * π A * π C * π G * π T * piR π * piY π *
        Real.exp (-(f84Lambda π κ * (1 + κ)) * (ℓa + ℓb + ℓc + ℓd)) * (1 - Real.exp (-f84Lambda π κ * ℓx)) :=
  by sorry

/-- **Eq. S35** (`eq:S35`): `λ` makes the expected number of substitutions per unit length of F84 one. -/
theorem eq_S35 {π : Nucleotide → ℝ} (hπ : IsPosDistribution π) {κ : ℝ} (hκ : 0 ≤ κ) :
    expectedRate π (f84Rate π κ) = 1 := by
  sorry

/-- **The F84 weights printed in Fig. 1D fail Proposition 2** (E1): with the frequencies
`(π_A, π_C, π_G, π_T) = (2/5, 1/5, 1/10, 3/10)`, `κ = 0` (F81), and a gene tree `ab|cd` (no
incomplete lineage sorting needed), the printed weights give `ac|bd` a larger expected weight than
`ab|cd`. -/
theorem printed_not_prop2 :
    ∃ (π : Nucleotide → ℝ) (ℓa ℓb ℓc ℓd ℓx : ℝ), IsPosDistribution π ∧ 0 < ℓa ∧ 0 < ℓb ∧ 0 < ℓc ∧
      0 < ℓd ∧ 0 < ℓx ∧
      expectedSiteWeight π (f84Rate π 0) ℓa ℓb ℓc ℓd ℓx (f84PrintedWeight π) <
        expectedSiteWeight π (f84Rate π 0) ℓa ℓb ℓc ℓd ℓx (toACBD (f84PrintedWeight π)) := by
  sorry

/-! ### LM models -/

/-- The total rate `λ` of the lumped two-state chain of LM1 (Lemma 1): `Q*` is `λ` times the
matrix of eq. S36. -/
def lm1LumpedRate (π : Nucleotide → ℝ) (α β : ℝ) : ℝ :=
  α + (π A - π G) * (π C - π T) / (piR π * piY π) * β

/-- **Eq. S44** (`eq:S44`): under LM1 the expected weight of `ab|cd` on the gene tree `ab|cd` is
`8 π_R² π_Y² e^{-λ(ℓa + ℓb + ℓc + ℓd)} - 8 π_R² π_Y²`. -/
theorem eq_S44 {π : Nucleotide → ℝ} {α β γ δ : ℝ} (h : IsLM1Param π α β γ δ)
    (ℓa ℓb ℓc ℓd ℓx : ℝ) :
    expectedPairWeight π (lm1Rate π α β γ δ) ℓa ℓb ℓc ℓd ℓx (lm1Weight π) =
      8 * piR π ^ 2 * piY π ^ 2 * Real.exp (-lm1LumpedRate π α β * (ℓa + ℓb + ℓc + ℓd)) -
        8 * piR π ^ 2 * piY π ^ 2 := by
  sorry

/-- **Eq. S45** (`eq:S45`): the expected weight of `ac|bd` (and of `ad|bc`) is
`8 π_R² π_Y² e^{-λ(ℓa + ℓb + ℓc + ℓd + 2ℓx)} - 8 π_R² π_Y²`. -/
theorem eq_S45 {π : Nucleotide → ℝ} {α β γ δ : ℝ} (h : IsLM1Param π α β γ δ)
    (ℓa ℓb ℓc ℓd ℓx : ℝ) :
    expectedPairWeight π (lm1Rate π α β γ δ) ℓa ℓb ℓc ℓd ℓx (toACBD (lm1Weight π)) =
        8 * piR π ^ 2 * piY π ^ 2 *
          Real.exp (-lm1LumpedRate π α β * (ℓa + ℓb + ℓc + ℓd + 2 * ℓx)) - 8 * piR π ^ 2 * piY π ^ 2 ∧
    expectedPairWeight π (lm1Rate π α β γ δ) ℓa ℓb ℓc ℓd ℓx (toADBC (lm1Weight π)) =
        8 * piR π ^ 2 * piY π ^ 2 *
          Real.exp (-lm1LumpedRate π α β * (ℓa + ℓb + ℓc + ℓd + 2 * ℓx)) - 8 * piR π ^ 2 * piY π ^ 2 := by
  sorry

/-- **Proposition 2 under LM1** (`prop2`, eq. S46), by lumping (Lemma 1) and the independence of the two
sites. -/
theorem prop2_lm1 {π : Nucleotide → ℝ} {α β γ δ : ℝ} (h : IsLM1Param π α β γ δ)
    (ℓa ℓb ℓc ℓd ℓx : ℝ) :
    expectedPairWeight π (lm1Rate π α β γ δ) ℓa ℓb ℓc ℓd ℓx (lm1Weight π) -
        8 * piR π ^ 2 * piY π ^ 2 * Real.exp (-lm1LumpedRate π α β * (ℓa + ℓb + ℓc + ℓd)) *
          (1 - Real.exp (-(2 * lm1LumpedRate π α β) * ℓx)) =
      expectedPairWeight π (lm1Rate π α β γ δ) ℓa ℓb ℓc ℓd ℓx (toACBD (lm1Weight π)) ∧
    expectedPairWeight π (lm1Rate π α β γ δ) ℓa ℓb ℓc ℓd ℓx (toACBD (lm1Weight π)) =
      expectedPairWeight π (lm1Rate π α β γ δ) ℓa ℓb ℓc ℓd ℓx (toADBC (lm1Weight π)) := by
  sorry

/-- The rate matrix of eq. S47: two independent sites, each lumped to `R`/`Y` with the rates of
eq. S36, as one chain on `RR, RY, YR, YY` (`(true, true) = RR`). -/
def coupledRate (pR pY : ℝ) : Matrix (Bool × Bool) (Bool × Bool) ℝ :=
  fun u v =>
    let r : Bool → Bool → ℝ := fun s t => if s = t then 0 else if t then pR else pY
    if u = v then -(r u.1 (!u.1) + r u.2 (!u.2))
    else if u.2 = v.2 then r u.1 v.1
    else if u.1 = v.1 then r u.2 v.2
    else 0

/-- **The alternative proof of Proposition 2 under LM1** (`eq:S48`, eq. S47-S48): the lumped pair follows the
chain of eq. S47 (`lumpedPair_eq_coupled`), and computing with it gives the same gap. -/
theorem prop2_lm1_coupled {π : Nucleotide → ℝ} {α β γ δ : ℝ} (h : IsLM1Param π α β γ δ)
    (ℓa ℓb ℓc ℓd ℓx : ℝ) :
    (∑ xa, ∑ xb, ∑ xc, ∑ xd,
        quartetPatternProb (fun u : Bool × Bool => lumpedFreq π u.1 * lumpedFreq π u.2)
          (lm1LumpedRate π α β • coupledRate (piR π) (piY π)) ℓa ℓb ℓc ℓd ℓx xa xb xc xd *
        (lmWeight id (piR π * piY π) xa xb xc xd - lmWeight id (piR π * piY π) xa xc xb xd)) =
      8 * piR π ^ 2 * piY π ^ 2 * Real.exp (-lm1LumpedRate π α β * (ℓa + ℓb + ℓc + ℓd)) *
        (1 - Real.exp (-(2 * lm1LumpedRate π α β) * ℓx)) := by
  sorry

/-- The lumped pair of LM1 is the chain of eq. S47 (`eq:S47`): the law of the classes of a pair of sites on
the quartet tree is the pattern law of the coupled chain. -/
theorem lumpedPair_eq_coupled {π : Nucleotide → ℝ} {α β γ δ : ℝ} (h : IsLM1Param π α β γ δ)
    (ℓa ℓb ℓc ℓd ℓx : ℝ) (ya yb yc yd : Bool × Bool) :
    (∑ xa ∈ univ.filter (fun x : Nucleotide × Nucleotide => (classRY x.1, classRY x.2) = ya),
      ∑ xb ∈ univ.filter (fun x : Nucleotide × Nucleotide => (classRY x.1, classRY x.2) = yb),
      ∑ xc ∈ univ.filter (fun x : Nucleotide × Nucleotide => (classRY x.1, classRY x.2) = yc),
      ∑ xd ∈ univ.filter (fun x : Nucleotide × Nucleotide => (classRY x.1, classRY x.2) = yd),
        quartetPairProb π (lm1Rate π α β γ δ) ℓa ℓb ℓc ℓd ℓx xa xb xc xd) =
      quartetPatternProb (fun u : Bool × Bool => lumpedFreq π u.1 * lumpedFreq π u.2)
        (lm1LumpedRate π α β • coupledRate (piR π) (piY π)) ℓa ℓb ℓc ℓd ℓx ya yb yc yd := by
  sorry

/-- **Proposition 2 under LM2** (`prop2`), by relabelling. -/
theorem prop2_lm2 {π : Nucleotide → ℝ} {α β γ δ : ℝ} (h : IsLM1Param (π ∘ swapGT) α β γ δ)
    (ℓa ℓb ℓc ℓd ℓx : ℝ) :
    expectedPairWeight π (lm2Rate π α β γ δ) ℓa ℓb ℓc ℓd ℓx (lm2Weight π) -
        8 * (π A + π T) ^ 2 * (π C + π G) ^ 2 *
          Real.exp (-lm1LumpedRate (π ∘ swapGT) α β * (ℓa + ℓb + ℓc + ℓd)) *
          (1 - Real.exp (-(2 * lm1LumpedRate (π ∘ swapGT) α β) * ℓx)) =
      expectedPairWeight π (lm2Rate π α β γ δ) ℓa ℓb ℓc ℓd ℓx (toACBD (lm2Weight π)) ∧
    expectedPairWeight π (lm2Rate π α β γ δ) ℓa ℓb ℓc ℓd ℓx (toACBD (lm2Weight π)) =
      expectedPairWeight π (lm2Rate π α β γ δ) ℓa ℓb ℓc ℓd ℓx (toADBC (lm2Weight π)) := by
  sorry

/-- **Proposition 2 under LM3** (`prop2`), by relabelling. -/
theorem prop2_lm3 {π : Nucleotide → ℝ} {α β γ δ : ℝ} (h : IsLM1Param (π ∘ swapGC) α β γ δ)
    (ℓa ℓb ℓc ℓd ℓx : ℝ) :
    expectedPairWeight π (lm3Rate π α β γ δ) ℓa ℓb ℓc ℓd ℓx (lm3Weight π) -
        8 * (π A + π C) ^ 2 * (π G + π T) ^ 2 *
          Real.exp (-lm1LumpedRate (π ∘ swapGC) α β * (ℓa + ℓb + ℓc + ℓd)) *
          (1 - Real.exp (-(2 * lm1LumpedRate (π ∘ swapGC) α β) * ℓx)) =
      expectedPairWeight π (lm3Rate π α β γ δ) ℓa ℓb ℓc ℓd ℓx (toACBD (lm3Weight π)) ∧
    expectedPairWeight π (lm3Rate π α β γ δ) ℓa ℓb ℓc ℓd ℓx (toACBD (lm3Weight π)) =
      expectedPairWeight π (lm3Rate π α β γ δ) ℓa ℓb ℓc ℓd ℓx (toADBC (lm3Weight π)) := by
  sorry

/-- **Proposition 2** (`prop2`, eq. S21 and the form of eq. S17), for single sites: for JC69 and
F84 with their weights, there are `α, β, γ > 0` such that on every gene tree `ab|cd` the expected
weight of `ab|cd` exceeds those of `ac|bd` and `ad|bc`, which are equal, by
`γ e^{-α(ℓa + ℓb + ℓc + ℓd)} (1 - e^{-β ℓx})`. -/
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

/-- **Proposition 2** (`prop2`, eq. S21, S17), for pairs of sites under the LM models. -/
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

/-- **Premise 2 of Theorem 1** (`thm1:premises`): the weights are bounded, `|w| ≤ 2` for every CASTER scheme with
frequencies summing to one (JC69: `1`; F84: `|φ_R φ_Y + φ_Y φ_R| ≤ 2`; LM: `|δδ' + δ'δ - 4p(δ + δ')|
≤ 2`, `p ≤ 1/4`). -/
theorem weights_bounded {π : Nucleotide → ℝ} (hπ : IsPosDistribution π) :
    (∀ xa xb xc xd, |jcWeight xa xb xc xd| ≤ 2) ∧ (∀ xa xb xc xd, |f84Weight π xa xb xc xd| ≤ 2) ∧
      (∀ xa xb xc xd, |lm1Weight π xa xb xc xd| ≤ 2) ∧
      (∀ xa xb xc xd, |lm2Weight π xa xb xc xd| ≤ 2) ∧
      (∀ xa xb xc xd, |lm3Weight π xa xb xc xd| ≤ 2) := by
  sorry

end Caster
