module

public import Caster.Consistency
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# The model in absolute time (supplementary "Models and notations")

Zhang, Nielsen, Mirarab (2025), supplementary p. S2-S3. Each branch `e` of the species tree has a
population size `N_e(t)` and, for each gene, a substitution rate `μ_e(t)` at each time `t` (in
generations, say) between the dates of its ends. Each pair of lineages in the population coalesces
at rate `1 / N_e(t)`, and a site evolves along a gene lineage with the rate matrix `μ_e(t) Q`.

The formalization works in coalescent units (CU): the CU time `u(t) = ∫_{τ_v}^t 1/N_e` from the bottom
of the branch, its length `∫_{τ_v}^{τ_u} 1/N_e`, and the rate field `ρ(u) = μ_e(t(u)) N_e(t(u))` in
substitutions per CU, `t(u)` the inverse of `u`. This file proves that the two descriptions agree.

* `cuTime N τ t`, `rateField N μ τ`: the change of clock.
* `su_length_eq`: the substitution length of a lineage between two times is the
  integral of `μ` in absolute time and the integral of `ρ` in CU time: the gene tree's edges get the
  same lengths in both descriptions.
* `transition_eq`: along such a lineage the transition matrix of the site is
  `exp ((∫ μ) • Q)`, the forward equation of the rate `μ(t) Q`.
* `pair_survival`: in the CU description a pair of lineages coalesces after an
  exponential time of rate one, so that in absolute time it has not coalesced by `t` with
  probability `exp (-∫_{τ_v}^t 1/N_e)`: the coalescent at rate `1/N_e(t)`.
-/

@[expose] public noncomputable section

open MeasureTheory Set intervalIntegral ProbabilityTheory

namespace Caster

/-- The CU time at absolute time `t` on a branch whose bottom is at `τ`: `∫_τ^t 1/N`. -/
def cuTime (N : ℝ → ℝ) (τ t : ℝ) : ℝ := ∫ s in τ..t, 1 / N s

/-- The absolute time at CU time `u` (the inverse of `cuTime`, for a positive continuous `N`). -/
def absTime (N : ℝ → ℝ) (τ u : ℝ) : ℝ := sInf {t | τ ≤ t ∧ u ≤ cuTime N τ t}

/-- The rate field in substitutions per CU: `ρ(u) = μ(t(u)) N(t(u))`. -/
def rateField (N μ : ℝ → ℝ) (τ : ℝ) (u : ℝ) : ℝ := μ (absTime N τ u) * N (absTime N τ u)

/-- **Substitution lengths agree**: for a positive continuous population size `N` and
a continuous rate `μ`, the substitution length `∫_{t₁}^{t₂} μ` of a lineage between the absolute
times `t₁ ≤ t₂` (above the bottom `τ`) is the integral of the rate field between their CU times. -/
theorem su_length_eq {N μ : ℝ → ℝ} (hN : ∀ t, 0 < N t) (hNc : Continuous N) (hμ : Continuous μ)
    {τ t₁ t₂ : ℝ} (h₁ : τ ≤ t₁) (h₁₂ : t₁ ≤ t₂) :
    ∫ t in t₁..t₂, μ t = ∫ u in cuTime N τ t₁..cuTime N τ t₂, rateField N μ τ u := by
  sorry

/-- **The site along a lineage**: with the rate matrix `μ(t) Q`, the transition
matrix over `[t₁, t₂]` is `exp ((∫_{t₁}^{t₂} μ) • Q)`; with `su_length_eq`, the same as in the CU
description. -/
theorem transition_eq {Q : Matrix Phylogenetics.Nucleotide Phylogenetics.Nucleotide ℝ}
    {μ : ℝ → ℝ} (hμ : Continuous μ) {P : ℝ → Matrix Phylogenetics.Nucleotide
      Phylogenetics.Nucleotide ℝ} (h0 : P 0 = 1) (hP : ∀ t, HasDerivAt P (μ t • (P t * Q)) t)
    (t : ℝ) : P t = Phylogenetics.transition Q (∫ s in (0 : ℝ)..t, μ s) :=
  Phylogenetics.transition_of_rate hμ h0 hP t

/-- **The coalescent at rate `1/N_e(t)`**: a pair of lineages entering a population
at its bottom `τ` coalesces in CU after an exponential time `E` of rate one; the absolute time of
the coalescence exceeds `t` exactly when `E > ∫_τ^t 1/N`, which has probability
`exp (-∫_τ^t 1/N)`. -/
theorem pair_survival {N : ℝ → ℝ} (hN : ∀ t, 0 < N t) (hNc : Continuous N) {τ t : ℝ}
    (ht : τ ≤ t) :
    (expMeasure 1 {E | cuTime N τ t < E}).toReal = Real.exp (-cuTime N τ t) := by
  sorry

end Caster
