module

public import Caster.Hudson.PairMarginal
public import Caster.Hudson.PairsEquilibrium
public import Caster.Hudson.PairUnit.StepField

/-!
# CASTER-pair under the Hudson coalescent: the pairs and their premise 3

For a genome of pairs of sites (`supp:hudson`), the two sites of a pair sharing their substitution
process:

* `pairGenealogyLaw_eq_pairLaw`: the genealogies of the two sites of the pair `j` have the law
  `pairLaw σ (r (2 j))` of the genealogies of a genome of two sites with recombination rate
  `r (2 j)` between them (`hudson_pair_marginal`).
* `premise3_of_pairLaw`: premise 3 uniform over the pairs follows from premise 3 for
  `pairLaw σ R`, uniform in the recombination rate `R ≥ 0`.
* `caster_pair_consistent_hudson_pairLaw`: `caster_pair_consistent_hudson` with the linkage
  equilibrium of the genealogies of two pairs from `hudson_equilibrium_pairProfile`, and premise 3
  for `pairLaw σ R`, uniform in `R ≥ 0`.
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory Filter Topology Phylogenetics Wastral

namespace Caster.Hudson

variable {X : Type} [Fintype X] [DecidableEq X] {Ω' : Type*} [MeasurableSpace Ω']

/-- **The genealogies of a pair** of sites `2 j` and `2 j + 1` have the law of the genealogies of a
genome of two sites with recombination rate `r (2 j)` between them. -/
theorem pairGenealogyLaw_eq_pairLaw (σ : SpeciesTree X) {r : ℕ → ℝ} (hr : ∀ b, 0 ≤ r b)
    {k : ℕ} (j : Fin k) : pairGenealogyLaw σ r k j = pairLaw σ (r (2 * j)) := by
  have h := hudson_pair_marginal σ hr (i := pairFst j) (i' := pairSnd j)
    (Fin.mk_lt_mk.2 (Nat.lt_succ_self _))
  rw [pairGenealogyLaw]
  refine h.trans ?_
  congr 1
  simp [pairFst, pairSnd]

/-- **Premise 3 uniform over the pairs** from premise 3 for the genealogies of two sites, uniform in
their recombination rate. -/
theorem premise3_of_pairLaw {σ : SpeciesTree X} {r : ℕ → ℝ} (hr : ∀ b, 0 ≤ r b)
    {ν : Measure Ω'} {ρ : Ω' → MSCRateField X} {s : Ω' → PairScheme}
    (h : ∀ q t : QuartetTree X, Displays (unroot σ.clusters) q → t ∈ q.alternatives →
      ∃ η > 0, ∀ R : ℝ, 0 ≤ R →
        ∫ e, quartetWeight (s e.1).w t e.2 ∂(pairUnitLaw σ ν ρ s (pairLaw σ R)) + η ≤
          ∫ e, quartetWeight (s e.1).w q e.2 ∂(pairUnitLaw σ ν ρ s (pairLaw σ R)))
    (q t : QuartetTree X) (hq : Displays (unroot σ.clusters) q) (ht : t ∈ q.alternatives) :
    ∃ η > 0, ∀ (k : ℕ) (j : Fin k),
      ∫ e, quartetWeight (s e.1).w t e.2 ∂(pairUnitLaw σ ν ρ s (pairGenealogyLaw σ r k j)) + η ≤
        ∫ e, quartetWeight (s e.1).w q e.2 ∂(pairUnitLaw σ ν ρ s (pairGenealogyLaw σ r k j)) := by
  obtain ⟨η, hη, hR⟩ := h q t hq ht
  refine ⟨η, hη, fun k j => ?_⟩
  rw [pairGenealogyLaw_eq_pairLaw σ hr j]
  exact hR _ (hr _)

/-- **CASTER-pair under the Hudson coalescent** (`supp:hudson`), each pair of sites a unit of the
score, the two sites of a pair sharing their substitution process. On a binary species tree `σ`,
take a genome of `k` pairs of sites, with genealogies from the multispecies coalescent with
recombination, any rates `r (2 j) ≥ 0` inside the pairs and rates between consecutive pairs
bounded below, `r (2 j + 1) ≥ r₀ > 0`, and one parameter for each pair, shared by its two sites,
the parameters independent and identically distributed with law `ν`; the schemes are GTR models
whose weights are bounded and measurable. The genealogies of two pairs are in linkage equilibrium
(`hudson_equilibrium_pairProfile`). Assume premise 3 for a pair of sites with recombination rate
`R` between them, with a margin uniform in `R ≥ 0` (`h3`). Then the probability that the unrooted
species tree is the only binary tree that maximizes CASTER-pair's score over the `k` pairs tends to
one as `k` grows. -/
theorem caster_pair_consistent_hudson_pairLaw {σ : SpeciesTree X} (hσ : σ.IsBinary)
    {r : ℕ → ℝ} (hr : ∀ b, 0 ≤ r b) {r₀ : ℝ} (hr₀ : 0 < r₀) (hrb : ∀ j, r₀ ≤ r (2 * j + 1))
    {ν : Measure Ω'} {ρ : Ω' → MSCRateField X} {s : Ω' → PairScheme} (hρ : IsRateLaw ν ρ)
    (hg : ∀ ω, IsGTR (s ω).π (s ω).Q) (hπ : ∀ a, Measurable fun ω => (s ω).π a)
    (hQ : ∀ a b, Measurable fun ω => (s ω).Q a b)
    (hw : ∀ xa xb xc xd, Measurable fun ω => (s ω).w xa xb xc xd) {B : ℝ}
    (hB : ∀ ω xa xb xc xd, |(s ω).w xa xb xc xd| ≤ B)
    (h3 : ∀ q t : QuartetTree X, Displays (unroot σ.clusters) q → t ∈ q.alternatives →
      ∃ η > 0, ∀ R : ℝ, 0 ≤ R →
        ∫ e, quartetWeight (s e.1).w t e.2 ∂(pairUnitLaw σ ν ρ s (pairLaw σ R)) + η ≤
          ∫ e, quartetWeight (s e.1).w q e.2 ∂(pairUnitLaw σ ν ρ s (pairLaw σ R))) :
    Tendsto (fun k => hudsonPairGenomeLaw σ r ν ρ s k {g | IsUniqueMax (fun T => ∑ i : Fin k,
        quartetSupport (fun q => quartetWeight (s (g i).1).w q (g i).2) T) (unroot σ.clusters)})
      atTop (𝓝 1) :=
  caster_pair_consistent_hudson hσ hr hr₀ hrb hρ hg hπ hQ hw hB
    (hudson_equilibrium_pairProfile σ hr) (premise3_of_pairLaw hr h3)

end Caster.Hudson
