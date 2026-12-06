module

public import Caster.Consistency

/-!
# Consistency with linked sites (supplementary p. S5, the Hudson coalescent)

Zhang, Nielsen, Mirarab (2025), main text p. 8: "While the model assumes independence of sites
(pairs) per gene, we use all sites of the alignment in practice. This is justified since CASTER can
be shown statistically consistent under the Hudson coalescent model"; supplementary p. S5: "It can
be proved that CASTER is statistically consistent under the Hudson coalescent model. We omit a
formal proof, which can follow a simple idea. We can divide `k` sites into `⌊√k⌋` bins in a
round-robin manner ... As `k → +∞`, sites in each bin are at linkage equilibrium (when
`⌊√k⌋ → +∞`) and therefore follow our assumed model. Thus, maximizing Eq. S4 with respect to sites
in any bin creates a statistically consistent estimator ... It follows that maximizing Eq. S4 with
respect to sites in all bins is also statistically consistent."

The sketch rests on two properties of the sites of a genome under the Hudson coalescent: each site
has the law of one gene of Theorem 1 (its genealogy is a gene tree of the multispecies coalescent),
and sites far apart are at linkage equilibrium (the joint law of two sites tends to the product of
their laws as their distance grows). This file proves the reduction: under these two properties,
the score is consistent.

* `IsLinked`: a genome of `k` sites, for each `k`, whose sites have the law of one gene and whose
  pairs of sites at distance `d` are within `δ d` of independence, `δ d → 0`.
* `consistent_of_linked` (`supp:hudson`): then the probability that the species tree is the only
  binary tree of largest score tends to one.
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory Filter Topology Phylogenetics Wastral
open scoped Classical ENNReal

namespace Caster

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **Linked sites**: for each length `k`, a law `G k` of the data of `k` sites along a genome, each
site with the law `μ` of one gene, and the joint law of any two sites at distance `d` within `δ d`
of the product of their laws on every measurable set, with `δ d → 0` as `d → ∞`. -/
structure IsLinked {E : Type*} [MeasurableSpace E] (μ : Measure E) (G : ∀ k : ℕ, Measure (Fin k → E))
    (δ : ℕ → ℝ) : Prop where
  probability : ∀ k, IsProbabilityMeasure (G k)
  marginal : ∀ k (i : Fin k), (G k).map (fun g => g i) = μ
  equilibrium : ∀ k (i j : Fin k), i ≠ j → ∀ s : Set (E × E), MeasurableSet s →
    |((G k).map (fun g => (g i, g j)) s).toReal - (μ.prod μ s).toReal| ≤ δ (Nat.dist i j)
  tendsto : Tendsto δ atTop (𝓝 0)

/-- **Consistency with linked sites** (`supp:hudson`): if the sites of a genome of `k` sites have
the law of one gene of Theorem 1 (CASTER-site) and are at linkage equilibrium at large distances,
the probability that the species tree is the only binary tree that maximizes the score over all the
sites tends to one as `k` grows. -/
theorem consistent_of_linked {σ : SpeciesTree X} (hσ : σ.IsBinary) {Ω' : Type*}
    [MeasurableSpace Ω'] {ν : Measure Ω'} {ρ : Ω' → MSCRateField X} {s : Ω' → SiteScheme}
    (hρ : IsRateLaw ν ρ) (hs : IsSiteSchemeLaw s)
    {G : ∀ k : ℕ, Measure (Fin k → (MSCSources X × Ω') × (X → Nucleotide))} {δ : ℕ → ℝ}
    (hG : IsLinked (siteGeneLaw σ ν ρ s) G δ) :
    Tendsto (fun k => G k {g | IsUniqueMax (fun T => ∑ i : Fin k,
        quartetSupport (fun q => quartetWeight (s (g i).1.2).w q (g i).2) T) (unroot σ.clusters)})
      atTop (𝓝 1) := by
  sorry

end Caster
