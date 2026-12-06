module

public import Caster.Hudson.Marginal

/-!
# Linkage equilibrium under the coalescent with recombination

Two sites `i < j` with total recombination rate `R = ∑_{i ≤ b < j} r b` between them have a joint
genealogy whose law is within `C / R` of the product of the laws of their genealogies, on every
measurable set, with `C` depending only on the species tree (`hudson_equilibrium`). The proof of
`hudson_equilibrium` is not given in this module.

## The form of the bound

The bound comes from the coupling of the two sites with two independent copies of the
coalescent. A lineage carrying both sites separates them at rate at least `R`: every breakpoint
`i ≤ b < j` lies inside the span of its material. Before it separates them it takes part in a
coalescence at a rate bounded by the number of lineages, so it takes part in an event that the
product does not have with probability of order `1 / R`. Lineages carrying one of the sites each
coalesce into a lineage carrying both at a rate bounded by the number of lineages, so the expected
number of such episodes before both sites find their most recent common ancestors is bounded in
terms of `|X|` and of the lengths of the branches of `σ`. For two lineages in one population the
correlation of the two coalescence times is of order `1 / R`, so no faster decay holds in general.

`C` depends neither on the number `k` of sites nor on the rates outside `[i, j)`: material at other
sites changes neither the coalescences of the lineages carrying `i` or `j` nor the rate at which a
lineage carrying both separates them. The hypothesis `R > 0` excludes perfectly linked sites, whose
genealogies are equal.
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory Phylogenetics Wastral

namespace Caster.Hudson

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The law of the clusters and heights of the gene tree of the multispecies coalescent on `σ`. -/
def geneLaw (σ : SpeciesTree X) :
    Measure ((Finset X × Finset (Finset X)) × (Finset X → ℝ)) :=
  (mscSourcesLaw X).map fun ω => (mscGeneTree σ ω).profile

/-- **Linkage equilibrium**: there is a constant `C`, depending only on the species tree `σ`, such
that for every genome of `k` sites with recombination rates `r b ≥ 0` and every two sites `i < j`
with total rate `R = ∑_{i ≤ b < j} r b > 0` between them, the joint law of the clusters and heights
of their genealogies is within `C / R` of the product of their laws on every measurable set. -/
theorem hudson_equilibrium (σ : SpeciesTree X) :
    ∃ C : ℝ, ∀ (k : ℕ) (r : ℕ → ℝ), (∀ b, 0 ≤ r b) → ∀ i j : Fin k, i < j →
      0 < ∑ b ∈ Finset.Ico (i : ℕ) j, r b →
      ∀ S : Set (((Finset X × Finset (Finset X)) × (Finset X → ℝ)) ×
          ((Finset X × Finset (Finset X)) × (Finset X → ℝ))), MeasurableSet S →
        |((hudsonLaw X).map fun η => ((genealogy σ r η i).profile,
            (genealogy σ r η j).profile)).real S - ((geneLaw σ).prod (geneLaw σ)).real S| ≤
          C / ∑ b ∈ Finset.Ico (i : ℕ) j, r b := by
  sorry

end Caster.Hudson
