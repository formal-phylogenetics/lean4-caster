module

public import Caster.Consistency

/-!
# Several sites per gene (supplementary "Sampling multiple sites")

Zhang, Nielsen, Mirarab (2025), supplementary p. S5: "While the model assumes independent evolution
of one site (or pair) per gene, we use all sites of the aligned genomes in practice. Thus, we allow
multiple sites per genealogy ... Because the expected score of any site is higher for the species
tree compared to the alternative topologies, sampling multiple sites does not break consistency, as
long as the number of sites sampled per genealogy is not adversarially designed to overrepresent
topologies not matching the species tree."

Each gene carries a number `m` of sites, drawn from a law `lawM` on `ℕ` independently of its gene tree
and of its parameters (the number is not designed from the genealogy), with a finite mean and some
gene having a site; given the gene tree, its `m` sites evolve on it independently.

* `multiSiteGeneLaw`: the law of the data of one gene.
* `multiSiteScore`: CASTER's score summed over the genes and their sites.
* `theorem_multiSite` (`supp:multi-site`): the estimator is consistent.
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory Filter Topology Phylogenetics Wastral
open scoped Classical ENNReal

namespace Caster

variable {X : Type*} [Fintype X] [DecidableEq X]

instance : MeasurableSpace (List (X → Nucleotide)) := ⊤

/-- The law of `m` independent sites with the pattern law `p`, as a measure on lists. -/
def listMeasure (p : (X → Nucleotide) → ℝ) (m : ℕ) : Measure (List (X → Nucleotide)) :=
  ∑ x : Fin m → (X → Nucleotide), ENNReal.ofReal (∏ i, p (x i)) • Measure.dirac (List.ofFn x)

/-- **The data of one gene with several sites**: the sources and parameters `p`, the number of
sites `m` drawn from `lawM`, and `m` independent sites on the gene tree. -/
def multiSiteGeneLaw (σ : SpeciesTree X) {Ω' : Type*} [MeasurableSpace Ω'] (ν : Measure Ω')
    (ρ : Ω' → MSCRateField X) (s : Ω' → SiteScheme) (lawM : Measure ℕ) :
    Measure ((MSCSources X × Ω') × List (X → Nucleotide)) :=
  (((mscSourcesLaw X).prod ν).prod lawM).bind fun q =>
    (Measure.dirac q.1).prod
      (listMeasure (fun x => sitePatternProb (mscVariableGeneTree σ ρ q.1) (s q.1.2).π
        (s q.1.2).Q x) q.2)

/-- CASTER's score after `k` genes, summed over the sites of each gene. -/
def multiSiteScore {Ω' : Type*} (s : Ω' → SiteScheme) (k : ℕ)
    (g : ℕ → (MSCSources X × Ω') × List (X → Nucleotide)) (T : Finset (Finset X)) : ℝ :=
  ∑ i ∈ range k, ((g i).2.map fun x =>
    quartetSupport (fun q => quartetWeight (s (g i).1.2).w q x) T).sum

/-- The law of the data of one gene with several sites is a probability measure. -/
theorem isProbabilityMeasure_multiSiteGeneLaw {σ : SpeciesTree X} {Ω' : Type*}
    [MeasurableSpace Ω'] {ν : Measure Ω'} {ρ : Ω' → MSCRateField X} {s : Ω' → SiteScheme}
    (hρ : IsRateLaw ν ρ) (hs : IsSiteSchemeLaw s) {lawM : Measure ℕ} [IsProbabilityMeasure lawM] :
    IsProbabilityMeasure (multiSiteGeneLaw σ ν ρ s lawM) := by
  sorry

/-- **Several sites per gene keep consistency** (`supp:multi-site`): with a law `lawM` of the number
of sites per gene that has a finite mean and gives some gene a site, independent of the gene
trees, the probability that the species tree is the only binary tree of largest score tends to
one. -/
theorem theorem_multiSite {σ : SpeciesTree X} (hσ : σ.IsBinary) {Ω' : Type*}
    [MeasurableSpace Ω'] {ν : Measure Ω'} {ρ : Ω' → MSCRateField X} {s : Ω' → SiteScheme}
    (hρ : IsRateLaw ν ρ) (hs : IsSiteSchemeLaw s) {lawM : Measure ℕ} [IsProbabilityMeasure lawM]
    (hmean : ∑' m, lawM {m} * m < ∞) (hpos : lawM {0}ᶜ ≠ 0) :
    Tendsto (fun k => Measure.infinitePi (fun _ : ℕ => multiSiteGeneLaw σ ν ρ s lawM)
        {g | IsUniqueMax (multiSiteScore s k g) (unroot σ.clusters)}) atTop (𝓝 1) := by
  sorry

end Caster
