module

public import Caster.Prop2
public import Caster.ConsistencyAux
public import Wastral.Length.MSCTimes.VariableLaw
public import Mathlib.Probability.ProductMeasure
public import Caster.External.Astral.Quartet

/-!
# Proposition 1 and Theorem 1: statistical consistency

Zhang, Nielsen, Mirarab (2025), supplementary "Proof of Theorem 1": Proposition 1 (eq. S16),
Theorem 1 and its proof (premises 1-3, eq. S14-S15), and Remark 2.

**The model** ("Models and notations", supplementary p. S2-S3). The species tree is a binary
`Phylogenetics.SpeciesTree X`, with its branch lengths in coalescent units (CU). The gene tree of a
gene is drawn from the multispecies coalescent with coalescence times of lean4-wastral
(`Wastral.mscGeneTree`, its sources drawn from `Wastral.mscSourcesLaw`). The substitution rates of
the gene, which may vary across genes, across the branches of the species tree and along each
branch, form a rate field `ρ` (`Wastral.MSCRateField`: substitutions per CU on the branch above each
species node, at each height); the length of each edge of the gene tree in substitution units (SU)
is the integral of the rate along its lineage (`Wastral.mscSuGeneTree`). A site then evolves on the
gene tree from the equilibrium frequencies `π` of the gene with its rate matrix `Q`
(`sitePatternProb`); under CASTER-pair, two sites evolve independently on the same gene tree.
The paper's population sizes `N_e(t)` and rates `μ_e(t)` in absolute time enter only through the CU
lengths `∫ 1/N_e` and the SU lengths `∫ μ_e`, which is how they enter here.

**The data.** Gene `i` carries its parameters (the scheme: `π`, `Q` and the weights, which depend
on `π`; and the rate field) and its pattern; the genes are independent and identically
distributed, their parameters drawn from a law `ν` (Remark 2). CASTER's score of a candidate tree is
the sum, over the genes and over its quartet trees, of the weights (Eq. 1).

* `sitePatternProb`, `pairPatternProb`: the pattern law on a gene tree with SU lengths.
* `SiteScheme`, `PairScheme`, `SiteScheme.IsCaster`, `PairScheme.IsCaster`.
* `IsRateLaw`, `IsSiteSchemeLaw`, `IsPairSchemeLaw`: the conditions of Remark 2 on the law of the
  parameters of a gene.
* `prop1_site`, `prop1_pair` (`prop1`): on a four-taxon species tree with topology `ab|cd` (the
  caterpillar or the balanced tree of `Wastral.QuartetSpeciesTree`, the two cases of the proof),
  for every gene, the expected weight of `ab|cd` is larger than those of `ac|bd` and `ad|bc`, which
  are equal.
* `theorem1_site`, `theorem1_pair` (`thm1`): with independent, identically distributed genes,
  the probability that the unrooted species tree is the only binary tree of largest score tends
  to one as the number of genes grows.
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory Filter Topology Phylogenetics
  Phylogenetics.Nucleotide Wastral
open scoped Classical ENNReal

namespace Phylogenetics.Nucleotide

instance : MeasurableSpace Nucleotide := ⊤

instance : MeasurableSingletonClass Nucleotide := ⟨fun _ => trivial⟩

end Phylogenetics.Nucleotide

namespace Caster

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### Patterns on a gene tree -/

/-- The law of the site pattern on a gene tree with its SU lengths: the site starts at the root
from `π` and evolves with the rate matrix `Q` along each edge (supplementary p. S3). -/
def sitePatternProb (G : GeneTreeData X) (π : Nucleotide → ℝ) (Q : Matrix Nucleotide Nucleotide ℝ)
    (x : X → Nucleotide) : ℝ :=
  treePatternProb G.tree.clusters G.len π Q x

/-- The law of a pair of sites evolving independently on the gene tree (CASTER-pair). -/
def pairPatternProb (G : GeneTreeData X) (π : Nucleotide → ℝ) (Q : Matrix Nucleotide Nucleotide ℝ)
    (x : X → Nucleotide × Nucleotide) : ℝ :=
  treePairProb G.tree.clusters G.len π Q x

/-! ### Schemes -/

/-- The model of one gene for single sites, with its weights. -/
structure SiteScheme where
  /-- The equilibrium frequencies. -/
  π : Nucleotide → ℝ
  /-- The rate matrix. -/
  Q : Matrix Nucleotide Nucleotide ℝ
  /-- The weights for the topology `ab|cd`. -/
  w : Nucleotide → Nucleotide → Nucleotide → Nucleotide → ℝ

/-- The model of one gene for pairs of sites, with its weights. -/
structure PairScheme where
  /-- The equilibrium frequencies. -/
  π : Nucleotide → ℝ
  /-- The rate matrix. -/
  Q : Matrix Nucleotide Nucleotide ℝ
  /-- The weights for the topology `ab|cd`. -/
  w : Nucleotide × Nucleotide → Nucleotide × Nucleotide → Nucleotide × Nucleotide →
    Nucleotide × Nucleotide → ℝ

/-- **CASTER-site's schemes**: JC69 with the weights of Fig. 1C, or F84 with positive
frequencies, `κ ≥ 0`, and the weights of eq. S31. -/
def SiteScheme.IsCaster (s : SiteScheme) : Prop :=
  (s.π = uniformFreq ∧ s.Q = jc69Rate ∧ s.w = jcWeight) ∨
    ∃ κ, 0 ≤ κ ∧ IsPosDistribution s.π ∧ s.Q = f84Rate s.π κ ∧ s.w = f84Weight s.π

/-- **CASTER-pair's schemes**: LM1, LM2 or LM3 with admissible parameters and the weights of
fig. S2. -/
def PairScheme.IsCaster (s : PairScheme) : Prop :=
  ∃ α β γ δ,
    (IsLM1Param s.π α β γ δ ∧ s.Q = lm1Rate s.π α β γ δ ∧ s.w = lm1Weight s.π) ∨
    (IsLM1Param (s.π ∘ swapGT) α β γ δ ∧ s.Q = lm2Rate s.π α β γ δ ∧ s.w = lm2Weight s.π) ∨
    (IsLM1Param (s.π ∘ swapGC) α β γ δ ∧ s.Q = lm3Rate s.π α β γ δ ∧ s.w = lm3Weight s.π)

/-- A rate field of a gene on a four-taxon species tree that the theory allows (Remark 2): positive
rates, locally integrable along each branch. -/
structure IsQuartetRate (ρ : RateField) : Prop where
  pos : ∀ D h, 0 < ρ D h
  intervalIntegrable : ∀ D a b, IntervalIntegrable (ρ D) volume a b

/-! ### Proposition 1 -/

/-- The expected weight of the topology with weights `w` (for `ab|cd`, read at the leaves
`0, 1, 2, 3`) for a site on the gene tree `G`. -/
def siteGivenTree (G : GeneTreeData (Fin 4)) (s : SiteScheme)
    (w : Nucleotide → Nucleotide → Nucleotide → Nucleotide → ℝ) : ℝ :=
  ∑ x : Fin 4 → Nucleotide, sitePatternProb G s.π s.Q x * w (x 0) (x 1) (x 2) (x 3)

/-- The expected weight of the topology with weights `w` for a pair of sites on the gene tree
`G`. -/
def pairGivenTree (G : GeneTreeData (Fin 4)) (s : PairScheme)
    (w : Nucleotide × Nucleotide → Nucleotide × Nucleotide → Nucleotide × Nucleotide →
      Nucleotide × Nucleotide → ℝ) : ℝ :=
  ∑ x : Fin 4 → Nucleotide × Nucleotide, pairPatternProb G s.π s.Q x * w (x 0) (x 1) (x 2) (x 3)

/-- **Deep coalescence** on the four-taxon species tree `S`: no coalescence happens before the
lineages of a cherry of `S` leave its internal branch. For the caterpillar `(((a, b), c), d)`, `a` and
`b` do not coalesce in the branch above their parent (below the height `f`); for the balanced tree,
neither `a, b` nor `c, d` coalesce below the root. -/
def IsDeep (S : QuartetSpeciesTree) (T : TimedTree (Fin 4)) : Prop :=
  match S with
  | .caterpillar f .. => ¬ ({0, 1} ∈ T.tree.clusters ∧ T.height {0, 1} < f)
  | .balanced x₀ .. => ∀ C ∈ T.tree.clusters, 2 ≤ C.card → x₀ ≤ T.height C

/-- **Deep coalescence, main text p. 8** (`main:no-ils-same`): "Without deep
coalescence, the gene tree topology matches `S` and site patterns have a higher expected weight for
`S` than the alternatives. With deep coalescence, the expected scores of all three topologies are
the same." The first part almost surely: without deep coalescence the gene tree has the topology
`ab|cd`; the second as expectations over the event of deep coalescence. -/
theorem deep_coalescence_site {S : QuartetSpeciesTree} (hS : S.IsValid) (hf : 0 < S.f)
    {s : SiteScheme} (hs : s.IsCaster) {ρ : RateField} (hρ : IsQuartetRate ρ) :
    (∀ᵐ ω ∂sourcesLaw, ¬ IsDeep S (S.geneTree ω) →
      ({0, 1} : Finset (Fin 4)) ∈ unroot (S.geneTree ω).tree.clusters) ∧
    (∫ ω in {ω | IsDeep S (S.geneTree ω)},
        siteGivenTree (S.suGeneTree ρ (S.geneTree ω)) s s.w ∂sourcesLaw =
      ∫ ω in {ω | IsDeep S (S.geneTree ω)},
        siteGivenTree (S.suGeneTree ρ (S.geneTree ω)) s (toACBD s.w) ∂sourcesLaw) ∧
    (∫ ω in {ω | IsDeep S (S.geneTree ω)},
        siteGivenTree (S.suGeneTree ρ (S.geneTree ω)) s (toACBD s.w) ∂sourcesLaw =
      ∫ ω in {ω | IsDeep S (S.geneTree ω)},
        siteGivenTree (S.suGeneTree ρ (S.geneTree ω)) s (toADBC s.w) ∂sourcesLaw) := by
  sorry

/-- The same for pairs of sites (`main:no-ils-same`). -/
theorem deep_coalescence_pair {S : QuartetSpeciesTree} (hS : S.IsValid) (hf : 0 < S.f)
    {s : PairScheme} (hs : s.IsCaster) {ρ : RateField} (hρ : IsQuartetRate ρ) :
    (∫ ω in {ω | IsDeep S (S.geneTree ω)},
        pairGivenTree (S.suGeneTree ρ (S.geneTree ω)) s s.w ∂sourcesLaw =
      ∫ ω in {ω | IsDeep S (S.geneTree ω)},
        pairGivenTree (S.suGeneTree ρ (S.geneTree ω)) s (toACBD s.w) ∂sourcesLaw) ∧
    (∫ ω in {ω | IsDeep S (S.geneTree ω)},
        pairGivenTree (S.suGeneTree ρ (S.geneTree ω)) s (toACBD s.w) ∂sourcesLaw =
      ∫ ω in {ω | IsDeep S (S.geneTree ω)},
        pairGivenTree (S.suGeneTree ρ (S.geneTree ω)) s (toADBC s.w) ∂sourcesLaw) := by
  sorry

/-- **The species quartet is the most likely gene quartet** (`main:msc-quartet`, main text p. 2):
"for any four species (a quartet), the most likely gene tree is the species tree under the
multi-species coalescent". From lean4-astral (`External.Astral.quartet_prob_lt`). -/
theorem main_msc_quartet {σ : SpeciesTree X} (hσ : σ.IsBinary) {s r : QuartetTree X}
    (hs : Displays (unroot σ.clusters) s) (hr : r ∈ s.alternatives) :
    displayCF (σ.rootedDist id) unroot r < displayCF (σ.rootedDist id) unroot s :=
  External.Astral.quartet_prob_lt hσ hs hr

/-- **Proposition 1** (`prop1`, eq. S16), for single sites. On the four-taxon species tree `S`
with topology `ab|cd` (`a, b, c, d = 0, 1, 2, 3`; the caterpillar `(((a, b), c), d)` or the balanced
tree `((a, b), (c, d))`, which are the two cases of the proof up to relabelling) with a positive
internal branch, for a gene with a CASTER-site scheme and an admissible rate field, the expected
weight of `ab|cd` is larger than that of `ac|bd`, which equals that of `ad|bc`. -/
theorem prop1_site {S : QuartetSpeciesTree} (hS : S.IsValid) (hf : 0 < S.f) {s : SiteScheme}
    (hs : s.IsCaster) {ρ : RateField} (hρ : IsQuartetRate ρ) :
    ∫ ω, siteGivenTree (S.suGeneTree ρ (S.geneTree ω)) s (toACBD s.w) ∂sourcesLaw <
        ∫ ω, siteGivenTree (S.suGeneTree ρ (S.geneTree ω)) s s.w ∂sourcesLaw ∧
      ∫ ω, siteGivenTree (S.suGeneTree ρ (S.geneTree ω)) s (toACBD s.w) ∂sourcesLaw =
        ∫ ω, siteGivenTree (S.suGeneTree ρ (S.geneTree ω)) s (toADBC s.w) ∂sourcesLaw := by
  sorry

/-- **Proposition 1** (`prop1`, eq. S16), for pairs of sites under the LM models. -/
theorem prop1_pair {S : QuartetSpeciesTree} (hS : S.IsValid) (hf : 0 < S.f) {s : PairScheme}
    (hs : s.IsCaster) {ρ : RateField} (hρ : IsQuartetRate ρ) :
    ∫ ω, pairGivenTree (S.suGeneTree ρ (S.geneTree ω)) s (toACBD s.w) ∂sourcesLaw <
        ∫ ω, pairGivenTree (S.suGeneTree ρ (S.geneTree ω)) s s.w ∂sourcesLaw ∧
      ∫ ω, pairGivenTree (S.suGeneTree ρ (S.geneTree ω)) s (toACBD s.w) ∂sourcesLaw =
        ∫ ω, pairGivenTree (S.suGeneTree ρ (S.geneTree ω)) s (toADBC s.w) ∂sourcesLaw := by
  sorry

/-! ### Theorem 1 -/

/-- **The conditions of Remark 2** on the rates of a gene: under the law `ν` of the parameters,
each rate is positive (Remark 2 (2)) and locally integrable along each branch (which Remark 2 (1),
uniform boundedness, gives), and the rate field depends measurably on the draw. -/
structure IsRateLaw {Ω' : Type*} [MeasurableSpace Ω'] (ν : Measure Ω') (ρ : Ω' → MSCRateField X) :
    Prop where
  probability : IsProbabilityMeasure ν
  measurable : ∀ D, Measurable fun p : Ω' × ℝ => ρ p.1 D p.2
  pos : ∀ ω D h, 0 < ρ ω D h
  intervalIntegrable : ∀ ω D a b, IntervalIntegrable (ρ ω D) volume a b

/-- **The conditions of Remark 2** on the scheme of a gene, for CASTER-site: each is a
CASTER-site scheme (Remark 2 (3)), depending measurably on the draw. -/
structure IsSiteSchemeLaw {Ω' : Type*} [MeasurableSpace Ω'] (s : Ω' → SiteScheme) : Prop where
  caster : ∀ ω, (s ω).IsCaster
  measurable_π : ∀ x, Measurable fun ω => (s ω).π x
  measurable_Q : ∀ x y, Measurable fun ω => (s ω).Q x y
  measurable_w : ∀ xa xb xc xd, Measurable fun ω => (s ω).w xa xb xc xd

/-- The same for CASTER-pair. -/
structure IsPairSchemeLaw {Ω' : Type*} [MeasurableSpace Ω'] (s : Ω' → PairScheme) : Prop where
  caster : ∀ ω, (s ω).IsCaster
  measurable_π : ∀ x, Measurable fun ω => (s ω).π x
  measurable_Q : ∀ x y, Measurable fun ω => (s ω).Q x y
  measurable_w : ∀ xa xb xc xd, Measurable fun ω => (s ω).w xa xb xc xd

/-- The law of the pattern of one gene, given its probabilities, as a measure. -/
def patternMeasure {α : Type*} [Fintype α] [MeasurableSpace α] (p : α → ℝ) : Measure α :=
  ∑ x, ENNReal.ofReal (p x) • Measure.dirac x

/-- **The law of the data of one gene** for CASTER-site: its sources and parameters `p`, drawn
from `mscSourcesLaw X ⊗ ν`, and the site pattern on its gene tree. -/
def siteGeneLaw (σ : SpeciesTree X) {Ω' : Type*} [MeasurableSpace Ω'] (ν : Measure Ω')
    (ρ : Ω' → MSCRateField X) (s : Ω' → SiteScheme) :
    Measure ((MSCSources X × Ω') × (X → Nucleotide)) :=
  ((mscSourcesLaw X).prod ν).bind fun p =>
    (Measure.dirac p).prod
      (patternMeasure fun x => sitePatternProb (mscVariableGeneTree σ ρ p) (s p.2).π (s p.2).Q x)

/-- The law of the data of one gene for CASTER-pair. -/
def pairGeneLaw (σ : SpeciesTree X) {Ω' : Type*} [MeasurableSpace Ω'] (ν : Measure Ω')
    (ρ : Ω' → MSCRateField X) (s : Ω' → PairScheme) :
    Measure ((MSCSources X × Ω') × (X → Nucleotide × Nucleotide)) :=
  ((mscSourcesLaw X).prod ν).bind fun p =>
    (Measure.dirac p).prod
      (patternMeasure fun x => pairPatternProb (mscVariableGeneTree σ ρ p) (s p.2).π (s p.2).Q x)

/-- The law of the data of one gene is a probability measure (so that the limits of Theorem 1 are
about genuine product laws). -/
theorem isProbabilityMeasure_siteGeneLaw {σ : SpeciesTree X} {Ω' : Type*} [MeasurableSpace Ω']
    {ν : Measure Ω'} {ρ : Ω' → MSCRateField X} {s : Ω' → SiteScheme} (hρ : IsRateLaw ν ρ)
    (hs : IsSiteSchemeLaw s) : IsProbabilityMeasure (siteGeneLaw σ ν ρ s) := by
  sorry

/-- The same for CASTER-pair. -/
theorem isProbabilityMeasure_pairGeneLaw {σ : SpeciesTree X} {Ω' : Type*} [MeasurableSpace Ω']
    {ν : Measure Ω'} {ρ : Ω' → MSCRateField X} {s : Ω' → PairScheme} (hρ : IsRateLaw ν ρ)
    (hs : IsPairSchemeLaw s) : IsProbabilityMeasure (pairGeneLaw σ ν ρ s) := by
  sorry

/-- **Premise 3 of Theorem 1 on `n` taxa** (`thm1:premises`), for CASTER-site: for every gene, the
expected weight of a quartet tree displayed by the unrooted species tree is larger than that of
each of its alternatives. The quartet species tree that `σ` induces on its four species, with the
induced rate field and the site law summed over the other species, is Proposition 1's. -/
theorem premise3_site {σ : SpeciesTree X} (hσ : σ.IsBinary) {Ω' : Type*} [MeasurableSpace Ω']
    {ν : Measure Ω'} {ρ : Ω' → MSCRateField X} {s : Ω' → SiteScheme}
    (hρ : IsRateLaw ν ρ) (hs : IsSiteSchemeLaw s) {q : QuartetTree X}
    (hq : Displays (unroot σ.clusters) q) {r : QuartetTree X} (hr : r ∈ q.alternatives) :
    ∫ g, quartetWeight (s g.1.2).w r g.2 ∂(siteGeneLaw σ ν ρ s) <
      ∫ g, quartetWeight (s g.1.2).w q g.2 ∂(siteGeneLaw σ ν ρ s) := by
  sorry

/-- **Premise 3 of Theorem 1 on `n` taxa** (`thm1:premises`), for CASTER-pair. -/
theorem premise3_pair {σ : SpeciesTree X} (hσ : σ.IsBinary) {Ω' : Type*} [MeasurableSpace Ω']
    {ν : Measure Ω'} {ρ : Ω' → MSCRateField X} {s : Ω' → PairScheme}
    (hρ : IsRateLaw ν ρ) (hs : IsPairSchemeLaw s) {q : QuartetTree X}
    (hq : Displays (unroot σ.clusters) q) {r : QuartetTree X} (hr : r ∈ q.alternatives) :
    ∫ g, quartetWeight (s g.1.2).w r g.2 ∂(pairGeneLaw σ ν ρ s) <
      ∫ g, quartetWeight (s g.1.2).w q g.2 ∂(pairGeneLaw σ ν ρ s) := by
  sorry

/-- **CASTER's score** (Eq. 1, eq. S4) of the candidate tree `T` after the first `k` genes of the
data `g`: each gene contributes the weights of its scheme on its pattern, summed over the quartet
trees of `T`. -/
def siteScore {Ω' : Type*} (s : Ω' → SiteScheme) (k : ℕ)
    (g : ℕ → (MSCSources X × Ω') × (X → Nucleotide)) (T : Finset (Finset X)) : ℝ :=
  ∑ i ∈ range k, quartetSupport (fun q => quartetWeight (s (g i).1.2).w q (g i).2) T

/-- CASTER-pair's score. -/
def pairScore {Ω' : Type*} (s : Ω' → PairScheme) (k : ℕ)
    (g : ℕ → (MSCSources X × Ω') × (X → Nucleotide × Nucleotide)) (T : Finset (Finset X)) : ℝ :=
  ∑ i ∈ range k, quartetSupport (fun q => quartetWeight (s (g i).1.2).w q (g i).2) T

/-- The species tree `S` is the only binary tree of largest score. -/
def IsUniqueMax (score : Finset (Finset X) → ℝ) (S : Finset (Finset X)) : Prop :=
  ∀ T, IsBinaryTree T → T ≠ S → score T < score S

/-- **Theorem 1** (`thm1`), for CASTER-site. On a binary species tree `σ`, with the genes
independent and identically distributed (their gene trees from the multispecies coalescent, their
parameters from a law `ν` satisfying Remark 2, one site per gene), the probability that the
unrooted species tree is the only binary tree that maximizes CASTER's score tends to one as the
number of genes grows: maximizing `W(S, M)` is a statistically consistent estimator of the
topology of the species tree. -/
theorem theorem1_site {σ : SpeciesTree X} (hσ : σ.IsBinary) {Ω' : Type*} [MeasurableSpace Ω']
    {ν : Measure Ω'} {ρ : Ω' → MSCRateField X} {s : Ω' → SiteScheme}
    (hρ : IsRateLaw ν ρ) (hs : IsSiteSchemeLaw s) :
    Tendsto (fun k => Measure.infinitePi (fun _ : ℕ => siteGeneLaw σ ν ρ s)
        {g | IsUniqueMax (siteScore s k g) (unroot σ.clusters)}) atTop (𝓝 1) := by
  sorry

/-- **Theorem 1** (`thm1`), for CASTER-pair under the LM models. -/
theorem theorem1_pair {σ : SpeciesTree X} (hσ : σ.IsBinary) {Ω' : Type*} [MeasurableSpace Ω']
    {ν : Measure Ω'} {ρ : Ω' → MSCRateField X} {s : Ω' → PairScheme}
    (hρ : IsRateLaw ν ρ) (hs : IsPairSchemeLaw s) :
    Tendsto (fun k => Measure.infinitePi (fun _ : ℕ => pairGeneLaw σ ν ρ s)
        {g | IsUniqueMax (pairScore s k g) (unroot σ.clusters)}) atTop (𝓝 1) := by
  sorry

/-- CASTER-pair with the three LM weights summed, under F81 or K81 (which are in all three LM
models), the combination that CASTER-pair uses for pairs of sites with fewer than four distinct
letters (main text p. 8, supplementary p. S11-S12). -/
def PairScheme.IsSummed (s : PairScheme) : Prop :=
  (IsF81 s.π s.Q ∨ (s.π = uniformFreq ∧ IsK81 s.Q)) ∧
    s.w = fun xa xb xc xd => lm1Weight s.π xa xb xc xd + lm2Weight s.π xa xb xc xd +
      lm3Weight s.π xa xb xc xd

/-- The scheme laws for the summed weights. -/
structure IsSummedSchemeLaw {Ω' : Type*} [MeasurableSpace Ω'] (s : Ω' → PairScheme) : Prop where
  summed : ∀ ω, (s ω).IsSummed
  measurable_π : ∀ x, Measurable fun ω => (s ω).π x
  measurable_Q : ∀ x y, Measurable fun ω => (s ω).Q x y
  measurable_w : ∀ xa xb xc xd, Measurable fun ω => (s ω).w xa xb xc xd

/-- **CASTER-pair with the summed weights under F81 and K81** (`main:pair-sum`): "With additional
counters, CASTER-pair is still statistically consistent under simpler models such as F81 and K81"
(supplementary p. S12), for the weights `LM1 + LM2 + LM3` on every pair of sites. CASTER-pair
switches between the weights of LM1 alone (pairs with four distinct letters) and the sum by the
letters of the whole columns; with more than four species that switch makes the expected weights
of the two alternative topologies of a quartet differ on one gene tree, so that Proposition 2 and
the proof of Theorem 1 do not apply to it. -/
theorem theorem1_pair_sum {σ : SpeciesTree X} (hσ : σ.IsBinary) {Ω' : Type*} [MeasurableSpace Ω']
    {ν : Measure Ω'} {ρ : Ω' → MSCRateField X} {s : Ω' → PairScheme}
    (hρ : IsRateLaw ν ρ) (hs : IsSummedSchemeLaw s) :
    Tendsto (fun k => Measure.infinitePi (fun _ : ℕ => pairGeneLaw σ ν ρ s)
        {g | IsUniqueMax (pairScore s k g) (unroot σ.clusters)}) atTop (𝓝 1) := by
  sorry

end Caster
