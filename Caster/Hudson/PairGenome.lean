module

public import Caster.Hudson.Genome

/-!
# The data of a genome of pairs of sites under the coalescent with recombination

CASTER-pair takes pairs of sites as its units. A genome of `k` pairs has `2 k` sites under the
multispecies coalescent with recombination (`Caster.Hudson.Model`), the pair `j` made of the sites
`2 j` and `2 j + 1` (`pairFst`, `pairSnd`):

* the genealogies of the sites come from the sources `η ~ hudsonLaw X`, with the recombination
  rates `r b ≥ 0`: the rate `r (2 j)` inside the pair `j` is any, and the rates `r (2 j + 1)`
  between consecutive pairs are bounded below in `caster_pair_consistent_hudson`;
* each pair draws one parameter `ω'_j` (the rate field `ρ ω'_j` and the scheme `s ω'_j`), shared
  by its two sites; the parameters of the pairs are independent and identically distributed with
  law `ν`, and independent of the genealogies. A parameter fixed for the whole genome is the case
  of a Dirac law `ν`;
* given the genealogies and the parameters, the pairs are independent, and the two sites of a pair
  evolve independently, each on its own genealogy in substitution units, with the parameters of
  the pair (`pairSiteLaw`). On one genealogy for both sites this is the kernel of CASTER-pair's law
  of the data of one gene, `Caster.pairGeneLaw` (`pairSiteLaw_self`, `pairGeneLaw_map`).

The law of a pair depends on the joint law of the genealogies of its two sites, hence on the rate
inside the pair, so the pairs are not identically distributed: their laws are those of
`pairUnitLaw` on the joint laws of the profiles of the two genealogies (`pairGenealogyLaw`).

## Main definitions and results

* `pairSiteLaw`, `hudsonPairGenomeLaw`: the law of the data of a pair given its genealogies and its
  parameters; the law of the data of the `k` pairs.
* `pairUnitLaw σ ν ρ s L`: the law of the data of a pair whose genealogies have the joint law `L`
  of their profiles.
* `isProbabilityMeasure_hudsonPairGenomeLaw`: the law of the data is a probability measure.
* `hudsonPairGenomeLaw_map_eval`: the pair `j` has the law `pairUnitLaw` on the joint law of the
  profiles of the genealogies of its two sites.
* `hudsonPairGenomeLaw_pair_le`: if the profiles of the genealogies of two pairs are within `ε` of
  independence on every measurable set, so are the data of the two pairs.
* `caster_pair_consistent_hudson` (`supp:hudson`): with the rates between consecutive pairs bounded
  below, linkage equilibrium of the genealogies of two pairs at rate `C / R`, and premise 3 of
  Theorem 1 with a margin uniform over the pairs, CASTER-pair's score over the `k` pairs has the
  species tree as its only maximum with probability tending to one.

## Proofs

As for single sites (`Caster.Hudson.Genome`): the pair kernel reads only the profiles of the two
genealogies (`pairSiteLaw_eq_profilePairLaw`), measurably. By `hudson_marginal` each of the two
genealogies of a pair has the law of the gene tree of the multispecies coalescent, on which the
site pattern law is almost surely a probability law, so the pair kernel is almost surely one too.
The law of two pairs is the joint law of the profiles of their four genealogies bound with the
kernel `x ↦ ∫ profilePairLaw (x.1, ω₁') ⊗ profilePairLaw (x.2, ω₂') d(ν ⊗ ν)(ω₁', ω₂')`, and the
product of the laws of the two pairs is the product of the laws of their profiles bound with the
same kernel, which has mass at most one almost everywhere under both
(`MeasureTheory.Measure.abs_bind_real_sub_le`). The final theorem is
`consistent_of_linked_family` with `δ d = C / (r₀ d)` for `C ≥ 0`: the total rate between the
pairs `i < j` is at least the sum of the `j - i` rates between consecutive pairs from `i` to `j`.
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory Filter Topology Phylogenetics Wastral
open scoped ENNReal

namespace Caster.Hudson

variable {X : Type*} [Fintype X] [DecidableEq X] {Ω' : Type*} [MeasurableSpace Ω']

/-! ### The law of the data of a genome of pairs -/

/-- The first site `2 j` of the pair `j` of a genome of `k` pairs, among its `2 k` sites. -/
def pairFst {k : ℕ} (j : Fin k) : Fin (2 * k) := ⟨2 * j, by omega⟩

/-- The second site `2 j + 1` of the pair `j` of a genome of `k` pairs. -/
def pairSnd {k : ℕ} (j : Fin k) : Fin (2 * k) := ⟨2 * j + 1, by omega⟩

/-- **The law of the data of a pair of sites** with the genealogies `T₁` and `T₂` and the
parameters `ω'` shared by its two sites: the parameters, and the pattern of the pair, whose two
sites evolve independently, each on its own genealogy with its SU lengths for the rate field `ρ ω'`
(`Wastral.mscSuGeneTree`), from the frequencies and the rate matrix of the scheme `s ω'`. -/
def pairSiteLaw (σ : SpeciesTree X) (ρ : Ω' → MSCRateField X) (s : Ω' → PairScheme)
    (T₁ T₂ : TimedTree X) (ω' : Ω') : Measure (Ω' × (X → Nucleotide × Nucleotide)) :=
  (Measure.dirac ω').prod (patternMeasure fun x =>
    sitePatternProb (mscSuGeneTree σ (ρ ω') T₁) (s ω').π (s ω').Q (fun a => (x a).1) *
      sitePatternProb (mscSuGeneTree σ (ρ ω') T₂) (s ω').π (s ω').Q (fun a => (x a).2))

/-- **On one genealogy, the pair kernel is CASTER-pair's**: two sites evolving independently on the
same gene tree (`Caster.pairPatternProb`). -/
theorem pairSiteLaw_self (σ : SpeciesTree X) (ρ : Ω' → MSCRateField X) (s : Ω' → PairScheme)
    (T : TimedTree X) (ω' : Ω') :
    pairSiteLaw σ ρ s T T ω' = (Measure.dirac ω').prod
      (patternMeasure fun x => pairPatternProb (mscSuGeneTree σ (ρ ω') T) (s ω').π (s ω').Q x) :=
  rfl

/-- **CASTER-pair's law of the data of one gene** (`Caster.pairGeneLaw`), without its coalescent
sources, draws its pattern from `pairSiteLaw` with both sites on the gene tree of its sources. -/
theorem pairGeneLaw_map (σ : SpeciesTree X) {ν : Measure Ω'} {ρ : Ω' → MSCRateField X}
    {s : Ω' → PairScheme} (hρ : IsRateLaw ν ρ) (hπ : ∀ a, Measurable fun ω => (s ω).π a)
    (hQ : ∀ a b, Measurable fun ω => (s ω).Q a b) :
    (pairGeneLaw σ ν ρ s).map (fun e => (e.1.2, e.2)) =
      ((mscSourcesLaw X).prod ν).bind fun p =>
        pairSiteLaw σ ρ s (mscGeneTree σ p.1) (mscGeneTree σ p.1) p.2 := by
  have hK : Measurable fun p : MSCSources X × Ω' => (Measure.dirac p).prod
      (patternMeasure fun x => pairPatternProb (mscVariableGeneTree σ ρ p) (s p.2).π (s p.2).Q x) :=
    measurable_dirac_prod_sum_dirac fun x => measurable_pairPatternProb σ hρ.measurable hπ hQ x
  have hf : Measurable fun e : (MSCSources X × Ω') × (X → Nucleotide × Nucleotide) =>
      (e.1.2, e.2) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  rw [pairGeneLaw, Measure.map_bind hK.aemeasurable hf.aemeasurable]
  congr 1
  funext p
  rw [pairSiteLaw_self, Measure.dirac_prod, Measure.dirac_prod,
    Measure.map_map hf measurable_prodMk_left]
  rfl

/-- **The law of the data of a genome of `k` pairs** under the coalescent with recombination on the
species tree `σ` with the recombination rates `r` along its `2 k` sites: the sources `η` of the
genealogies, from `hudsonLaw`, and the parameters `ω'_j` of the pairs, independent and identically
distributed with law `ν`, all independent; given them, the data of the pairs are independent, the
pair `j` with the law `pairSiteLaw` on the genealogies of its sites `2 j` and `2 j + 1` and its
parameters `ω'_j`. -/
def hudsonPairGenomeLaw (σ : SpeciesTree X) (r : ℕ → ℝ) (ν : Measure Ω')
    (ρ : Ω' → MSCRateField X) (s : Ω' → PairScheme) (k : ℕ) :
    Measure (Fin k → Ω' × (X → Nucleotide × Nucleotide)) :=
  ((hudsonLaw X).prod (Measure.pi fun _ : Fin k => ν)).bind fun p =>
    Measure.pi fun j =>
      pairSiteLaw σ ρ s (genealogy σ r p.1 (pairFst j)) (genealogy σ r p.1 (pairSnd j)) (p.2 j)

/-- The clusters and heights of the genealogies of the two sites of the pair `j`. -/
def pairProfile (σ : SpeciesTree X) (r : ℕ → ℝ) {k : ℕ} (η : Finset X → ℕ → ℝ × ℝ)
    (j : Fin k) : TreeProfile X × TreeProfile X :=
  ((genealogy σ r η (pairFst j)).profile, (genealogy σ r η (pairSnd j)).profile)

/-- The joint law of the clusters and heights of the genealogies of the two sites of the pair `j`
of a genome of `k` pairs. -/
def pairGenealogyLaw (σ : SpeciesTree X) (r : ℕ → ℝ) (k : ℕ) (j : Fin k) :
    Measure (TreeProfile X × TreeProfile X) :=
  (hudsonLaw X).map fun η => pairProfile σ r η j

/-- The law of the data of a pair of sites whose genealogies have the profiles `a.1`, with the
parameters `a.2`: `pairSiteLaw` read through the profiles. -/
def profilePairLaw (σ : SpeciesTree X) (ρ : Ω' → MSCRateField X) (s : Ω' → PairScheme)
    (a : (TreeProfile X × TreeProfile X) × Ω') : Measure (Ω' × (X → Nucleotide × Nucleotide)) :=
  (Measure.dirac a.2).prod (patternMeasure fun x =>
    profilePatternProb σ ρ (fun ω => (s ω).π) (fun ω => (s ω).Q) (a.1.1, a.2) (fun b => (x b).1) *
      profilePatternProb σ ρ (fun ω => (s ω).π) (fun ω => (s ω).Q) (a.1.2, a.2)
        (fun b => (x b).2))

/-- **The law of the data of a pair** whose genealogies have the joint law `L` of their profiles:
the profiles from `L` and the parameters from `ν`, independent, and the data from
`profilePairLaw`. -/
def pairUnitLaw (σ : SpeciesTree X) (ν : Measure Ω') (ρ : Ω' → MSCRateField X)
    (s : Ω' → PairScheme) (L : Measure (TreeProfile X × TreeProfile X)) :
    Measure (Ω' × (X → Nucleotide × Nucleotide)) :=
  (L.prod ν).bind (profilePairLaw σ ρ s)

/-! ### The law of a pair from the profiles of its genealogies -/

instance isFiniteMeasure_pairSiteLaw (σ : SpeciesTree X) (ρ : Ω' → MSCRateField X)
    (s : Ω' → PairScheme) (T₁ T₂ : TimedTree X) (ω' : Ω') :
    IsFiniteMeasure (pairSiteLaw σ ρ s T₁ T₂ ω') := by
  unfold pairSiteLaw
  infer_instance

instance isFiniteMeasure_profilePairLaw (σ : SpeciesTree X) (ρ : Ω' → MSCRateField X)
    (s : Ω' → PairScheme) (a : (TreeProfile X × TreeProfile X) × Ω') :
    IsFiniteMeasure (profilePairLaw σ ρ s a) := by
  unfold profilePairLaw
  infer_instance

/-- **The law of the data of a pair reads the profiles of its genealogies only.** -/
theorem pairSiteLaw_eq_profilePairLaw (σ : SpeciesTree X) (ρ : Ω' → MSCRateField X)
    (s : Ω' → PairScheme) (T₁ T₂ : TimedTree X) (ω' : Ω') :
    pairSiteLaw σ ρ s T₁ T₂ ω' = profilePairLaw σ ρ s ((T₁.profile, T₂.profile), ω') := by
  unfold pairSiteLaw profilePairLaw
  congr 2
  funext x
  rw [profilePatternProb_profile, profilePatternProb_profile]

/-- The law of the data of a pair is a measurable function of the profiles of its genealogies and
of its parameters. -/
theorem measurable_profilePairLaw (σ : SpeciesTree X) {ν : Measure Ω'}
    {ρ : Ω' → MSCRateField X} {s : Ω' → PairScheme} (hρ : IsRateLaw ν ρ)
    (hπ : ∀ a, Measurable fun ω => (s ω).π a) (hQ : ∀ a b, Measurable fun ω => (s ω).Q a b) :
    Measurable (profilePairLaw σ ρ s) := by
  have hv := measurable_profilePatternProb σ hρ.measurable (π := fun ω => (s ω).π)
    (Q := fun ω => (s ω).Q) hπ hQ
  have h1 : Measurable fun a : (TreeProfile X × TreeProfile X) × Ω' => (a.1.1, a.2) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have h2 : Measurable fun a : (TreeProfile X × TreeProfile X) × Ω' => (a.1.2, a.2) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  exact measurable_dirac_prod_patternMeasure fun x =>
    ((hv fun b => (x b).1).comp h1).mul ((hv fun b => (x b).2).comp h2)

/-- The law of the profiles of the gene tree of the multispecies coalescent. -/
private abbrev profileLaw (σ : SpeciesTree X) : Measure (TreeProfile X) :=
  (mscSourcesLaw X).map fun ω => (mscGeneTree σ ω).profile

/-- The pattern law of a pair of sites, each on its own tree, is a probability law when the
pattern law on each tree is. -/
private theorem pairPattern_univ {f g : (X → Nucleotide) → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hf1 : ∑ x, f x = 1) (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∑ x, g x = 1) (ω' : Ω') :
    (Measure.dirac ω').prod (patternMeasure fun x : X → Nucleotide × Nucleotide =>
      f (fun b => (x b).1) * g (fun b => (x b).2)) Set.univ = 1 := by
  refine cons_dirac_prod_patternMeasure_univ (fun x => mul_nonneg (hf0 _) (hg0 _)) ?_ ω'
  refine (Fintype.sum_equiv
    (Equiv.arrowProdEquivProdArrow X (fun _ => Nucleotide) (fun _ => Nucleotide))
    (fun x => f (fun b => (x b).1) * g (fun b => (x b).2)) (fun p => f p.1 * g p.2)
    (fun x => rfl)).trans ?_
  rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum, hf1, hg1, one_mul]

/-- **The pair kernel is almost surely a probability law** under every joint law of the profiles
of the two genealogies whose two marginals are the law of the profile of the gene tree of the
multispecies coalescent, with the parameters drawn from `ν`. -/
private theorem ae_profilePairLaw_univ (σ : SpeciesTree X) {ν : Measure Ω'}
    {ρ : Ω' → MSCRateField X} {s : Ω' → PairScheme} (hρ : IsRateLaw ν ρ)
    (hg : ∀ ω, IsGTR (s ω).π (s ω).Q) (hπ : ∀ a, Measurable fun ω => (s ω).π a)
    (hQ : ∀ a b, Measurable fun ω => (s ω).Q a b) {L : Measure (TreeProfile X × TreeProfile X)}
    [SFinite L] (hL₁ : L.map Prod.fst = profileLaw σ) (hL₂ : L.map Prod.snd = profileLaw σ) :
    ∀ᵐ a ∂L.prod ν, profilePairLaw σ ρ s a Set.univ = 1 := by
  have := hρ.probability
  have h := ae_profilePatternProb σ hρ hg hπ hQ
  have hp₁ : MeasurePreserving (fun a : (TreeProfile X × TreeProfile X) × Ω' => (a.1.1, a.2))
      (L.prod ν) ((profileLaw σ).prod ν) :=
    MeasurePreserving.prod ⟨measurable_fst, hL₁⟩ (MeasurePreserving.id ν)
  have hp₂ : MeasurePreserving (fun a : (TreeProfile X × TreeProfile X) × Ω' => (a.1.2, a.2))
      (L.prod ν) ((profileLaw σ).prod ν) :=
    MeasurePreserving.prod ⟨measurable_snd, hL₂⟩ (MeasurePreserving.id ν)
  filter_upwards [hp₁.quasiMeasurePreserving.ae h, hp₂.quasiMeasurePreserving.ae h] with a h₁ h₂
  exact pairPattern_univ h₁.1 h₁.2 h₂.1 h₂.2 a.2

private theorem measurable_pairProfile (σ : SpeciesTree X) (r : ℕ → ℝ) {k : ℕ} (j : Fin k) :
    Measurable fun η : Finset X → ℕ → ℝ × ℝ => pairProfile σ r η j :=
  ((measurable_pi_apply (pairFst j)).comp (measurable_genealogy σ r)).prodMk
    ((measurable_pi_apply (pairSnd j)).comp (measurable_genealogy σ r))

/-- The two marginals of the joint law of the profiles of the genealogies of a pair are the law of
the profile of the gene tree of the multispecies coalescent (`hudson_marginal`). -/
private theorem pairGenealogyLaw_map_fst (σ : SpeciesTree X) {r : ℕ → ℝ} (hr : ∀ b, 0 ≤ r b)
    {k : ℕ} (j : Fin k) : (pairGenealogyLaw σ r k j).map Prod.fst = profileLaw σ := by
  have := cons_nonempty_of_speciesTree σ
  rw [pairGenealogyLaw, Measure.map_map measurable_fst (measurable_pairProfile σ r j)]
  exact (hudson_marginal σ hr (pairFst j)).map_eq

private theorem pairGenealogyLaw_map_snd (σ : SpeciesTree X) {r : ℕ → ℝ} (hr : ∀ b, 0 ≤ r b)
    {k : ℕ} (j : Fin k) : (pairGenealogyLaw σ r k j).map Prod.snd = profileLaw σ := by
  have := cons_nonempty_of_speciesTree σ
  rw [pairGenealogyLaw, Measure.map_map measurable_snd (measurable_pairProfile σ r j)]
  exact (hudson_marginal σ hr (pairSnd j)).map_eq

instance isProbabilityMeasure_pairGenealogyLaw (σ : SpeciesTree X) (r : ℕ → ℝ) (k : ℕ)
    (j : Fin k) : IsProbabilityMeasure (pairGenealogyLaw σ r k j) := by
  unfold pairGenealogyLaw
  infer_instance

/-- The profiles of the genealogies of the pair `j` and its parameters have the law
`pairGenealogyLaw ⊗ ν`. -/
private theorem measurePreserving_pair (σ : SpeciesTree X) (r : ℕ → ℝ) (ν : Measure Ω')
    [IsProbabilityMeasure ν] {k : ℕ} (j : Fin k) :
    MeasurePreserving
      (fun p : (Finset X → ℕ → ℝ × ℝ) × (Fin k → Ω') => (pairProfile σ r p.1 j, p.2 j))
      ((hudsonLaw X).prod (Measure.pi fun _ : Fin k => ν))
      ((pairGenealogyLaw σ r k j).prod ν) :=
  MeasurePreserving.prod ⟨measurable_pairProfile σ r j, rfl⟩
    (measurePreserving_eval (fun _ => ν) j)

/-- Almost surely, the law of the data of every pair given the genealogies and the parameters is
a probability law. -/
private theorem ae_pairSiteLaw_univ (σ : SpeciesTree X) {r : ℕ → ℝ} (hr : ∀ b, 0 ≤ r b)
    {ν : Measure Ω'} {ρ : Ω' → MSCRateField X} {s : Ω' → PairScheme} (hρ : IsRateLaw ν ρ)
    (hg : ∀ ω, IsGTR (s ω).π (s ω).Q) (hπ : ∀ a, Measurable fun ω => (s ω).π a)
    (hQ : ∀ a b, Measurable fun ω => (s ω).Q a b) (k : ℕ) :
    ∀ᵐ p ∂(hudsonLaw X).prod (Measure.pi fun _ : Fin k => ν), ∀ j,
      pairSiteLaw σ ρ s (genealogy σ r p.1 (pairFst j)) (genealogy σ r p.1 (pairSnd j)) (p.2 j)
        Set.univ = 1 := by
  have := hρ.probability
  rw [ae_all_iff]
  intro j
  filter_upwards [(measurePreserving_pair σ r ν j).quasiMeasurePreserving.ae
    (ae_profilePairLaw_univ σ hρ hg hπ hQ (pairGenealogyLaw_map_fst σ hr j)
      (pairGenealogyLaw_map_snd σ hr j))] with p hp
  rwa [pairSiteLaw_eq_profilePairLaw]

/-- The law of the data of the pairs given the genealogies and the parameters is a measurable
kernel. -/
private theorem measurable_pairGenomeKernel (σ : SpeciesTree X) (r : ℕ → ℝ) {ν : Measure Ω'}
    {ρ : Ω' → MSCRateField X} {s : Ω' → PairScheme} (hρ : IsRateLaw ν ρ)
    (hπ : ∀ a, Measurable fun ω => (s ω).π a) (hQ : ∀ a b, Measurable fun ω => (s ω).Q a b)
    (k : ℕ) :
    Measurable fun p : (Finset X → ℕ → ℝ × ℝ) × (Fin k → Ω') => Measure.pi fun j =>
      pairSiteLaw σ ρ s (genealogy σ r p.1 (pairFst j)) (genealogy σ r p.1 (pairSnd j))
        (p.2 j) := by
  simp_rw [pairSiteLaw_eq_profilePairLaw]
  exact Measurable.measure_pi fun j => (measurable_profilePairLaw σ hρ hπ hQ).comp
    (((measurable_pairProfile σ r j).comp measurable_fst).prodMk
      ((measurable_pi_apply j).comp measurable_snd))

/-- The law of a pair unit is a probability measure when the joint law of the profiles has the
law of the profile of the gene tree as its two marginals. -/
private theorem isProbabilityMeasure_pairUnitLaw (σ : SpeciesTree X) {ν : Measure Ω'}
    {ρ : Ω' → MSCRateField X} {s : Ω' → PairScheme} (hρ : IsRateLaw ν ρ)
    (hg : ∀ ω, IsGTR (s ω).π (s ω).Q) (hπ : ∀ a, Measurable fun ω => (s ω).π a)
    (hQ : ∀ a b, Measurable fun ω => (s ω).Q a b) {L : Measure (TreeProfile X × TreeProfile X)}
    [IsProbabilityMeasure L] (hL₁ : L.map Prod.fst = profileLaw σ)
    (hL₂ : L.map Prod.snd = profileLaw σ) : IsProbabilityMeasure (pairUnitLaw σ ν ρ s L) := by
  have := hρ.probability
  exact cons_isProbabilityMeasure_bind (measurable_profilePairLaw σ hρ hπ hQ)
    (ae_profilePairLaw_univ σ hρ hg hπ hQ hL₁ hL₂)

/-! ### Main results -/

/-- The law of the data of a genome of pairs is a probability measure. -/
theorem isProbabilityMeasure_hudsonPairGenomeLaw (σ : SpeciesTree X) {r : ℕ → ℝ}
    (hr : ∀ b, 0 ≤ r b) {ν : Measure Ω'} {ρ : Ω' → MSCRateField X} {s : Ω' → PairScheme}
    (hρ : IsRateLaw ν ρ) (hg : ∀ ω, IsGTR (s ω).π (s ω).Q)
    (hπ : ∀ a, Measurable fun ω => (s ω).π a) (hQ : ∀ a b, Measurable fun ω => (s ω).Q a b)
    (k : ℕ) : IsProbabilityMeasure (hudsonPairGenomeLaw σ r ν ρ s k) := by
  have := hρ.probability
  refine cons_isProbabilityMeasure_bind (measurable_pairGenomeKernel σ r hρ hπ hQ k) ?_
  filter_upwards [ae_pairSiteLaw_univ σ hr hρ hg hπ hQ k] with p hp
  rw [Measure.pi_univ]
  simp [hp]

/-- **The law of a pair**: the data of the pair `j` have the law `pairUnitLaw` on the joint law of
the profiles of the genealogies of its two sites. -/
theorem hudsonPairGenomeLaw_map_eval (σ : SpeciesTree X) {r : ℕ → ℝ} (hr : ∀ b, 0 ≤ r b)
    {ν : Measure Ω'} {ρ : Ω' → MSCRateField X} {s : Ω' → PairScheme} (hρ : IsRateLaw ν ρ)
    (hg : ∀ ω, IsGTR (s ω).π (s ω).Q) (hπ : ∀ a, Measurable fun ω => (s ω).π a)
    (hQ : ∀ a b, Measurable fun ω => (s ω).Q a b) {k : ℕ} (j : Fin k) :
    (hudsonPairGenomeLaw σ r ν ρ s k).map (fun g => g j) =
      pairUnitLaw σ ν ρ s (pairGenealogyLaw σ r k j) := by
  have := hρ.probability
  have hK := measurable_pairGenomeKernel σ r hρ hπ hQ k
  have hj := measurePreserving_pair σ r ν j
  rw [pairUnitLaw, hudsonPairGenomeLaw,
    Measure.map_bind hK.aemeasurable (measurable_pi_apply j).aemeasurable, ← hj.map_eq,
    Measure.bind_map hj.measurable.aemeasurable
      (measurable_profilePairLaw σ hρ hπ hQ).aemeasurable]
  refine Measure.bind_congr_right ?_
  filter_upwards [ae_pairSiteLaw_univ σ hr hρ hg hπ hQ k] with p hp
  have : ∀ l, IsProbabilityMeasure (pairSiteLaw σ ρ s (genealogy σ r p.1 (pairFst l))
      (genealogy σ r p.1 (pairSnd l)) (p.2 l)) := fun l => ⟨hp l⟩
  rw [(measurePreserving_eval _ j).map_eq, pairSiteLaw_eq_profilePairLaw]
  rfl

/-- **Linkage equilibrium of pairs from that of their genealogies**: if the joint law of the
profiles of the genealogies of two pairs `i ≠ j` is within `ε` of the product of their laws on
every measurable set, the joint law of the data of the two pairs is within `ε` of the product of
their laws (`hudsonPairGenomeLaw_map_eval`) on every measurable set. -/
theorem hudsonPairGenomeLaw_pair_le (σ : SpeciesTree X) {r : ℕ → ℝ} (hr : ∀ b, 0 ≤ r b)
    {ν : Measure Ω'} {ρ : Ω' → MSCRateField X} {s : Ω' → PairScheme} (hρ : IsRateLaw ν ρ)
    (hg : ∀ ω, IsGTR (s ω).π (s ω).Q) (hπ : ∀ a, Measurable fun ω => (s ω).π a)
    (hQ : ∀ a b, Measurable fun ω => (s ω).Q a b) {k : ℕ} {i j : Fin k} (hij : i ≠ j) {ε : ℝ}
    (hε : ∀ S, MeasurableSet S →
      |((hudsonLaw X).map fun η => (pairProfile σ r η i, pairProfile σ r η j)).real S -
        ((pairGenealogyLaw σ r k i).prod (pairGenealogyLaw σ r k j)).real S| ≤ ε)
    {S : Set ((Ω' × (X → Nucleotide × Nucleotide)) × (Ω' × (X → Nucleotide × Nucleotide)))}
    (hS : MeasurableSet S) :
    |((hudsonPairGenomeLaw σ r ν ρ s k).map fun g => (g i, g j)).real S -
      ((pairUnitLaw σ ν ρ s (pairGenealogyLaw σ r k i)).prod
        (pairUnitLaw σ ν ρ s (pairGenealogyLaw σ r k j))).real S| ≤ ε := by
  have := hρ.probability
  have hPPL := measurable_profilePairLaw σ hρ hπ hQ
  set PPL := profilePairLaw σ ρ s with hPPL_def
  have hpair : Measurable fun η : Finset X → ℕ → ℝ × ℝ =>
      (pairProfile σ r η i, pairProfile σ r η j) :=
    (measurable_pairProfile σ r i).prodMk (measurable_pairProfile σ r j)
  set Li := pairGenealogyLaw σ r k i with hLi
  set Lj := pairGenealogyLaw σ r k j with hLj
  set J := (hudsonLaw X).map fun η => (pairProfile σ r η i, pairProfile σ r η j) with hJ
  have : IsProbabilityMeasure J := by rw [hJ]; infer_instance
  -- The kernel of two pairs, from the profiles of their genealogies and their parameters.
  set Φ : ((TreeProfile X × TreeProfile X) × (TreeProfile X × TreeProfile X)) × (Ω' × Ω') →
      Measure ((Ω' × (X → Nucleotide × Nucleotide)) × (Ω' × (X → Nucleotide × Nucleotide))) :=
    fun z => (PPL (z.1.1, z.2.1)).prod (PPL (z.1.2, z.2.2)) with hΦ_def
  have hΦ : Measurable Φ := Measurable.measure_prod
    (hPPL.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)))
    (hPPL.comp ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)))
  set Λ : (TreeProfile X × TreeProfile X) × (TreeProfile X × TreeProfile X) →
      Measure ((Ω' × (X → Nucleotide × Nucleotide)) × (Ω' × (X → Nucleotide × Nucleotide))) :=
    fun x => (ν.prod ν).bind fun w => Φ (x, w) with hΛ_def
  have hΛ : Measurable Λ := Measurable.measurable_bind_left (f := fun x w => Φ (x, w)) hΦ
  have hΛrect : ∀ x A B, MeasurableSet A → MeasurableSet B →
      Λ x (A ×ˢ B) = (∫⁻ w, PPL (x.1, w) A ∂ν) * ∫⁻ w, PPL (x.2, w) B ∂ν := by
    intro x A B hA hB
    simp only [hΛ_def]
    rw [Measure.bind_apply (f := fun w => Φ (x, w)) (hA.prod hB)
      (hΦ.comp measurable_prodMk_left).aemeasurable]
    simp only [hΦ_def, Measure.prod_prod]
    exact lintegral_prod_mul ((Measure.measurable_coe hA).comp
      (hPPL.comp measurable_prodMk_left)).aemeasurable
      ((Measure.measurable_coe hB).comp (hPPL.comp measurable_prodMk_left)).aemeasurable
  -- The mass of the kernel of one pair, averaged over the parameters.
  set m : TreeProfile X × TreeProfile X → ℝ≥0∞ := fun P => ∫⁻ w, PPL (P, w) Set.univ ∂ν
    with hm_def
  have hm : Measurable m :=
    Measurable.lintegral_prod_right' ((Measure.measurable_coe MeasurableSet.univ).comp hPPL)
  have hmL : ∀ l : Fin k, ∀ᵐ P ∂(pairGenealogyLaw σ r k l), m P = 1 := fun l => by
    filter_upwards [Measure.ae_ae_of_ae_prod (ae_profilePairLaw_univ σ hρ hg hπ hQ
      (pairGenealogyLaw_map_fst σ hr l) (pairGenealogyLaw_map_snd σ hr l))] with P hP
    rw [← hPPL_def] at hP
    show ∫⁻ w, PPL (P, w) Set.univ ∂ν = 1
    rw [lintegral_congr_ae (g := fun _ => (1 : ℝ≥0∞)) hP, lintegral_const, measure_univ, one_mul]
  have hΛuniv : ∀ x, Λ x Set.univ = m x.1 * m x.2 := fun x => by
    rw [← Set.univ_prod_univ, hΛrect x _ _ MeasurableSet.univ MeasurableSet.univ]
  have hset : MeasurableSet
      {x : (TreeProfile X × TreeProfile X) × (TreeProfile X × TreeProfile X) |
        m x.1 = 1 ∧ m x.2 = 1} :=
    (measurableSet_eq_fun (hm.comp measurable_fst) measurable_const).inter
      (measurableSet_eq_fun (hm.comp measurable_snd) measurable_const)
  have hΛJ : ∀ᵐ x ∂J, Λ x Set.univ ≤ 1 := by
    have h : ∀ᵐ x ∂J, m x.1 = 1 ∧ m x.2 = 1 := by
      rw [hJ]
      refine (ae_map_iff hpair.aemeasurable hset).2 ?_
      have hi : MeasurePreserving (fun η => pairProfile σ r η i) (hudsonLaw X) Li :=
        ⟨measurable_pairProfile σ r i, rfl⟩
      have hj : MeasurePreserving (fun η => pairProfile σ r η j) (hudsonLaw X) Lj :=
        ⟨measurable_pairProfile σ r j, rfl⟩
      filter_upwards [hi.quasiMeasurePreserving.ae (hmL i),
        hj.quasiMeasurePreserving.ae (hmL j)] with η h1 h2
      exact ⟨h1, h2⟩
    filter_upwards [h] with x hx
    rw [hΛuniv, hx.1, hx.2, one_mul]
  have hΛG : ∀ᵐ x ∂Li.prod Lj, Λ x Set.univ ≤ 1 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hmL i),
      Measure.quasiMeasurePreserving_snd.ae (hmL j)] with x h1 h2
    rw [hΛuniv, h1, h2, one_mul]
  -- The law of the data of the two pairs.
  have hK := measurable_pairGenomeKernel σ r hρ hπ hQ k
  have hq : Measurable fun p : (Finset X → ℕ → ℝ × ℝ) × (Fin k → Ω') =>
      ((pairProfile σ r p.1 i, pairProfile σ r p.1 j), (p.2 i, p.2 j)) :=
    (hpair.comp measurable_fst).prodMk
      (((measurable_pi_apply i).comp measurable_snd).prodMk
        ((measurable_pi_apply j).comp measurable_snd))
  have hbase : ((hudsonLaw X).prod (Measure.pi fun _ : Fin k => ν)).map
      (fun p : (Finset X → ℕ → ℝ × ℝ) × (Fin k → Ω') =>
        ((pairProfile σ r p.1 i, pairProfile σ r p.1 j), (p.2 i, p.2 j))) =
      J.prod (ν.prod ν) := by
    rw [← Measure.pi_map_pair (μ := fun _ : Fin k => ν) hij, hJ,
      Measure.map_prod_map _ _ hpair
        ((measurable_pi_apply i).prodMk (measurable_pi_apply j))]
    rfl
  have hdata : (hudsonPairGenomeLaw σ r ν ρ s k).map (fun g => (g i, g j)) = J.bind Λ := by
    rw [hudsonPairGenomeLaw, Measure.map_bind hK.aemeasurable
      ((measurable_pi_apply i).prodMk (measurable_pi_apply j)).aemeasurable]
    rw [hΛ_def, ← Measure.prod_bind J (ν.prod ν) hΦ, ← hbase,
      Measure.bind_map hq.aemeasurable hΦ.aemeasurable]
    refine Measure.bind_congr_right ?_
    filter_upwards [ae_pairSiteLaw_univ σ hr hρ hg hπ hQ k] with p hp
    have : ∀ l, IsProbabilityMeasure (pairSiteLaw σ ρ s (genealogy σ r p.1 (pairFst l))
        (genealogy σ r p.1 (pairSnd l)) (p.2 l)) := fun l => ⟨hp l⟩
    rw [Measure.pi_map_pair hij, pairSiteLaw_eq_profilePairLaw, pairSiteLaw_eq_profilePairLaw]
    rfl
  -- The product of the laws of the two pairs.
  have := isProbabilityMeasure_pairUnitLaw σ hρ hg hπ hQ (ν := ν) (pairGenealogyLaw_map_fst σ hr i)
    (pairGenealogyLaw_map_snd σ hr i)
  have := isProbabilityMeasure_pairUnitLaw σ hρ hg hπ hQ (ν := ν) (pairGenealogyLaw_map_fst σ hr j)
    (pairGenealogyLaw_map_snd σ hr j)
  have hMA : ∀ (L : Measure (TreeProfile X × TreeProfile X)) [SFinite L] (A), MeasurableSet A →
      pairUnitLaw σ ν ρ s L A = ∫⁻ P, ∫⁻ w, PPL (P, w) A ∂ν ∂L := fun L _ A hA => by
    rw [pairUnitLaw, Measure.bind_apply hA hPPL.aemeasurable,
      lintegral_prod (fun a => PPL a A) ((Measure.measurable_coe hA).comp hPPL).aemeasurable]
  have hprod : (pairUnitLaw σ ν ρ s Li).prod (pairUnitLaw σ ν ρ s Lj) = (Li.prod Lj).bind Λ := by
    refine Measure.prod_eq fun A B hA hB => ?_
    rw [Measure.bind_apply (hA.prod hB) hΛ.aemeasurable, hMA Li A hA, hMA Lj B hB]
    simp_rw [hΛrect _ A B hA hB]
    exact lintegral_prod_mul
      (Measurable.lintegral_prod_right' ((Measure.measurable_coe hA).comp hPPL)).aemeasurable
      (Measurable.lintegral_prod_right' ((Measure.measurable_coe hB).comp hPPL)).aemeasurable
  rw [hdata, hprod]
  exact Measure.abs_bind_real_sub_le hε hΛ hΛJ hΛG hS

/-- **CASTER-pair under the Hudson coalescent** (`supp:hudson`), each pair of sites a unit of the
score. On a binary species tree `σ`, take a genome of `k` pairs of sites, with genealogies from the
multispecies coalescent with recombination, any rates `r (2 j) ≥ 0` inside the pairs and rates
between consecutive pairs bounded below, `r (2 j + 1) ≥ r₀ > 0`, and with one parameter for each
pair, shared by its two sites, the parameters independent and identically distributed with a law
`ν` (a single parameter fixed for the whole genome is the case of a Dirac law `ν`); the schemes are
GTR models whose weights are bounded and measurable. Assume:

* `hequil`, linkage equilibrium of the genealogies of two pairs: the profiles of the genealogies of
  the pairs `i < j` are within `C / R` of independence on every measurable set, `R` the total rate
  between the sites `2 i + 1` and `2 j`;
* `hpremise3`, premise 3 of Theorem 1 with a margin uniform over the pairs: under the law of each
  pair, each quartet tree displayed by the unrooted species tree has a larger expected weight than
  each of its alternatives, by a margin `η > 0` that does not depend on the pair.

Then the probability that the unrooted species tree is the only binary tree that maximizes
CASTER-pair's score over the `k` pairs tends to one as `k` grows. -/
theorem caster_pair_consistent_hudson {σ : SpeciesTree X} (hσ : σ.IsBinary) {r : ℕ → ℝ}
    (hr : ∀ b, 0 ≤ r b) {r₀ : ℝ} (hr₀ : 0 < r₀) (hrb : ∀ j, r₀ ≤ r (2 * j + 1))
    {ν : Measure Ω'} {ρ : Ω' → MSCRateField X} {s : Ω' → PairScheme} (hρ : IsRateLaw ν ρ)
    (hg : ∀ ω, IsGTR (s ω).π (s ω).Q) (hπ : ∀ a, Measurable fun ω => (s ω).π a)
    (hQ : ∀ a b, Measurable fun ω => (s ω).Q a b)
    (hw : ∀ xa xb xc xd, Measurable fun ω => (s ω).w xa xb xc xd) {B : ℝ}
    (hB : ∀ ω xa xb xc xd, |(s ω).w xa xb xc xd| ≤ B)
    (hequil : ∃ C : ℝ, ∀ (k : ℕ) (i j : Fin k), i < j →
      0 < ∑ b ∈ Finset.Ico (2 * (i : ℕ) + 1) (2 * j), r b → ∀ S, MeasurableSet S →
        |((hudsonLaw X).map fun η => (pairProfile σ r η i, pairProfile σ r η j)).real S -
          ((pairGenealogyLaw σ r k i).prod (pairGenealogyLaw σ r k j)).real S| ≤
          C / ∑ b ∈ Finset.Ico (2 * (i : ℕ) + 1) (2 * j), r b)
    (hpremise3 : ∀ q t : QuartetTree X, Displays (unroot σ.clusters) q → t ∈ q.alternatives →
      ∃ η > 0, ∀ (k : ℕ) (j : Fin k),
        ∫ e, quartetWeight (s e.1).w t e.2 ∂(pairUnitLaw σ ν ρ s (pairGenealogyLaw σ r k j)) + η ≤
          ∫ e, quartetWeight (s e.1).w q e.2 ∂(pairUnitLaw σ ν ρ s (pairGenealogyLaw σ r k j))) :
    Tendsto (fun k => hudsonPairGenomeLaw σ r ν ρ s k {g | IsUniqueMax (fun T => ∑ i : Fin k,
        quartetSupport (fun q => quartetWeight (s (g i).1).w q (g i).2) T) (unroot σ.clusters)})
      atTop (𝓝 1) := by
  have := hρ.probability
  obtain ⟨C, hC⟩ := hequil
  set μ : ∀ k : ℕ, Fin k → Measure (Ω' × (X → Nucleotide × Nucleotide)) :=
    fun k j => pairUnitLaw σ ν ρ s (pairGenealogyLaw σ r k j) with hμ_def
  have hμ : ∀ k (j : Fin k), IsProbabilityMeasure (μ k j) := fun k j =>
    isProbabilityMeasure_pairUnitLaw σ hρ hg hπ hQ (pairGenealogyLaw_map_fst σ hr j)
      (pairGenealogyLaw_map_snd σ hr j)
  set C' : ℝ := max C 0 with hC'
  set δ : ℕ → ℝ := fun d => C' / (r₀ * d) with hδ
  -- The data of two pairs `i < j` are within `δ (j - i)` of independence.
  have hlt : ∀ (k : ℕ) (i j : Fin k), i < j → ∀ S, MeasurableSet S →
      |((hudsonPairGenomeLaw σ r ν ρ s k).map fun g => (g i, g j)).real S -
        ((μ k i).prod (μ k j)).real S| ≤ δ (Nat.dist i j) := by
    intro k i j hij S hS
    have hij' : (i : ℕ) < j := hij
    have hR : r₀ * ((j : ℕ) - (i : ℕ) : ℕ) ≤ ∑ b ∈ Finset.Ico (2 * (i : ℕ) + 1) (2 * j), r b := by
      have h1 := Finset.card_nsmul_le_sum (Finset.Ico (i : ℕ) j) (fun m => r (2 * m + 1)) r₀
        fun m _ => hrb m
      rw [Nat.card_Ico, nsmul_eq_mul, mul_comm] at h1
      refine h1.trans ?_
      have h2 := Finset.sum_le_sum_of_subset_of_nonneg (f := r)
        (s := (Finset.Ico (i : ℕ) j).image fun m => 2 * m + 1)
        (t := Finset.Ico (2 * (i : ℕ) + 1) (2 * j)) (fun b hb => by
          obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hb
          rw [Finset.mem_Ico] at hm ⊢
          omega) fun b _ _ => hr b
      rwa [Finset.sum_image fun a _ b _ h => by omega] at h2
    have hpos : 0 < r₀ * ((j : ℕ) - (i : ℕ) : ℕ) :=
      mul_pos hr₀ (Nat.cast_pos.2 (Nat.sub_pos_of_lt hij'))
    refine (hudsonPairGenomeLaw_pair_le σ hr hρ hg hπ hQ hij.ne
      (hC k i j hij (hpos.trans_le hR)) hS).trans ?_
    rw [hδ, Nat.dist_eq_sub_of_le hij'.le]
    calc C / ∑ b ∈ Finset.Ico (2 * (i : ℕ) + 1) (2 * j), r b ≤
          C' / ∑ b ∈ Finset.Ico (2 * (i : ℕ) + 1) (2 * j), r b :=
          div_le_div_of_nonneg_right (le_max_left C 0) (hpos.trans_le hR).le
      _ ≤ C' / (r₀ * ((j : ℕ) - (i : ℕ) : ℕ)) :=
          div_le_div_of_nonneg_left (le_max_right C 0) hpos hR
  have hG : IsLinkedFamily μ (fun k => hudsonPairGenomeLaw σ r ν ρ s k) δ := by
    refine ⟨fun k => isProbabilityMeasure_hudsonPairGenomeLaw σ hr hρ hg hπ hQ k,
      fun k j => hudsonPairGenomeLaw_map_eval σ hr hρ hg hπ hQ j,
      fun k i j hij S hS => ?_, ?_⟩
    · rcases lt_or_gt_of_ne hij with h | h
      · exact hlt k i j h S hS
      · have := hμ k i
        have := hμ k j
        have hm : Measurable fun g : Fin k → Ω' × (X → Nucleotide × Nucleotide) => (g j, g i) :=
          (measurable_pi_apply j).prodMk (measurable_pi_apply i)
        have h1 : (hudsonPairGenomeLaw σ r ν ρ s k).map (fun g => (g i, g j)) =
            ((hudsonPairGenomeLaw σ r ν ρ s k).map fun g => (g j, g i)).map Prod.swap := by
          rw [Measure.map_map measurable_swap hm]
          rfl
        rw [h1, ← Measure.prod_swap (μ := μ k j) (ν := μ k i),
          Measure.map_apply measurable_swap hS, Measure.map_apply measurable_swap hS,
          Nat.dist_comm]
        exact hlt k j i h _ (measurable_swap hS)
    · exact tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.const_mul_atTop hr₀)
  set F : QuartetTree X → Ω' × (X → Nucleotide × Nucleotide) → ℝ :=
    fun q e => quartetWeight (s e.1).w q e.2 with hF
  have hFm : ∀ q, Measurable (F q) := fun q =>
    measurable_from_prod_countable_left fun m => measurable_quartetWeight_param hw q m
  have hFB : ∀ q e, |F q e| ≤ Fintype.card (X × X × X × X) * max B 0 := fun q e =>
    abs_quartetWeight_le (le_max_right B 0)
      (fun xa xb xc xd => (hB _ xa xb xc xd).trans (le_max_left B 0)) q _
  exact consistent_of_linked_family hσ hFm hFB hpremise3 hG

end Caster.Hudson
