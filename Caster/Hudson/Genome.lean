module

public import Caster.Hudson.Marginal
public import Caster.Linkage

/-!
# The data of a genome under the coalescent with recombination

The data of a genome of `k` sites under the multispecies coalescent with recombination
(`Caster.Hudson.Model`), for CASTER-site, where each site is a unit:

* the genealogies of the sites come from the sources `η ~ hudsonLaw X`, with the recombination
  rates `r b ≥ 0` (`genealogy σ r η j`);
* the parameters `ω'_j` of the sites (the rate field `ρ ω'_j` and the scheme `s ω'_j`) are
  independent and identically distributed with law `ν`, and independent of the genealogies. A
  parameter fixed for the whole genome is the case of a Dirac law `ν`;
* given the genealogies and the parameters, the sites are independent, and the pattern of the site
  `j` has the site pattern law on its genealogy in substitution units, with the rate field
  `ρ ω'_j` and the frequencies and the rate matrix of the scheme `s ω'_j`.

The law of the data of a site given its genealogy `T` and its parameters `ω'` (`siteLaw`) is the
kernel of `Caster.siteGeneLaw`, the law of the data of one gene of Theorem 1, read through the
genealogy: `siteGeneLaw` applies it to the gene tree `mscGeneTree σ ω` of the coalescent sources
`ω` of the gene. `hudsonGenomeLaw_map_eval` confirms it: each site of the genome has the law of the
parameters and the pattern of one gene of Theorem 1.

## Main definitions and results

* `siteLaw σ ρ s T ω'`: the law of the parameters and the pattern of a site with genealogy `T` and
  parameters `ω'`.
* `hudsonGenomeLaw σ r ν ρ s k`: the law of the parameters and the patterns of the `k` sites.
* `isProbabilityMeasure_hudsonGenomeLaw`: it is a probability measure.
* `hudsonGenomeLaw_map_eval` (`supp:hudson`): each site has the law of the parameters and the
  pattern of one gene of Theorem 1.
* `hudsonGenomeLaw_pair_le`: if the clusters and heights of the genealogies of two sites are within
  `ε` of independence on every measurable set, so are the data of the two sites.
* `siteLaw_eq_profileSiteLaw`, `measurable_profileSiteLaw`: `siteLaw` reads only the clusters and
  heights of the genealogy (`Phylogenetics.TimedTree.profile`), measurably.

## Proofs

The site pattern law on a timed tree reads only its clusters and the heights of its clusters, so
`siteLaw` is a measurable kernel of the profile of the genealogy and of the parameters
(`profileSiteLaw`). Under the law of one gene of Theorem 1 that kernel is almost surely a
probability law, since the gene tree is almost surely a binary tree with nonnegative lengths; by
`hudson_marginal` the same holds for each site of the genome. The law of one site is then the law
of the profile of the gene tree and of the parameters bound with the kernel. The law of two sites is
the joint law of the profiles of their genealogies bound with the kernel
`x ↦ ∫ profileSiteLaw (x.1, ω₁') ⊗ profileSiteLaw (x.2, ω₂') d(ν ⊗ ν)(ω₁', ω₂')`, and the product
of the laws of the two sites is the product of the laws of the profiles bound with the same kernel.
A kernel of mass at most one sends two laws within `ε` of each other on every measurable set to two
laws within `ε` of each other: the integrals of a measurable function with values in `[0, 1]` under
two such laws differ by at most `ε` (`abs_integral_sub_le_of_abs_measureReal_sub_le`).
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory Phylogenetics Wastral
open scoped ENNReal

namespace Caster.Hudson

variable {X : Type*} [Fintype X] [DecidableEq X] {Ω' : Type*} [MeasurableSpace Ω']

/-! ### The law of the data of a genome -/

/-- **The law of the data of a site** with the genealogy `T` and the parameters `ω'`: the
parameters, and the pattern drawn from the site pattern law on `T` with its SU lengths for the rate
field `ρ ω'` (`Wastral.mscSuGeneTree`), from the frequencies and the rate matrix of the scheme
`s ω'`. This is the kernel of `Caster.siteGeneLaw` read through the gene tree: given the coalescent
sources `ω` and the parameters `ω'` of a gene, `siteGeneLaw` draws its data from
`siteLaw σ ρ s (mscGeneTree σ ω) ω'`, with the sources `ω` kept. -/
def siteLaw (σ : SpeciesTree X) (ρ : Ω' → MSCRateField X) (s : Ω' → SiteScheme) (T : TimedTree X)
    (ω' : Ω') : Measure (Ω' × (X → Nucleotide)) :=
  (Measure.dirac ω').prod
    (patternMeasure fun x => sitePatternProb (mscSuGeneTree σ (ρ ω') T) (s ω').π (s ω').Q x)

/-- **The law of the data of a genome of `k` sites** under the coalescent with recombination on
the species tree `σ` with the recombination rates `r`: the sources `η` of the genealogies, from
`hudsonLaw`, and the parameters `ω'_j` of the sites, independent and identically distributed with
law `ν`, all independent; given them, the parameters and the patterns of the sites are independent,
the site `j` with the law `siteLaw` on its genealogy `genealogy σ r η j` and its parameters
`ω'_j`. -/
def hudsonGenomeLaw (σ : SpeciesTree X) (r : ℕ → ℝ) (ν : Measure Ω') (ρ : Ω' → MSCRateField X)
    (s : Ω' → SiteScheme) (k : ℕ) : Measure (Fin k → Ω' × (X → Nucleotide)) :=
  ((hudsonLaw X).prod (Measure.pi fun _ : Fin k => ν)).bind fun p =>
    Measure.pi fun j => siteLaw σ ρ s (genealogy σ r p.1 j) (p.2 j)

/-! ### The law of a site from the profile of its genealogy -/

/-- The clusters and heights of a timed tree (`Phylogenetics.TimedTree.profile`): its taxa and its
clusters, and the height of each cluster. -/
abbrev TreeProfile (X : Type*) : Type _ := (Finset X × Finset (Finset X)) × (Finset X → ℝ)

/-- The SU length of the edge above the cluster `C` of a timed tree with the profile `P`, for the
rate field `ρ` (`Wastral.mscSuLength`): the integral of the rate along its lineage, from the height
of `C` to that of its parent. -/
def profileSuLength (σ : SpeciesTree X) (ρ : MSCRateField X) (P : TreeProfile X) (C : Finset X) :
    ℝ :=
  ∫ h in P.2 C..TimedTree.parentHeightOf P.1 P.2 C, ρ (mscBranchAt σ C h) h

/-- The site pattern law on a timed tree with the profile `a.1`, with its SU lengths for the rate
field `ρ a.2`, from the frequencies `π a.2` and the rate matrix `Q a.2`. -/
def profilePatternProb (σ : SpeciesTree X) (ρ : Ω' → MSCRateField X) (π : Ω' → Nucleotide → ℝ)
    (Q : Ω' → Matrix Nucleotide Nucleotide ℝ) (a : TreeProfile X × Ω') (x : X → Nucleotide) : ℝ :=
  treePatternProb a.1.1.2 (profileSuLength σ (ρ a.2) a.1) (π a.2) (Q a.2) x

/-- The law of the data of a site whose genealogy has the profile `a.1`, with the parameters
`a.2`: `siteLaw` read through the profile (`siteLaw_eq_profileSiteLaw`). -/
def profileSiteLaw (σ : SpeciesTree X) (ρ : Ω' → MSCRateField X) (s : Ω' → SiteScheme)
    (a : TreeProfile X × Ω') : Measure (Ω' × (X → Nucleotide)) :=
  (Measure.dirac a.2).prod
    (patternMeasure (profilePatternProb σ ρ (fun ω => (s ω).π) (fun ω => (s ω).Q) a))

instance _root_.Caster.isFiniteMeasure_patternMeasure {α : Type*} [Fintype α] [MeasurableSpace α]
    (p : α → ℝ) : IsFiniteMeasure (patternMeasure p) :=
  isFiniteMeasure_sum_dirac p

instance isFiniteMeasure_siteLaw (σ : SpeciesTree X) (ρ : Ω' → MSCRateField X)
    (s : Ω' → SiteScheme) (T : TimedTree X) (ω' : Ω') : IsFiniteMeasure (siteLaw σ ρ s T ω') := by
  unfold siteLaw
  infer_instance

instance isFiniteMeasure_profileSiteLaw (σ : SpeciesTree X) (ρ : Ω' → MSCRateField X)
    (s : Ω' → SiteScheme) (a : TreeProfile X × Ω') : IsFiniteMeasure (profileSiteLaw σ ρ s a) := by
  unfold profileSiteLaw
  infer_instance

/-- The pattern law on a tree reads the lengths of the edges above its clusters only. -/
theorem treePatternProb_congr_len {α : Type*} [Fintype α] [DecidableEq α]
    {H : Finset (Finset X)} {len len' : Finset X → ℝ} (h : ∀ C ∈ H, len C = len' C)
    (π : α → ℝ) (Q : Matrix α α ℝ) (x : X → α) :
    treePatternProb H len π Q x = treePatternProb H len' π Q x := by
  have h' : ∀ A : H, len A.1 = len' A.1 := fun A => h A.1 A.2
  simp only [treePatternProb, h']

omit [Fintype X] in
/-- The height of the parent of a cluster, read from the profile. -/
theorem parentHeightOf_profile (T : TimedTree X) (C : Finset X) :
    TimedTree.parentHeightOf T.profile.1 T.profile.2 C = T.parentHeight C := by
  unfold TimedTree.parentHeightOf TimedTree.parentHeight
  congr 1
  refine Set.image_congr fun D hD => ?_
  simp only [TimedTree.profile, TimedTree.shape, Set.mem_ofPred_eq] at hD ⊢
  simp only [hD.1, ↓reduceIte]

omit [MeasurableSpace Ω'] in
/-- **The site pattern law on a timed tree reads its profile only.** -/
theorem profilePatternProb_profile (σ : SpeciesTree X) (ρ : Ω' → MSCRateField X)
    (π : Ω' → Nucleotide → ℝ) (Q : Ω' → Matrix Nucleotide Nucleotide ℝ) (T : TimedTree X)
    (ω' : Ω') (x : X → Nucleotide) :
    profilePatternProb σ ρ π Q (T.profile, ω') x =
      sitePatternProb (mscSuGeneTree σ (ρ ω') T) (π ω') (Q ω') x := by
  unfold profilePatternProb sitePatternProb
  refine treePatternProb_congr_len (fun C hC => ?_) _ _ x
  change profileSuLength σ (ρ ω') T.profile C = mscSuLength σ (ρ ω') T C
  unfold mscSuLength profileSuLength
  rw [parentHeightOf_profile]
  congr 1
  simp only [TimedTree.profile, show C ∈ T.tree.clusters from hC, ↓reduceIte]

/-- **The law of the data of a site reads the profile of its genealogy only.** -/
theorem siteLaw_eq_profileSiteLaw (σ : SpeciesTree X) (ρ : Ω' → MSCRateField X)
    (s : Ω' → SiteScheme) (T : TimedTree X) (ω' : Ω') :
    siteLaw σ ρ s T ω' = profileSiteLaw σ ρ s (T.profile, ω') := by
  unfold siteLaw profileSiteLaw
  congr 2
  funext x
  exact (profilePatternProb_profile σ ρ (fun ω => (s ω).π) (fun ω => (s ω).Q) T ω' x).symm

/-- The site pattern law is a measurable function of the profile of the tree and of the
parameters. -/
theorem measurable_profilePatternProb (σ : SpeciesTree X) {ρ : Ω' → MSCRateField X}
    (hρ : ∀ D, Measurable fun p : Ω' × ℝ => ρ p.1 D p.2) {π : Ω' → Nucleotide → ℝ}
    (hπ : ∀ a, Measurable fun ω => π ω a) {Q : Ω' → Matrix Nucleotide Nucleotide ℝ}
    (hQ : ∀ a b, Measurable fun ω => Q ω a b) (x : X → Nucleotide) :
    Measurable fun a => profilePatternProb σ ρ π Q a x := by
  refine measurable_of_countable_fibers (N := fun a : TreeProfile X × Ω' => a.1.1)
    (g := fun sh a => treePatternProb sh.2 (profileSuLength σ (ρ a.2) (sh, a.1.2)) (π a.2)
      (Q a.2) x)
    (fun sh => measurable_fst.fst (measurableSet_singleton sh)) fun sh => ?_
  refine measurable_treePatternProb sh.2 (fun C => ?_) (fun a => (hπ a).comp measurable_snd)
    (fun a b => (hQ a b).comp measurable_snd) x
  exact (measurable_intervalIntegral_prod (g := fun ω' h => ρ ω' (mscBranchAt σ C h) h)
    (measurable_pi_apply C) (TimedTree.measurable_parentHeightOf sh C)
    (measurable_rate_mscBranchAt σ C hρ)).comp
      (measurable_snd.comp measurable_fst |>.prodMk measurable_snd)

/-- The law of the parameters and of a pattern with a measurable law is a measurable kernel. -/
theorem measurable_dirac_prod_patternMeasure {A α : Type*} [MeasurableSpace A] [Fintype α]
    [MeasurableSpace α] {P : A × Ω' → α → ℝ} (hP : ∀ x, Measurable fun a => P a x) :
    Measurable fun a : A × Ω' => (Measure.dirac a.2).prod (patternMeasure (P a)) := by
  have hf : Measurable fun e : (A × Ω') × α => (e.1.2, e.2) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have h : (fun a : A × Ω' => (Measure.dirac a.2).prod (patternMeasure (P a))) =
      fun a => ((Measure.dirac a).prod (patternMeasure (P a))).map fun e => (e.1.2, e.2) := by
    funext a
    rw [Measure.dirac_prod, Measure.dirac_prod, Measure.map_map hf measurable_prodMk_left]
    rfl
  rw [h]
  exact (Measure.measurable_map _ hf).comp (measurable_dirac_prod_sum_dirac hP)

/-- The law of the data of a site is a measurable function of the profile of its genealogy and of
its parameters. -/
theorem measurable_profileSiteLaw (σ : SpeciesTree X) {ν : Measure Ω'}
    {ρ : Ω' → MSCRateField X} {s : Ω' → SiteScheme} (hρ : IsRateLaw ν ρ)
    (hs : IsSiteSchemeLaw s) : Measurable (profileSiteLaw σ ρ s) :=
  measurable_dirac_prod_patternMeasure
    (measurable_profilePatternProb σ hρ.measurable hs.measurable_π hs.measurable_Q)

/-- The clusters and heights of the gene tree of the multispecies coalescent are a measurable
function of the sources. -/
theorem measurable_profile_mscGeneTree (σ : SpeciesTree X) :
    Measurable fun ω : MSCSources X => (mscGeneTree σ ω).profile :=
  (goodTree_mscGeneTree σ).measurable_comp (fun s hv => (s, fun C => if C ∈ s.2 then hv C else 0))
    fun s => measurable_const.prodMk (measurable_pi_iff.2 fun C => by
      split_ifs
      · exact measurable_pi_apply C
      · exact measurable_const)

/-- The law of the clusters and heights of the gene tree of the multispecies coalescent. -/
private abbrev profileLaw (σ : SpeciesTree X) : Measure (TreeProfile X) :=
  (mscSourcesLaw X).map fun ω => (mscGeneTree σ ω).profile

private theorem profileLaw_prod (σ : SpeciesTree X) (ν : Measure Ω') [SFinite ν] :
    (profileLaw σ).prod ν =
      ((mscSourcesLaw X).prod ν).map fun p => ((mscGeneTree σ p.1).profile, p.2) := by
  have h := Measure.map_prod_map (mscSourcesLaw X) ν (measurable_profile_mscGeneTree σ)
    measurable_id
  rw [Measure.map_id] at h
  exact h

/-- **The pattern law is almost surely a probability law** on the profile of the gene tree of the
multispecies coalescent, for a GTR model and a positive rate field drawn from `ν`: the gene tree is
almost surely a binary tree with nonnegative SU lengths. -/
theorem ae_profilePatternProb (σ : SpeciesTree X) {ν : Measure Ω'} {ρ : Ω' → MSCRateField X}
    (hρ : IsRateLaw ν ρ) {π : Ω' → Nucleotide → ℝ} {Q : Ω' → Matrix Nucleotide Nucleotide ℝ}
    (hg : ∀ ω, IsGTR (π ω) (Q ω)) (hπ : ∀ a, Measurable fun ω => π ω a)
    (hQ : ∀ a b, Measurable fun ω => Q ω a b) :
    ∀ᵐ a ∂((mscSourcesLaw X).map fun ω => (mscGeneTree σ ω).profile).prod ν,
      (∀ x, 0 ≤ profilePatternProb σ ρ π Q a x) ∧ ∑ x, profilePatternProb σ ρ π Q a x = 1 := by
  have := hρ.probability
  have := cons_nonempty_of_speciesTree σ
  have hm : Measurable fun p : MSCSources X × Ω' => ((mscGeneTree σ p.1).profile, p.2) :=
    ((measurable_profile_mscGeneTree σ).comp measurable_fst).prodMk measurable_snd
  have hv := measurable_profilePatternProb σ hρ.measurable hπ hQ
  have hset : MeasurableSet
      {a | (∀ x, 0 ≤ profilePatternProb σ ρ π Q a x) ∧ ∑ x, profilePatternProb σ ρ π Q a x = 1} :=
    measurableSet_setOfPred.2 ((Measurable.forall fun x =>
      measurableSet_setOfPred.1 (measurableSet_le measurable_const (hv x))).and
        (measurableSet_setOfPred.1 (measurableSet_eq_fun (Finset.measurable_sum _ fun x _ => hv x)
          measurable_const)))
  rw [show ((mscSourcesLaw X).map fun ω => (mscGeneTree σ ω).profile).prod ν = _ from
    profileLaw_prod σ ν]
  refine (ae_map_iff hm.aemeasurable hset).2 ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (cons_ae_mscGeneTree σ)] with p hp
  obtain ⟨hR, hst, -, hpos⟩ := cons_isRateMatrix_of_isGTR (hg p.2)
  have hlen := hp.2 (ρ p.2) fun D h => (hρ.pos p.2 D h).le
  simp only [profilePatternProb_profile]
  exact ⟨fun x => cons_treePatternProb_nonneg hlen (fun i => (hpos.1 i).le) hR x,
    cons_treePatternProb_sum hp.1.1 hR hst hpos.2⟩

/-- Under the law of one gene of Theorem 1, the law of the data given the profile of the gene tree
and the parameters is almost surely a probability law. -/
private theorem ae_profileSiteLaw_univ (σ : SpeciesTree X) {ν : Measure Ω'}
    {ρ : Ω' → MSCRateField X} {s : Ω' → SiteScheme} (hρ : IsRateLaw ν ρ)
    (hs : IsSiteSchemeLaw s) :
    ∀ᵐ a ∂(profileLaw σ).prod ν, profileSiteLaw σ ρ s a Set.univ = 1 := by
  filter_upwards [ae_profilePatternProb σ hρ (fun ω => cons_isGTR_of_siteCaster (hs.caster ω))
    hs.measurable_π hs.measurable_Q] with a ha
  exact cons_dirac_prod_patternMeasure_univ ha.1 ha.2 a.2

/-- The profile of the genealogy of the site `j` and its parameters have the law of the profile of
the gene tree of the multispecies coalescent and of the parameters of a gene. -/
private theorem measurePreserving_site (σ : SpeciesTree X) {r : ℕ → ℝ} (hr : ∀ b, 0 ≤ r b)
    (ν : Measure Ω') [IsProbabilityMeasure ν] {k : ℕ} (j : Fin k) :
    MeasurePreserving
      (fun p : (Finset X → ℕ → ℝ × ℝ) × (Fin k → Ω') => ((genealogy σ r p.1 j).profile, p.2 j))
      ((hudsonLaw X).prod (Measure.pi fun _ : Fin k => ν)) ((profileLaw σ).prod ν) := by
  have := cons_nonempty_of_speciesTree σ
  exact MeasurePreserving.prod ⟨(measurable_pi_apply j).comp (measurable_genealogy σ r),
    (hudson_marginal σ hr j).map_eq⟩ (measurePreserving_eval (fun _ => ν) j)

/-- Almost surely, the law of the data of every site given the genealogies and the parameters is
a probability law. -/
private theorem ae_siteLaw_univ (σ : SpeciesTree X) {r : ℕ → ℝ} (hr : ∀ b, 0 ≤ r b)
    {ν : Measure Ω'} {ρ : Ω' → MSCRateField X} {s : Ω' → SiteScheme} (hρ : IsRateLaw ν ρ)
    (hs : IsSiteSchemeLaw s) (k : ℕ) :
    ∀ᵐ p ∂(hudsonLaw X).prod (Measure.pi fun _ : Fin k => ν),
      ∀ j, siteLaw σ ρ s (genealogy σ r p.1 j) (p.2 j) Set.univ = 1 := by
  have := hρ.probability
  rw [ae_all_iff]
  intro j
  filter_upwards [(measurePreserving_site σ hr ν j).quasiMeasurePreserving.ae
    (ae_profileSiteLaw_univ σ hρ hs)] with p hp
  rwa [siteLaw_eq_profileSiteLaw]

/-- The law of the data of the sites given the genealogies and the parameters is a measurable
kernel. -/
private theorem measurable_genomeKernel (σ : SpeciesTree X) (r : ℕ → ℝ) {ν : Measure Ω'}
    {ρ : Ω' → MSCRateField X} {s : Ω' → SiteScheme} (hρ : IsRateLaw ν ρ)
    (hs : IsSiteSchemeLaw s) (k : ℕ) :
    Measurable fun p : (Finset X → ℕ → ℝ × ℝ) × (Fin k → Ω') =>
      Measure.pi fun j => siteLaw σ ρ s (genealogy σ r p.1 j) (p.2 j) := by
  simp_rw [siteLaw_eq_profileSiteLaw]
  exact Measurable.measure_pi fun j => (measurable_profileSiteLaw σ hρ hs).comp
    ((((measurable_pi_apply j).comp (measurable_genealogy σ r)).comp measurable_fst).prodMk
      ((measurable_pi_apply j).comp measurable_snd))

/-- The law of the data of one gene of Theorem 1, without its coalescent sources: the law of the
profile of the gene tree and of the parameters, bound with `profileSiteLaw`. -/
private theorem siteGeneLaw_map (σ : SpeciesTree X) {ν : Measure Ω'}
    {ρ : Ω' → MSCRateField X} {s : Ω' → SiteScheme} (hρ : IsRateLaw ν ρ)
    (hs : IsSiteSchemeLaw s) :
    (siteGeneLaw σ ν ρ s).map (fun e => (e.1.2, e.2)) =
      ((profileLaw σ).prod ν).bind (profileSiteLaw σ ρ s) := by
  have := hρ.probability
  have hK : Measurable fun p : MSCSources X × Ω' => (Measure.dirac p).prod
      (patternMeasure fun x => sitePatternProb (mscVariableGeneTree σ ρ p) (s p.2).π (s p.2).Q x) :=
    measurable_dirac_prod_sum_dirac fun x =>
      measurable_sitePatternProb σ hρ.measurable hs.measurable_π hs.measurable_Q x
  have hf : Measurable fun e : (MSCSources X × Ω') × (X → Nucleotide) => (e.1.2, e.2) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have hm : Measurable fun p : MSCSources X × Ω' => ((mscGeneTree σ p.1).profile, p.2) :=
    ((measurable_profile_mscGeneTree σ).comp measurable_fst).prodMk measurable_snd
  rw [siteGeneLaw, Measure.map_bind hK.aemeasurable hf.aemeasurable, profileLaw_prod,
    Measure.bind_map hm.aemeasurable (measurable_profileSiteLaw σ hρ hs).aemeasurable]
  congr 1
  funext p
  rw [← siteLaw_eq_profileSiteLaw, siteLaw, Measure.dirac_prod, Measure.dirac_prod,
    Measure.map_map hf measurable_prodMk_left]
  rfl

/-! ### Main results -/

/-- The law of the data of a genome is a probability measure. -/
theorem isProbabilityMeasure_hudsonGenomeLaw (σ : SpeciesTree X) {r : ℕ → ℝ} (hr : ∀ b, 0 ≤ r b)
    {ν : Measure Ω'} {ρ : Ω' → MSCRateField X} {s : Ω' → SiteScheme} (hρ : IsRateLaw ν ρ)
    (hs : IsSiteSchemeLaw s) (k : ℕ) : IsProbabilityMeasure (hudsonGenomeLaw σ r ν ρ s k) := by
  have := hρ.probability
  refine cons_isProbabilityMeasure_bind (measurable_genomeKernel σ r hρ hs k) ?_
  filter_upwards [ae_siteLaw_univ σ hr hρ hs k] with p hp
  rw [Measure.pi_univ]
  simp [hp]

/-- **Each site has the law of one gene** (`supp:hudson`): under the coalescent with
recombination, the parameters and the pattern of each site have the law of the parameters and the
pattern of one gene of Theorem 1 (`siteGeneLaw`, without its coalescent sources). -/
theorem hudsonGenomeLaw_map_eval (σ : SpeciesTree X) {r : ℕ → ℝ} (hr : ∀ b, 0 ≤ r b)
    {ν : Measure Ω'} {ρ : Ω' → MSCRateField X} {s : Ω' → SiteScheme} (hρ : IsRateLaw ν ρ)
    (hs : IsSiteSchemeLaw s) {k : ℕ} (i : Fin k) :
    (hudsonGenomeLaw σ r ν ρ s k).map (fun g => g i) =
      (siteGeneLaw σ ν ρ s).map fun e => (e.1.2, e.2) := by
  have := hρ.probability
  have hK := measurable_genomeKernel σ r hρ hs k
  have hi := measurePreserving_site σ hr ν i
  rw [siteGeneLaw_map σ hρ hs, hudsonGenomeLaw,
    Measure.map_bind hK.aemeasurable (measurable_pi_apply i).aemeasurable, ← hi.map_eq,
    Measure.bind_map hi.measurable.aemeasurable (measurable_profileSiteLaw σ hρ hs).aemeasurable]
  refine Measure.bind_congr_right ?_
  filter_upwards [ae_siteLaw_univ σ hr hρ hs k] with p hp
  have : ∀ j, IsProbabilityMeasure (siteLaw σ ρ s (genealogy σ r p.1 j) (p.2 j)) :=
    fun j => ⟨hp j⟩
  rw [(measurePreserving_eval _ i).map_eq, siteLaw_eq_profileSiteLaw]

/-- **Linkage equilibrium of the data from that of the genealogies**: if the joint law of the
clusters and heights of the genealogies of two sites `i ≠ j` is within `ε` of the product of their
laws on every measurable set, the joint law of the data of the two sites is within `ε` of the
product of their laws (`hudsonGenomeLaw_map_eval`) on every measurable set. -/
theorem hudsonGenomeLaw_pair_le (σ : SpeciesTree X) {r : ℕ → ℝ} (hr : ∀ b, 0 ≤ r b)
    {ν : Measure Ω'} {ρ : Ω' → MSCRateField X} {s : Ω' → SiteScheme} (hρ : IsRateLaw ν ρ)
    (hs : IsSiteSchemeLaw s) {k : ℕ} {i j : Fin k} (hij : i ≠ j) {ε : ℝ}
    (hε : ∀ S, MeasurableSet S →
      |((hudsonLaw X).map fun η => ((genealogy σ r η i).profile,
          (genealogy σ r η j).profile)).real S -
        (((mscSourcesLaw X).map fun ω => (mscGeneTree σ ω).profile).prod
          ((mscSourcesLaw X).map fun ω => (mscGeneTree σ ω).profile)).real S| ≤ ε)
    {S : Set ((Ω' × (X → Nucleotide)) × (Ω' × (X → Nucleotide)))} (hS : MeasurableSet S) :
    |((hudsonGenomeLaw σ r ν ρ s k).map fun g => (g i, g j)).real S -
      (((siteGeneLaw σ ν ρ s).map fun e => (e.1.2, e.2)).prod
        ((siteGeneLaw σ ν ρ s).map fun e => (e.1.2, e.2))).real S| ≤ ε := by
  have := hρ.probability
  have := cons_nonempty_of_speciesTree σ
  have hPSL := measurable_profileSiteLaw σ hρ hs
  set PSL := profileSiteLaw σ ρ s with hPSL_def
  set Gp := profileLaw σ with hGp
  have hprof : ∀ l : Fin k, Measurable fun η : Finset X → ℕ → ℝ × ℝ =>
      (genealogy σ r η l).profile := fun l =>
    (measurable_pi_apply l).comp (measurable_genealogy σ r)
  have hpair : Measurable fun η : Finset X → ℕ → ℝ × ℝ =>
      ((genealogy σ r η i).profile, (genealogy σ r η j).profile) :=
    (hprof i).prodMk (hprof j)
  set J := (hudsonLaw X).map fun η => ((genealogy σ r η i).profile, (genealogy σ r η j).profile)
    with hJ
  have : IsProbabilityMeasure J := by rw [hJ]; infer_instance
  -- The kernel of two sites, from the profiles of their genealogies and their parameters.
  set Φ : (TreeProfile X × TreeProfile X) × (Ω' × Ω') →
      Measure ((Ω' × (X → Nucleotide)) × (Ω' × (X → Nucleotide))) :=
    fun z => (PSL (z.1.1, z.2.1)).prod (PSL (z.1.2, z.2.2)) with hΦ_def
  have hΦ : Measurable Φ := Measurable.measure_prod
    (hPSL.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)))
    (hPSL.comp ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)))
  set Λ : TreeProfile X × TreeProfile X →
      Measure ((Ω' × (X → Nucleotide)) × (Ω' × (X → Nucleotide))) :=
    fun x => (ν.prod ν).bind fun w => Φ (x, w) with hΛ_def
  have hΛ : Measurable Λ := Measurable.measurable_bind_left (f := fun x w => Φ (x, w)) hΦ
  have hΛrect : ∀ x A B, MeasurableSet A → MeasurableSet B →
      Λ x (A ×ˢ B) = (∫⁻ w, PSL (x.1, w) A ∂ν) * ∫⁻ w, PSL (x.2, w) B ∂ν := by
    intro x A B hA hB
    simp only [hΛ_def]
    rw [Measure.bind_apply (f := fun w => Φ (x, w)) (hA.prod hB)
      (hΦ.comp measurable_prodMk_left).aemeasurable]
    simp only [hΦ_def, Measure.prod_prod]
    exact lintegral_prod_mul ((Measure.measurable_coe hA).comp
      (hPSL.comp measurable_prodMk_left)).aemeasurable
      ((Measure.measurable_coe hB).comp (hPSL.comp measurable_prodMk_left)).aemeasurable
  -- The mass of the kernel of one site, averaged over the parameters.
  set m : TreeProfile X → ℝ≥0∞ := fun P => ∫⁻ w, PSL (P, w) Set.univ ∂ν with hm_def
  have hm : Measurable m :=
    Measurable.lintegral_prod_right' ((Measure.measurable_coe MeasurableSet.univ).comp hPSL)
  have hmG : ∀ᵐ P ∂Gp, m P = 1 := by
    filter_upwards [Measure.ae_ae_of_ae_prod (ae_profileSiteLaw_univ σ hρ hs)] with P hP
    rw [← hPSL_def] at hP
    show ∫⁻ w, PSL (P, w) Set.univ ∂ν = 1
    rw [lintegral_congr_ae (g := fun _ => (1 : ℝ≥0∞)) hP, lintegral_const, measure_univ, one_mul]
  have hΛuniv : ∀ x, Λ x Set.univ = m x.1 * m x.2 := fun x => by
    rw [← Set.univ_prod_univ, hΛrect x _ _ MeasurableSet.univ MeasurableSet.univ]
  have hset : MeasurableSet {x : TreeProfile X × TreeProfile X | m x.1 = 1 ∧ m x.2 = 1} :=
    (measurableSet_eq_fun (hm.comp measurable_fst) measurable_const).inter
      (measurableSet_eq_fun (hm.comp measurable_snd) measurable_const)
  have hmarg : ∀ l : Fin k, (hudsonLaw X).map (fun η => (genealogy σ r η l).profile) = Gp :=
    fun l => (hudson_marginal σ hr l).map_eq
  have hΛJ : ∀ᵐ x ∂J, Λ x Set.univ ≤ 1 := by
    have h : ∀ᵐ x ∂J, m x.1 = 1 ∧ m x.2 = 1 := by
      rw [hJ]
      refine (ae_map_iff hpair.aemeasurable hset).2 ?_
      have hi := (MeasurePreserving.quasiMeasurePreserving
        ⟨hprof i, hmarg i⟩).ae hmG
      have hj := (MeasurePreserving.quasiMeasurePreserving
        ⟨hprof j, hmarg j⟩).ae hmG
      filter_upwards [hi, hj] with η h1 h2
      exact ⟨h1, h2⟩
    filter_upwards [h] with x hx
    rw [hΛuniv, hx.1, hx.2, one_mul]
  have hΛG : ∀ᵐ x ∂Gp.prod Gp, Λ x Set.univ ≤ 1 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hmG,
      Measure.quasiMeasurePreserving_snd.ae hmG] with x h1 h2
    rw [hΛuniv, h1, h2, one_mul]
  -- The law of the data of the two sites.
  have hK := measurable_genomeKernel σ r hρ hs k
  have hq : Measurable fun p : (Finset X → ℕ → ℝ × ℝ) × (Fin k → Ω') =>
      (((genealogy σ r p.1 i).profile, (genealogy σ r p.1 j).profile), (p.2 i, p.2 j)) :=
    (hpair.comp measurable_fst).prodMk
      (((measurable_pi_apply i).comp measurable_snd).prodMk
        ((measurable_pi_apply j).comp measurable_snd))
  have hbase : ((hudsonLaw X).prod (Measure.pi fun _ : Fin k => ν)).map
      (fun p : (Finset X → ℕ → ℝ × ℝ) × (Fin k → Ω') =>
        (((genealogy σ r p.1 i).profile, (genealogy σ r p.1 j).profile), (p.2 i, p.2 j))) =
      J.prod (ν.prod ν) := by
    rw [← Measure.pi_map_pair (μ := fun _ : Fin k => ν) hij, hJ,
      Measure.map_prod_map _ _ hpair
        ((measurable_pi_apply i).prodMk (measurable_pi_apply j))]
    rfl
  have hdata : (hudsonGenomeLaw σ r ν ρ s k).map (fun g => (g i, g j)) = J.bind Λ := by
    rw [hudsonGenomeLaw, Measure.map_bind hK.aemeasurable
      ((measurable_pi_apply i).prodMk (measurable_pi_apply j)).aemeasurable]
    rw [hΛ_def, ← Measure.prod_bind J (ν.prod ν) hΦ, ← hbase,
      Measure.bind_map hq.aemeasurable hΦ.aemeasurable]
    refine Measure.bind_congr_right ?_
    filter_upwards [ae_siteLaw_univ σ hr hρ hs k] with p hp
    have : ∀ l, IsProbabilityMeasure (siteLaw σ ρ s (genealogy σ r p.1 l) (p.2 l)) :=
      fun l => ⟨hp l⟩
    rw [Measure.pi_map_pair hij, siteLaw_eq_profileSiteLaw, siteLaw_eq_profileSiteLaw]
  -- The product of the laws of the two sites.
  have hM := siteGeneLaw_map σ hρ hs
  have : IsProbabilityMeasure ((siteGeneLaw σ ν ρ s).map fun e => (e.1.2, e.2)) :=
    have := isProbabilityMeasure_siteGeneLaw (σ := σ) hρ hs
    inferInstance
  have hMA : ∀ A, MeasurableSet A → ((siteGeneLaw σ ν ρ s).map fun e => (e.1.2, e.2)) A =
      ∫⁻ P, ∫⁻ w, PSL (P, w) A ∂ν ∂Gp := fun A hA => by
    rw [hM, Measure.bind_apply hA hPSL.aemeasurable,
      lintegral_prod (fun a => PSL a A) ((Measure.measurable_coe hA).comp hPSL).aemeasurable]
  have hprod : ((siteGeneLaw σ ν ρ s).map fun e => (e.1.2, e.2)).prod
      ((siteGeneLaw σ ν ρ s).map fun e => (e.1.2, e.2)) = (Gp.prod Gp).bind Λ := by
    refine Measure.prod_eq fun A B hA hB => ?_
    rw [Measure.bind_apply (hA.prod hB) hΛ.aemeasurable, hMA A hA, hMA B hB]
    simp_rw [hΛrect _ A B hA hB]
    exact lintegral_prod_mul
      (Measurable.lintegral_prod_right' ((Measure.measurable_coe hA).comp hPSL)).aemeasurable
      (Measurable.lintegral_prod_right' ((Measure.measurable_coe hB).comp hPSL)).aemeasurable
  rw [hdata, hprod]
  exact Measure.abs_bind_real_sub_le hε hΛ hΛJ hΛG hS

end Caster.Hudson
