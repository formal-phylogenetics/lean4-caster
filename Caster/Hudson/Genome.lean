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
  heights of the genealogy (`Wastral.TimedTree.profile`), measurably.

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

/-! ### Measure theory -/

/-- A finite product of measurable families of finite measures is measurable. -/
private theorem measurable_measure_pi {α : Type*} [MeasurableSpace α] {ι : Type*} [Fintype ι]
    {β : ι → Type*} [∀ i, MeasurableSpace (β i)] {κ : ∀ i, α → Measure (β i)}
    [∀ i a, IsFiniteMeasure (κ i a)] (hκ : ∀ i, Measurable (κ i)) :
    Measurable fun a => Measure.pi fun i => κ i a := by
  refine Measurable.measure_of_isPiSystem generateFrom_pi.symm isPiSystem_pi ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    simp_rw [Measure.pi_pi]
    exact Finset.measurable_prod _ fun i _ => (Measure.measurable_coe (ht i trivial)).comp (hκ i)
  · simp_rw [Measure.pi_univ]
    exact Finset.measurable_prod _ fun i _ =>
      (Measure.measurable_coe MeasurableSet.univ).comp (hκ i)

/-- The product of two measurable families of finite measures is measurable. -/
private theorem measurable_measure_prod {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {κ : α → Measure β} {η : α → Measure γ} [∀ a, IsFiniteMeasure (κ a)]
    [∀ a, IsFiniteMeasure (η a)] (hκ : Measurable κ) (hη : Measurable η) :
    Measurable fun a => (κ a).prod (η a) := by
  refine Measurable.measure_of_isPiSystem generateFrom_prod.symm isPiSystem_prod ?_ ?_
  · rintro _ ⟨t, ht, u, hu, rfl⟩
    simp_rw [Measure.prod_prod]
    exact ((Measure.measurable_coe ht).comp hκ).mul ((Measure.measurable_coe hu).comp hη)
  · simp_rw [← Set.univ_prod_univ, Measure.prod_prod]
    exact ((Measure.measurable_coe MeasurableSet.univ).comp hκ).mul
      ((Measure.measurable_coe MeasurableSet.univ).comp hη)

/-- Binding a product measure: first the left coordinate, then the right one. -/
private theorem prod_bind_eq {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) [SFinite ν] {F : α × β → Measure γ}
    (hF : Measurable F) : (μ.prod ν).bind F = μ.bind fun a => ν.bind fun b => F (a, b) := by
  have hF' : Measurable fun a => ν.bind fun b => F (a, b) :=
    Measurable.measurable_bind_left (f := fun a b => F (a, b)) hF
  ext S hS
  rw [Measure.bind_apply hS hF.aemeasurable, Measure.bind_apply hS hF'.aemeasurable,
    lintegral_prod (fun z => F z S) ((Measure.measurable_coe hS).comp hF).aemeasurable]
  refine lintegral_congr fun a => ?_
  rw [Measure.bind_apply hS (f := fun b => F (a, b)) (hF.comp measurable_prodMk_left).aemeasurable]

/-- Two coordinates `i ≠ j` of a product of probability measures are independent. -/
private theorem pi_map_pair {ι : Type*} [Fintype ι] {β : Type*} [MeasurableSpace β]
    {μ : ι → Measure β} [∀ i, IsProbabilityMeasure (μ i)] {i j : ι} (hij : i ≠ j) :
    (Measure.pi μ).map (fun g => (g i, g j)) = (μ i).prod (μ j) := by
  have h := (iIndepFun_pi (μ := μ) (X := fun _ => id) fun _ => aemeasurable_id).indepFun hij
  rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
    (measurable_pi_apply j).aemeasurable).1 h, (measurePreserving_eval μ i).map_eq,
    (measurePreserving_eval μ j).map_eq]

/-- **Expectations of a function with values in `[0, 1]` under two close laws.** If two
probability measures are within `ε` of each other on every measurable set, the integrals of a
measurable function with values in `[0, 1]` almost everywhere differ by at most `ε`. -/
private theorem abs_lintegral_toReal_sub_le {Y : Type*} [MeasurableSpace Y] {P Q : Measure Y}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {ε : ℝ}
    (hPQ : ∀ s, MeasurableSet s → |P.real s - Q.real s| ≤ ε) {f : Y → ℝ≥0∞} (hf : Measurable f)
    (hfP : ∀ᵐ y ∂P, f y ≤ 1) (hfQ : ∀ᵐ y ∂Q, f y ≤ 1) :
    |(∫⁻ y, f y ∂P).toReal - (∫⁻ y, f y ∂Q).toReal| ≤ ε := by
  set g : Y → ℝ := fun y => (min (f y) 1).toReal with hg_def
  have hg : Measurable g := (hf.min measurable_const).ennreal_toReal
  have hg0 : ∀ y, 0 ≤ g y := fun y => ENNReal.toReal_nonneg
  have hg1 : ∀ y, g y ≤ 1 := fun y => by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (min_le_right (f y) 1)
  have key : ∀ R : Measure Y, (∀ᵐ y ∂R, f y ≤ 1) → (∫⁻ y, f y ∂R).toReal = ∫ y, g y ∂R := by
    intro R hR
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hg0) hg.aestronglyMeasurable]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [hR] with y hy
    change f y = ENNReal.ofReal (min (f y) 1).toReal
    rw [min_eq_left hy, ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hy)]
  have hgi : ∀ R : Measure Y, IsProbabilityMeasure R → Integrable g R := fun R _ =>
    Integrable.of_bound hg.aestronglyMeasurable 1
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (hg0 y)]; exact hg1 y)
  have h := abs_integral_sub_le_of_abs_measureReal_sub_le hPQ (hg.sub_const (1 / 2))
    (M := 1 / 2) (by norm_num) fun y => abs_le.2 ⟨by linarith [hg0 y], by linarith [hg1 y]⟩
  rw [integral_sub (hgi P inferInstance) (integrable_const _),
    integral_sub (hgi Q inferInstance) (integrable_const _), integral_const, integral_const,
    probReal_univ, probReal_univ, sub_sub_sub_cancel_right] at h
  rw [key P hfP, key Q hfQ]
  linarith

/-- **A kernel of mass at most one sends close laws to close laws**: if two probability measures
are within `ε` of each other on every measurable set, and the measurable kernel `κ` has mass at
most one almost everywhere under both, the two laws bound with `κ` are within `ε` of each other on
every measurable set. -/
private theorem abs_bind_real_sub_le {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    {P Q : Measure Y} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {ε : ℝ}
    (hPQ : ∀ s, MeasurableSet s → |P.real s - Q.real s| ≤ ε) {κ : Y → Measure Z}
    (hκ : Measurable κ) (hκP : ∀ᵐ y ∂P, κ y Set.univ ≤ 1) (hκQ : ∀ᵐ y ∂Q, κ y Set.univ ≤ 1)
    {S : Set Z} (hS : MeasurableSet S) :
    |(P.bind κ).real S - (Q.bind κ).real S| ≤ ε := by
  simp only [measureReal_def, Measure.bind_apply hS hκ.aemeasurable]
  exact abs_lintegral_toReal_sub_le hPQ ((Measure.measurable_coe hS).comp hκ)
    (hκP.mono fun y hy => (measure_mono (Set.subset_univ S)).trans hy)
    (hκQ.mono fun y hy => (measure_mono (Set.subset_univ S)).trans hy)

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

/-- The clusters and heights of a timed tree (`Wastral.TimedTree.profile`): its taxa and its
clusters, and the height of each cluster. -/
abbrev TreeProfile (X : Type*) : Type _ := (Finset X × Finset (Finset X)) × (Finset X → ℝ)

/-- The SU length of the edge above the cluster `C` of a timed tree with the profile `P`, for the
rate field `ρ` (`Wastral.mscSuLength`): the integral of the rate along its lineage, from the height
of `C` to that of its parent. -/
def profileSuLength (σ : SpeciesTree X) (ρ : MSCRateField X) (P : TreeProfile X) (C : Finset X) :
    ℝ :=
  ∫ h in P.2 C..TimedTree.parentHeightOf P.1 P.2 C, ρ (mscBranchAt σ C h) h

/-- The law of the data of a site whose genealogy has the profile `a.1`, with the parameters
`a.2`: `siteLaw` read through the profile (`siteLaw_eq_profileSiteLaw`). -/
def profileSiteLaw (σ : SpeciesTree X) (ρ : Ω' → MSCRateField X) (s : Ω' → SiteScheme)
    (a : TreeProfile X × Ω') : Measure (Ω' × (X → Nucleotide)) :=
  (Measure.dirac a.2).prod (patternMeasure fun x =>
    treePatternProb a.1.1.2 (profileSuLength σ (ρ a.2) a.1) (s a.2).π (s a.2).Q x)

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

/-- **The law of the data of a site reads the profile of its genealogy only.** -/
theorem siteLaw_eq_profileSiteLaw (σ : SpeciesTree X) (ρ : Ω' → MSCRateField X)
    (s : Ω' → SiteScheme) (T : TimedTree X) (ω' : Ω') :
    siteLaw σ ρ s T ω' = profileSiteLaw σ ρ s (T.profile, ω') := by
  unfold siteLaw profileSiteLaw
  congr 2
  funext x
  refine treePatternProb_congr_len (fun C hC => ?_) _ _ x
  change mscSuLength σ (ρ ω') T C = profileSuLength σ (ρ ω') T.profile C
  unfold mscSuLength profileSuLength
  rw [parentHeightOf_profile]
  congr 1
  simp only [TimedTree.profile, show C ∈ T.tree.clusters from hC, ↓reduceIte]

/-- The law of the data of a site is a measurable function of the profile of its genealogy and of
its parameters. -/
theorem measurable_profileSiteLaw (σ : SpeciesTree X) {ν : Measure Ω'}
    {ρ : Ω' → MSCRateField X} {s : Ω' → SiteScheme} (hρ : IsRateLaw ν ρ)
    (hs : IsSiteSchemeLaw s) : Measurable (profileSiteLaw σ ρ s) := by
  have hv : ∀ x : X → Nucleotide, Measurable fun a : TreeProfile X × Ω' =>
      treePatternProb a.1.1.2 (profileSuLength σ (ρ a.2) a.1) (s a.2).π (s a.2).Q x := by
    intro x
    refine measurable_of_countable_fibers (N := fun a : TreeProfile X × Ω' => a.1.1)
      (g := fun sh a => treePatternProb sh.2 (profileSuLength σ (ρ a.2) (sh, a.1.2)) (s a.2).π
        (s a.2).Q x)
      (fun sh => measurable_fst.fst (measurableSet_singleton sh)) fun sh => ?_
    refine measurable_treePatternProb sh.2 (fun C => ?_)
      (fun a => (hs.measurable_π a).comp measurable_snd)
      (fun a b => (hs.measurable_Q a b).comp measurable_snd) x
    exact (measurable_intervalIntegral_prod (g := fun ω' h => ρ ω' (mscBranchAt σ C h) h)
      (measurable_pi_apply C) (TimedTree.measurable_parentHeightOf sh C)
      (measurable_rate_mscBranchAt σ C hρ.measurable)).comp
        (measurable_snd.comp measurable_fst |>.prodMk measurable_snd)
  have hf : Measurable fun e : (TreeProfile X × Ω') × (X → Nucleotide) => (e.1.2, e.2) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have h : profileSiteLaw σ ρ s = fun a => ((Measure.dirac a).prod (patternMeasure fun x =>
      treePatternProb a.1.1.2 (profileSuLength σ (ρ a.2) a.1) (s a.2).π (s a.2).Q x)).map
        fun e => (e.1.2, e.2) := by
    funext a
    rw [profileSiteLaw, Measure.dirac_prod, Measure.dirac_prod,
      Measure.map_map hf measurable_prodMk_left]
    rfl
  rw [h]
  exact (Measure.measurable_map _ hf).comp (measurable_dirac_prod_sum_dirac hv)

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

/-- Under the law of one gene of Theorem 1, the law of the data given the profile of the gene tree
and the parameters is almost surely a probability law. -/
private theorem ae_profileSiteLaw_univ (σ : SpeciesTree X) {ν : Measure Ω'}
    {ρ : Ω' → MSCRateField X} {s : Ω' → SiteScheme} (hρ : IsRateLaw ν ρ)
    (hs : IsSiteSchemeLaw s) :
    ∀ᵐ a ∂(profileLaw σ).prod ν, profileSiteLaw σ ρ s a Set.univ = 1 := by
  have := hρ.probability
  have := cons_nonempty_of_speciesTree σ
  have hm : Measurable fun p : MSCSources X × Ω' => ((mscGeneTree σ p.1).profile, p.2) :=
    ((measurable_profile_mscGeneTree σ).comp measurable_fst).prodMk measurable_snd
  have hset : MeasurableSet {a | profileSiteLaw σ ρ s a Set.univ = 1} :=
    measurableSet_eq_fun ((Measure.measurable_coe MeasurableSet.univ).comp
      (measurable_profileSiteLaw σ hρ hs)) measurable_const
  rw [profileLaw_prod]
  refine (ae_map_iff hm.aemeasurable hset).2 ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (cons_ae_mscGeneTree σ)] with p hp
  rw [← siteLaw_eq_profileSiteLaw]
  obtain ⟨hR, hst, -, hpos⟩ := cons_isRateMatrix_of_isGTR (cons_isGTR_of_siteCaster (hs.caster p.2))
  have hlen := hp.2 (ρ p.2) fun D h => (hρ.pos p.2 D h).le
  exact cons_dirac_prod_patternMeasure_univ
    (cons_treePatternProb_nonneg hlen (fun i => (hpos.1 i).le) hR)
    (cons_treePatternProb_sum hp.1.1 hR hst hpos.2) p.2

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
  exact measurable_measure_pi fun j => (measurable_profileSiteLaw σ hρ hs).comp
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
  have hΦ : Measurable Φ := measurable_measure_prod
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
    rw [← pi_map_pair (μ := fun _ : Fin k => ν) hij, hJ,
      Measure.map_prod_map _ _ hpair
        ((measurable_pi_apply i).prodMk (measurable_pi_apply j))]
    rfl
  have hdata : (hudsonGenomeLaw σ r ν ρ s k).map (fun g => (g i, g j)) = J.bind Λ := by
    rw [hudsonGenomeLaw, Measure.map_bind hK.aemeasurable
      ((measurable_pi_apply i).prodMk (measurable_pi_apply j)).aemeasurable]
    rw [hΛ_def, ← prod_bind_eq J (ν.prod ν) hΦ, ← hbase,
      Measure.bind_map hq.aemeasurable hΦ.aemeasurable]
    refine Measure.bind_congr_right ?_
    filter_upwards [ae_siteLaw_univ σ hr hρ hs k] with p hp
    have : ∀ l, IsProbabilityMeasure (siteLaw σ ρ s (genealogy σ r p.1 l) (p.2 l)) :=
      fun l => ⟨hp l⟩
    rw [pi_map_pair hij, siteLaw_eq_profileSiteLaw, siteLaw_eq_profileSiteLaw]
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
  exact abs_bind_real_sub_le hε hΛ hΛJ hΛG hS

end Caster.Hudson
