module

public import Caster.BridgeTrees

/-! # The Challenge's data, their law and CASTER's score agree with those of the library

The Challenge states Theorem 1 for the law of the data of one gene (`siteGeneLaw`, `pairGeneLaw`)
and CASTER's score of the data of the first `k` genes, with its own bases, schemes and trees. This
module proves that the probability of the Challenge's event is the library's.

* **Schemes.** `toLibSiteScheme` and `toLibPairScheme` read a scheme of the Challenge on the
  library's bases; CASTER's schemes and the conditions of Remark 2 are preserved.
* **Measurability.** The law of the site pattern of a gene is measurable in its sources and
  parameters (`measurable_sitePatternProb`, `measurable_pairPatternProb`), by the measurability of
  the gene tree of lean4-wastral (`Wastral.goodTree_mscGeneTree`) and of the lengths of its edges;
  so the law of the data given the sources and the parameters is a measurable kernel
  (`measurable_dirac_prod_patternMeasure`).
* **Laws.** The measurable equivalence `siteDataEquiv` (`pairDataEquiv`) reads the pattern of a gene
  on the library's bases; it sends the Challenge's law of the data of one gene to the library's
  (`map_siteGeneLaw`, `map_pairGeneLaw`), and the product of the laws of independent genes to the
  library's product (`infinitePi_map_apply`).
* **Scores.** The score of the data is the library's score of the data read on the library's bases
  (`siteScore_eq`, `pairScore_eq`); so the events of Theorem 1 correspond, and have the same
  probability (`prob_siteEvent_eq`, `prob_pairEvent_eq`).
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory

namespace Caster.Bridge

/-! ### Schemes -/

section Schemes

/-- A scheme of the Challenge for single sites, read on the library's bases. -/
def toLibSiteScheme (s : CasterChallenge.SiteScheme) : Caster.SiteScheme :=
  ⟨toLibFreq s.π, toLibMatrix s.Q, toLibWeight s.w⟩

/-- A scheme of the Challenge for pairs of sites, read on the library's bases. -/
def toLibPairScheme (s : CasterChallenge.PairScheme) : Caster.PairScheme :=
  ⟨toLibFreq s.π, toLibMatrix s.Q, toLibPairWeight s.w⟩

/-- CASTER-site's models and weights of the Challenge are the library's. -/
theorem siteCaster_toLib {π : CasterChallenge.Nucleotide → ℝ}
    {Q : Matrix CasterChallenge.Nucleotide CasterChallenge.Nucleotide ℝ}
    {w : CasterChallenge.Nucleotide → CasterChallenge.Nucleotide → CasterChallenge.Nucleotide →
      CasterChallenge.Nucleotide → ℝ}
    (h : (π = CasterChallenge.uniformFreq ∧ Q = CasterChallenge.jc69Rate ∧
        w = CasterChallenge.jcWeight) ∨
      ∃ κ, 0 ≤ κ ∧ CasterChallenge.IsPosDistribution π ∧ Q = CasterChallenge.f84Rate π κ ∧
        w = CasterChallenge.f84Weight π) :
    (toLibFreq π = Phylogenetics.uniformFreq ∧ toLibMatrix Q = Phylogenetics.jc69Rate ∧
        toLibWeight w = Caster.jcWeight) ∨
      ∃ κ, 0 ≤ κ ∧ Phylogenetics.IsPosDistribution (toLibFreq π) ∧
        toLibMatrix Q = Phylogenetics.f84Rate (toLibFreq π) κ ∧
        toLibWeight w = Caster.f84Weight (toLibFreq π) := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨κ, hκ, hπ, rfl, rfl⟩
  · exact Or.inl ⟨toLibFreq_uniformFreq, jc69Rate_eq, toLibWeight_jcWeight⟩
  · exact Or.inr ⟨κ, hκ, isPosDistribution_toLibFreq hπ, f84Rate_eq π κ, toLibWeight_f84Weight π⟩

/-- CASTER-pair's models and weights of the Challenge are the library's. -/
theorem pairCaster_toLib {π : CasterChallenge.Nucleotide → ℝ}
    {Q : Matrix CasterChallenge.Nucleotide CasterChallenge.Nucleotide ℝ}
    {w : CasterChallenge.Nucleotide × CasterChallenge.Nucleotide →
      CasterChallenge.Nucleotide × CasterChallenge.Nucleotide →
      CasterChallenge.Nucleotide × CasterChallenge.Nucleotide →
      CasterChallenge.Nucleotide × CasterChallenge.Nucleotide → ℝ}
    (h : ∃ α β γ δ,
      (CasterChallenge.IsLM1Param π α β γ δ ∧ Q = CasterChallenge.lm1Rate π α β γ δ ∧
        w = CasterChallenge.lm1Weight π) ∨
      (CasterChallenge.IsLM1Param (π ∘ CasterChallenge.swapGT) α β γ δ ∧
        Q = CasterChallenge.lm2Rate π α β γ δ ∧ w = CasterChallenge.lm2Weight π) ∨
      (CasterChallenge.IsLM1Param (π ∘ CasterChallenge.swapGC) α β γ δ ∧
        Q = CasterChallenge.lm3Rate π α β γ δ ∧ w = CasterChallenge.lm3Weight π)) :
    ∃ α β γ δ,
      (Caster.IsLM1Param (toLibFreq π) α β γ δ ∧
        toLibMatrix Q = Caster.lm1Rate (toLibFreq π) α β γ δ ∧
        toLibPairWeight w = Caster.lm1Weight (toLibFreq π)) ∨
      (Caster.IsLM1Param (toLibFreq π ∘ Caster.swapGT) α β γ δ ∧
        toLibMatrix Q = Caster.lm2Rate (toLibFreq π) α β γ δ ∧
        toLibPairWeight w = Caster.lm2Weight (toLibFreq π)) ∨
      (Caster.IsLM1Param (toLibFreq π ∘ Caster.swapGC) α β γ δ ∧
        toLibMatrix Q = Caster.lm3Rate (toLibFreq π) α β γ δ ∧
        toLibPairWeight w = Caster.lm3Weight (toLibFreq π)) := by
  obtain ⟨α, β, γ, δ, h⟩ := h
  refine ⟨α, β, γ, δ, ?_⟩
  rcases h with ⟨hp, rfl, rfl⟩ | ⟨hp, rfl, rfl⟩ | ⟨hp, rfl, rfl⟩
  · exact Or.inl ⟨isLM1Param_toLibFreq hp, lm1Rate_eq π α β γ δ, toLibPairWeight_lm1Weight π⟩
  · refine Or.inr (Or.inl ⟨?_, lm2Rate_eq π α β γ δ, toLibPairWeight_lm2Weight π⟩)
    rw [← toLibFreq_comp_swapGT]
    exact isLM1Param_toLibFreq hp
  · refine Or.inr (Or.inr ⟨?_, lm3Rate_eq π α β γ δ, toLibPairWeight_lm3Weight π⟩)
    rw [← toLibFreq_comp_swapGC]
    exact isLM1Param_toLibFreq hp

theorem isCaster_toLibSiteScheme {s : CasterChallenge.SiteScheme} (h : s.IsCaster) :
    (toLibSiteScheme s).IsCaster :=
  siteCaster_toLib h

theorem isCaster_toLibPairScheme {s : CasterChallenge.PairScheme} (h : s.IsCaster) :
    (toLibPairScheme s).IsCaster :=
  pairCaster_toLib h

variable {X : Type*} [Fintype X] [DecidableEq X] {Ω' : Type*} [MeasurableSpace Ω']

omit [Fintype X] [DecidableEq X] in
/-- The conditions of Remark 2 on the rates are the library's. -/
theorem isRateLaw_toLib {ν : Measure Ω'} {ρ : Ω' → CasterChallenge.MSCRateField X}
    (h : CasterChallenge.IsRateLaw ν ρ) : Caster.IsRateLaw ν ρ :=
  ⟨h.probability, h.measurable, h.pos, h.intervalIntegrable⟩

omit [Fintype X] [DecidableEq X] in
/-- The conditions of Remark 2 on the schemes of CASTER-site are the library's. -/
theorem isSiteSchemeLaw_toLib {s : Ω' → CasterChallenge.SiteScheme}
    (h : CasterChallenge.IsSiteSchemeLaw s) : Caster.IsSiteSchemeLaw (toLibSiteScheme ∘ s) where
  caster ω := isCaster_toLibSiteScheme (h.caster ω)
  measurable_π _ := h.measurable_π _
  measurable_Q _ _ := h.measurable_Q _ _
  measurable_w _ _ _ _ := h.measurable_w _ _ _ _

omit [Fintype X] [DecidableEq X] in
/-- The conditions of Remark 2 on the schemes of CASTER-pair are the library's. -/
theorem isPairSchemeLaw_toLib {s : Ω' → CasterChallenge.PairScheme}
    (h : CasterChallenge.IsPairSchemeLaw s) : Caster.IsPairSchemeLaw (toLibPairScheme ∘ s) where
  caster ω := isCaster_toLibPairScheme (h.caster ω)
  measurable_π _ := h.measurable_π _
  measurable_Q _ _ := h.measurable_Q _ _
  measurable_w _ _ _ _ := h.measurable_w _ _ _ _

end Schemes

/-! ### Measurability of the law of a pattern -/

section Measurability

/-- The exponential of `ℓ • Q` is continuous in `(ℓ, Q)`. -/
private theorem continuous_exp_smul {α : Type*} [Fintype α] [DecidableEq α] :
    Continuous fun w : ℝ × Matrix α α ℝ => NormedSpace.exp (w.1 • w.2) := by
  open scoped Matrix.Norms.Operator in
  exact NormedSpace.exp_continuous.comp (continuous_fst.smul continuous_snd)

/-- An entry of the transition matrix is measurable in the branch length and the rate matrix. -/
theorem measurable_transition_apply {α : Type*} [Fintype α] [DecidableEq α] {β : Type*}
    [MeasurableSpace β] {ℓ : β → ℝ} {Q : β → Matrix α α ℝ} (hℓ : Measurable ℓ)
    (hQ : ∀ a b, Measurable fun z => Q z a b) (a b : α) :
    Measurable fun z => Phylogenetics.transition (Q z) (ℓ z) a b := by
  have hm : Measurable fun z => (ℓ z, Q z) := hℓ.prodMk (Measurable.of_eval_matrix Q hQ)
  have h0 : Measurable fun M : Matrix α α ℝ => M a b := Matrix.measurable_apply
  have h1 : Measurable fun w : ℝ × Matrix α α ℝ => NormedSpace.exp (w.1 • w.2) a b :=
    h0.comp continuous_exp_smul.measurable
  have h2 := h1.comp hm
  exact h2

/-- The pattern law on a rooted tree is measurable in the branch lengths, the frequencies and the
rate matrix: a finite sum of products of frequencies and of entries of transition matrices. -/
theorem measurable_treePatternProb {α : Type*} [Fintype α] [DecidableEq α] {X : Type*} [Fintype X]
    [DecidableEq X] {β : Type*} [MeasurableSpace β] (H : Finset (Finset X))
    {len : β → Finset X → ℝ} {π : β → α → ℝ} {Q : β → Matrix α α ℝ}
    (hlen : ∀ C, Measurable fun z => len z C) (hπ : ∀ a, Measurable fun z => π z a)
    (hQ : ∀ a b, Measurable fun z => Q z a b) (x : X → α) :
    Measurable fun z => Phylogenetics.treePatternProb H (len z) (π z) (Q z) x := by
  unfold Phylogenetics.treePatternProb
  refine Finset.measurable_sum _ fun s _ => ?_
  by_cases hc : ∀ (a : X) (h : {a} ∈ H), s ⟨{a}, h⟩ = x a
  · simp only [ite_eq_left_of_eq_true _ _ (eq_true hc)]
    refine Measurable.mul ?_ (Finset.measurable_prod _ fun A _ => ?_)
    · by_cases hu : (univ : Finset X) ∈ H
      · simp only [dite_eq_left_of_eq_true (eq_true hu)]
        exact hπ _
      · simp only [dite_eq_right_of_eq_false (eq_false hu)]
        exact measurable_const
    · by_cases hA : A.1 ≠ univ ∧ Phylogenetics.parentCluster H A.1 ∈ H
      · simp only [dite_eq_left_of_eq_true (eq_true hA)]
        exact measurable_transition_apply (hlen A.1) hQ _ _
      · simp only [dite_eq_right_of_eq_false (eq_false hA)]
        exact measurable_const
  · simp only [ite_eq_right_of_eq_false _ _ (eq_false hc)]
    exact measurable_const

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **The law of the site pattern of a gene is measurable** in its coalescent sources and its
parameters: the gene tree of the sources has measurable fibers and heights
(`Wastral.goodTree_mscGeneTree`), the lengths of its edges are interval integrals of a jointly
measurable rate between measurable heights, and the pattern law is measurable in the lengths and
the model. -/
theorem measurable_sitePatternProb (σ : Phylogenetics.SpeciesTree X) {Ω' : Type*}
    [MeasurableSpace Ω'] {ρ : Ω' → Wastral.MSCRateField X}
    (hρ : ∀ D, Measurable fun p : Ω' × ℝ => ρ p.1 D p.2) {π : Ω' → Phylogenetics.Nucleotide → ℝ}
    {Q : Ω' → Matrix Phylogenetics.Nucleotide Phylogenetics.Nucleotide ℝ}
    (hπ : ∀ a, Measurable fun ω => π ω a) (hQ : ∀ a b, Measurable fun ω => Q ω a b)
    (x : X → Phylogenetics.Nucleotide) :
    Measurable fun p : Wastral.MSCSources X × Ω' =>
      Caster.sitePatternProb (Wastral.mscVariableGeneTree σ ρ p) (π p.2) (Q p.2) x := by
  have := (Wastral.goodTree_mscGeneTree σ).measurable_comp_prod (Ω' := Ω')
    (fun s z => Phylogenetics.treePatternProb s.2
      (fun C => ∫ h in z.1 C..Wastral.TimedTree.parentHeightOf s z.1 C,
        ρ z.2 (Wastral.mscBranchAt σ C h) h)
      (π z.2) (Q z.2) x) fun s => ?_
  · exact this
  · refine measurable_treePatternProb s.2 (fun C => ?_) (fun a => (hπ a).comp measurable_snd)
      (fun a b => (hQ a b).comp measurable_snd) x
    exact measurable_intervalIntegral_prod (g := fun ω' h => ρ ω' (Wastral.mscBranchAt σ C h) h)
      (measurable_pi_apply C) (Wastral.TimedTree.measurable_parentHeightOf s C)
      (Wastral.measurable_rate_mscBranchAt σ C hρ)

/-- The law of the pattern of a pair of sites of a gene is measurable in its sources and
parameters. -/
theorem measurable_pairPatternProb (σ : Phylogenetics.SpeciesTree X) {Ω' : Type*}
    [MeasurableSpace Ω'] {ρ : Ω' → Wastral.MSCRateField X}
    (hρ : ∀ D, Measurable fun p : Ω' × ℝ => ρ p.1 D p.2) {π : Ω' → Phylogenetics.Nucleotide → ℝ}
    {Q : Ω' → Matrix Phylogenetics.Nucleotide Phylogenetics.Nucleotide ℝ}
    (hπ : ∀ a, Measurable fun ω => π ω a) (hQ : ∀ a b, Measurable fun ω => Q ω a b)
    (x : X → Phylogenetics.Nucleotide × Phylogenetics.Nucleotide) :
    Measurable fun p : Wastral.MSCSources X × Ω' =>
      Caster.pairPatternProb (Wastral.mscVariableGeneTree σ ρ p) (π p.2) (Q p.2) x :=
  (measurable_sitePatternProb σ hρ hπ hQ fun a => (x a).1).mul
    (measurable_sitePatternProb σ hρ hπ hQ fun a => (x a).2)

/-- The law of a pattern is a finite measure. -/
theorem isFiniteMeasure_patternMeasure {α : Type*} [Fintype α] [MeasurableSpace α] (p : α → ℝ) :
    IsFiniteMeasure (Caster.patternMeasure p) := by
  constructor
  simp only [Caster.patternMeasure, sum_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact ENNReal.sum_lt_top.2 fun _ _ => ENNReal.ofReal_lt_top

/-- **The law of the data given the sources and the parameters is a measurable kernel** when the
law of the pattern is measurable in them. -/
theorem measurable_dirac_prod_patternMeasure {E α : Type*} [MeasurableSpace E] [Fintype α]
    [MeasurableSpace α] {P : E → α → ℝ} (hP : ∀ x, Measurable fun p => P p x) :
    Measurable fun p => (Measure.dirac p).prod (Caster.patternMeasure (P p)) := by
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  have h : ∀ p, (Measure.dirac p).prod (Caster.patternMeasure (P p)) S =
      ∑ x, ENNReal.ofReal (P p x) * S.indicator 1 (p, x) := by
    intro p
    have := isFiniteMeasure_patternMeasure (P p)
    rw [Measure.dirac_prod, Measure.map_apply measurable_prodMk_left hS]
    simp only [Caster.patternMeasure, sum_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurable_prodMk_left hS)]
    rfl
  simp_rw [h]
  refine Finset.measurable_sum _ fun x _ => (ENNReal.measurable_ofReal.comp (hP x)).mul ?_
  exact (measurable_const.indicator hS).comp (measurable_id.prodMk measurable_const)

end Measurability

/-! ### The laws of the data -/

section Laws

/-- The bases of the Challenge are those of the library, as measurable spaces (both discrete). -/
def nucMeasEquiv : CasterChallenge.Nucleotide ≃ᵐ Phylogenetics.Nucleotide where
  toEquiv := nucEquiv
  measurable_toFun _ _ := MeasurableSpace.measurableSet_top
  measurable_invFun _ _ := MeasurableSpace.measurableSet_top

/-- The pairs of bases of the Challenge are those of the library, as measurable spaces. -/
def nucPairMeasEquiv :
    CasterChallenge.Nucleotide × CasterChallenge.Nucleotide ≃ᵐ
      Phylogenetics.Nucleotide × Phylogenetics.Nucleotide :=
  nucMeasEquiv.prodCongr nucMeasEquiv

/-- The data of a gene for CASTER-site (its sources and parameters, and its pattern), with the
pattern read on the library's bases. -/
def siteDataEquiv (E X : Type*) [MeasurableSpace E] :
    E × (X → CasterChallenge.Nucleotide) ≃ᵐ E × (X → Phylogenetics.Nucleotide) :=
  (MeasurableEquiv.refl E).prodCongr (MeasurableEquiv.piCongrRight fun _ => nucMeasEquiv)

/-- The data of a gene for CASTER-pair, with the pattern read on the library's bases. -/
def pairDataEquiv (E X : Type*) [MeasurableSpace E] :
    E × (X → CasterChallenge.Nucleotide × CasterChallenge.Nucleotide) ≃ᵐ
      E × (X → Phylogenetics.Nucleotide × Phylogenetics.Nucleotide) :=
  (MeasurableEquiv.refl E).prodCongr (MeasurableEquiv.piCongrRight fun _ => nucPairMeasEquiv)

/-- The law of a pattern, pushed along a measurable equivalence of the patterns. -/
theorem map_patternMeasure {α β : Type*} [Fintype α] [Fintype β] [MeasurableSpace α]
    [MeasurableSpace β] (e : α ≃ᵐ β) (p : α → ℝ) :
    (CasterChallenge.patternMeasure p).map e = Caster.patternMeasure (p ∘ e.symm) := by
  ext S hS
  rw [e.map_apply]
  simp only [CasterChallenge.patternMeasure, Caster.patternMeasure, sum_apply, smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ hS, Measure.dirac_apply' _ (e.measurable hS)]
  exact Fintype.sum_equiv e _ _ fun x => by by_cases h : e x ∈ S <;> simp [Set.indicator, h]

/-- The law of the data given the sources and the parameters, pushed along the reading of the
pattern on other bases. -/
private theorem map_dirac_prod {E α β : Type*} [MeasurableSpace E] [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSpace β] (e : α ≃ᵐ β) (p : E) (P : α → ℝ) :
    ((Measure.dirac p).prod (CasterChallenge.patternMeasure P)).map
        ((MeasurableEquiv.refl E).prodCongr e) =
      (Measure.dirac p).prod (Caster.patternMeasure (P ∘ e.symm)) := by
  have : IsFiniteMeasure (CasterChallenge.patternMeasure P) := isFiniteMeasure_patternMeasure P
  rw [← map_patternMeasure]
  have h := Measure.map_prod_map (Measure.dirac p) (CasterChallenge.patternMeasure P)
    measurable_id e.measurable
  rw [Measure.map_id] at h
  rw [h]
  rfl

/-- Pushing a composite measure along a measurable map, for a measurable kernel. -/
theorem map_bind_of_measurable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {f : β → γ} (hf : Measurable f) (μ : Measure α) {κ : α → Measure β}
    (hκ : Measurable κ) : (μ.bind κ).map f = μ.bind fun a => (κ a).map f := by
  rw [Measure.bind, Measure.bind, ← Measure.join_map_map hf,
    Measure.map_map (Measure.measurable_map f hf) hκ]
  rfl

/-- Pushing a composite measure along a measurable equivalence: the kernel pushed along the
equivalence is `κ'`, measurable, so `κ` is measurable too. -/
private theorem map_bind_measurableEquiv {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (f : β ≃ᵐ γ) (μ : Measure α) {κ : α → Measure β} {κ' : α → Measure γ}
    (hpt : ∀ a, (κ a).map f = κ' a) (hκ' : Measurable κ') : (μ.bind κ).map f = μ.bind κ' := by
  have hκ : Measurable κ := by
    have e : κ = fun a => (κ' a).map f.symm := funext fun a => by
      rw [← hpt, MeasurableEquiv.map_symm_map]
    rw [e]
    exact (Measure.measurable_map _ f.symm.measurable).comp hκ'
  rw [map_bind_of_measurable f.measurable μ hκ]
  simp_rw [hpt]

variable {X : Type*} [Fintype X] [DecidableEq X] {Ω' : Type*} [MeasurableSpace Ω']

/-- **The law of the data of one gene is the library's** (CASTER-site), read on the library's
bases. -/
theorem map_siteGeneLaw (σ : CasterChallenge.SpeciesTree X) (ν : Measure Ω')
    (ρ : Ω' → CasterChallenge.MSCRateField X) (s : Ω' → CasterChallenge.SiteScheme)
    (hρ : ∀ D, Measurable fun p : Ω' × ℝ => ρ p.1 D p.2) (hs : CasterChallenge.IsSiteSchemeLaw s) :
    (CasterChallenge.siteGeneLaw σ ν ρ s).map (siteDataEquiv _ X) =
      Caster.siteGeneLaw (toLibSpeciesTree σ) ν ρ (toLibSiteScheme ∘ s) := by
  refine map_bind_measurableEquiv _ _ (fun p => ?_) ?_
  · rw [siteDataEquiv, map_dirac_prod]
    congr 2
    funext y
    simp only [Function.comp_apply, sitePatternProb_eq]
    congr 1
    funext a
    exact nucEquiv.apply_symm_apply (y a)
  · exact measurable_dirac_prod_patternMeasure fun x =>
      measurable_sitePatternProb (toLibSpeciesTree σ) hρ (fun a => hs.measurable_π _)
        (fun a b => hs.measurable_Q _ _) x

/-- **The law of the data of one gene is the library's** (CASTER-pair), read on the library's
bases. -/
theorem map_pairGeneLaw (σ : CasterChallenge.SpeciesTree X) (ν : Measure Ω')
    (ρ : Ω' → CasterChallenge.MSCRateField X) (s : Ω' → CasterChallenge.PairScheme)
    (hρ : ∀ D, Measurable fun p : Ω' × ℝ => ρ p.1 D p.2) (hs : CasterChallenge.IsPairSchemeLaw s) :
    (CasterChallenge.pairGeneLaw σ ν ρ s).map (pairDataEquiv _ X) =
      Caster.pairGeneLaw (toLibSpeciesTree σ) ν ρ (toLibPairScheme ∘ s) := by
  refine map_bind_measurableEquiv _ _ (fun p => ?_) ?_
  · rw [pairDataEquiv, map_dirac_prod]
    congr 2
    funext y
    simp only [Function.comp_apply, sitePatternProb_eq]
    have e1 : (nucEquiv ∘ fun a =>
        ((MeasurableEquiv.piCongrRight fun _ : X => nucPairMeasEquiv).symm y a).1) =
          fun a => (y a).1 :=
      funext fun a => nucEquiv.apply_symm_apply (y a).1
    have e2 : (nucEquiv ∘ fun a =>
        ((MeasurableEquiv.piCongrRight fun _ : X => nucPairMeasEquiv).symm y a).2) =
          fun a => (y a).2 :=
      funext fun a => nucEquiv.apply_symm_apply (y a).2
    rw [e1, e2]
    rfl
  · exact measurable_dirac_prod_patternMeasure fun x =>
      measurable_pairPatternProb (toLibSpeciesTree σ) hρ (fun a => hs.measurable_π _)
        (fun a b => hs.measurable_Q _ _) x

omit [Fintype X] [DecidableEq X] [MeasurableSpace Ω'] in
/-- **The product of the laws of independent genes**, pushed along a measurable equivalence
applied to each gene, is the product of the pushed laws: the probability of an event of the
pushed product is that of its preimage. When the law of one gene is not a probability measure,
neither is the pushed law, and both products are zero. -/
theorem infinitePi_map_apply {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (μ : Measure E) (f : E ≃ᵐ F) (S : Set (ℕ → F)) :
    Measure.infinitePi (fun _ : ℕ => μ.map f) S =
      Measure.infinitePi (fun _ : ℕ => μ) ((fun g i => f (g i)) ⁻¹' S) := by
  by_cases hμ : IsProbabilityMeasure μ
  · rw [← Measure.infinitePi_map_pi (fun _ : ℕ => μ) (fun _ => f.measurable)]
    exact (MeasurableEquiv.piCongrRight fun _ : ℕ => f).map_apply S
  · have hμ' : ¬ IsProbabilityMeasure (μ.map f) := fun h => hμ ⟨by
      rw [← Set.preimage_univ (f := f), ← f.map_apply]
      exact h.measure_univ⟩
    unfold Measure.infinitePi
    rw [dite_eq_right_of_eq_false (eq_false fun h => hμ' (h 0)),
      dite_eq_right_of_eq_false (eq_false fun h => hμ (h 0))]
    rfl

end Laws

/-! ### Scores and the events of Theorem 1 -/

section Scores

variable {X : Type*} [Fintype X] [DecidableEq X] {Ω' : Type*}

/-- The weight of a quartet tree on a column is the library's, with the weights and the column
read through an equivalence of the states. -/
theorem quartetWeight_eq {α β : Type*} (e : α ≃ β) (w : α → α → α → α → ℝ)
    (q : CasterChallenge.QuartetTree X) (m : X → α) :
    CasterChallenge.quartetWeight w q m =
      Caster.quartetWeight (fun a b c d => w (e.symm a) (e.symm b) (e.symm c) (e.symm d)) q
        (e ∘ m) := by
  simp only [CasterChallenge.quartetWeight, Caster.quartetWeight, Function.comp_apply,
    Equiv.symm_apply_apply]

/-- CASTER-site's score of the data is the library's score of the data read on its bases. -/
theorem siteScore_eq [MeasurableSpace Ω'] (s : Ω' → CasterChallenge.SiteScheme) (k : ℕ)
    (g : ℕ → (CasterChallenge.MSCSources X × Ω') × (X → CasterChallenge.Nucleotide)) :
    CasterChallenge.siteScore s k g =
      Caster.siteScore (toLibSiteScheme ∘ s) k fun i => siteDataEquiv _ X (g i) := by
  funext T
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg (fun c => Phylogenetics.quartetSupport c T)
    (funext fun q => quartetWeight_eq nucEquiv _ q _)

/-- CASTER-pair's score of the data is the library's score of the data read on its bases. -/
theorem pairScore_eq [MeasurableSpace Ω'] (s : Ω' → CasterChallenge.PairScheme) (k : ℕ)
    (g : ℕ → (CasterChallenge.MSCSources X × Ω') ×
      (X → CasterChallenge.Nucleotide × CasterChallenge.Nucleotide)) :
    CasterChallenge.pairScore s k g =
      Caster.pairScore (toLibPairScheme ∘ s) k fun i => pairDataEquiv _ X (g i) := by
  funext T
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg (fun c => Phylogenetics.quartetSupport c T)
    (funext fun q => quartetWeight_eq nucPairEquiv _ q _)

/-- The unique maximum of a score is the library's. -/
theorem isUniqueMax_iff (score : Finset (Finset X) → ℝ) (S : Finset (Finset X)) :
    CasterChallenge.IsUniqueMax score S ↔ Caster.IsUniqueMax score S := Iff.rfl

variable [MeasurableSpace Ω']

/-- **The event of Theorem 1 for CASTER-site has the library's probability.** -/
theorem prob_siteEvent_eq {σ : CasterChallenge.SpeciesTree X} {ν : Measure Ω'}
    {ρ : Ω' → CasterChallenge.MSCRateField X} {s : Ω' → CasterChallenge.SiteScheme}
    (hρ : CasterChallenge.IsRateLaw ν ρ) (hs : CasterChallenge.IsSiteSchemeLaw s) (k : ℕ) :
    Measure.infinitePi (fun _ : ℕ => CasterChallenge.siteGeneLaw σ ν ρ s)
        {g | CasterChallenge.IsUniqueMax (CasterChallenge.siteScore s k g)
          (CasterChallenge.unroot σ.clusters)} =
      Measure.infinitePi
        (fun _ : ℕ => Caster.siteGeneLaw (toLibSpeciesTree σ) ν ρ (toLibSiteScheme ∘ s))
        {g | Caster.IsUniqueMax (Caster.siteScore (toLibSiteScheme ∘ s) k g)
          (Phylogenetics.unroot (toLibSpeciesTree σ).clusters)} := by
  rw [← map_siteGeneLaw σ ν ρ s hρ.measurable hs, infinitePi_map_apply]
  congr 1
  ext g
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, siteScore_eq]
  rfl

/-- **The event of Theorem 1 for CASTER-pair has the library's probability.** -/
theorem prob_pairEvent_eq {σ : CasterChallenge.SpeciesTree X} {ν : Measure Ω'}
    {ρ : Ω' → CasterChallenge.MSCRateField X} {s : Ω' → CasterChallenge.PairScheme}
    (hρ : CasterChallenge.IsRateLaw ν ρ) (hs : CasterChallenge.IsPairSchemeLaw s) (k : ℕ) :
    Measure.infinitePi (fun _ : ℕ => CasterChallenge.pairGeneLaw σ ν ρ s)
        {g | CasterChallenge.IsUniqueMax (CasterChallenge.pairScore s k g)
          (CasterChallenge.unroot σ.clusters)} =
      Measure.infinitePi
        (fun _ : ℕ => Caster.pairGeneLaw (toLibSpeciesTree σ) ν ρ (toLibPairScheme ∘ s))
        {g | Caster.IsUniqueMax (Caster.pairScore (toLibPairScheme ∘ s) k g)
          (Phylogenetics.unroot (toLibSpeciesTree σ).clusters)} := by
  rw [← map_pairGeneLaw σ ν ρ s hρ.measurable hs, infinitePi_map_apply]
  congr 1
  ext g
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, pairScore_eq]
  rfl

end Scores

end Caster.Bridge
