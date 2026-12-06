module

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.Independence.Basic

/-!
# Mixtures of laws that are close on every measurable set

Two probability measures `P` and `Q` are close when `|P S - Q S| ≤ ε` on every measurable set `S`.

* `MeasureTheory.abs_integral_sub_le_of_abs_measureReal_sub_le`: the expectations under `P` and
  `Q` of a measurable function bounded by `M` differ by at most `2 M ε` (by the layer-cake
  formula); `MeasureTheory.abs_lintegral_toReal_sub_le_of_abs_measureReal_sub_le`: those of a
  measurable function with values in `[0, 1]` almost everywhere differ by at most `ε`.
* `MeasureTheory.Measure.abs_bind_real_sub_le`: a measurable kernel of mass at most one almost
  everywhere sends `P` and `Q` to laws within `ε` of each other.
* `Measurable.measure_pi`, `Measurable.measure_prod`: finite products of measurable families of
  finite measures are measurable (by the π-systems of boxes).
* `MeasureTheory.Measure.prod_bind`: binding a product measure is binding its two coordinates in
  turn.
* `MeasureTheory.Measure.pi_map_pair`: two distinct coordinates of a product of probability
  measures have the product of their laws.
-/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MeasureTheory

/-- **Expectations under two close laws.** If two probability measures are within `ε` of each other
on every measurable set, the expectations of a measurable function bounded by `M` differ by at most
`2 M ε`: by the layer-cake formula, the expectation of `h + M`, which lies in `[0, 2M]`, is the
integral over `t ∈ (0, 2M]` of the measure of `{t ≤ h + M}`. -/
theorem abs_integral_sub_le_of_abs_measureReal_sub_le {Y : Type*} [MeasurableSpace Y]
    {P Q : Measure Y} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {ε : ℝ}
    (hPQ : ∀ s, MeasurableSet s → |P.real s - Q.real s| ≤ ε) {h : Y → ℝ} (hh : Measurable h)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ y, |h y| ≤ M) :
    |∫ y, h y ∂P - ∫ y, h y ∂Q| ≤ 2 * M * ε := by
  set f : Y → ℝ := fun y => h y + M with hf_def
  have hf : Measurable f := hh.add_const M
  have hf0 : ∀ y, 0 ≤ f y := fun y => by
    have := neg_abs_le (h y); have := hM y; simp only [f]; linarith
  have hfM : ∀ y, f y ≤ 2 * M := fun y => by
    have := le_abs_self (h y); have := hM y; simp only [f]; linarith
  have hhint : ∀ R : Measure Y, IsProbabilityMeasure R → Integrable h R := fun R _ =>
    Integrable.of_bound hh.aestronglyMeasurable M (ae_of_all _ fun y => hM y)
  have hfint : ∀ R : Measure Y, IsProbabilityMeasure R → Integrable f R := fun R hR =>
    (hhint R hR).add (integrable_const M)
  have hsplit : ∀ R : Measure Y, IsProbabilityMeasure R →
      ∫ y, h y ∂R = (∫ t in Set.Ioc 0 (2 * M), R.real {y | t ≤ f y}) - M := fun R hR => by
    rw [← (hfint R hR).integral_eq_integral_Ioc_meas_le (ae_of_all _ hf0) (ae_of_all _ hfM),
      hf_def, integral_add (hhint R hR) (integrable_const M), integral_const, probReal_univ,
      one_smul]
    ring
  have hio : ∀ R : Measure Y, IsProbabilityMeasure R →
      IntegrableOn (fun t => R.real {y | t ≤ f y}) (Set.Ioc 0 (2 * M)) := fun R hR => by
    apply Measure.integrableOn_of_bounded (M := 1) measure_Ioc_lt_top.ne
    · apply (Measurable.ennreal_toReal (Antitone.measurable ?_)).aestronglyMeasurable
      exact fun _ _ hst => measure_mono (fun _ h => hst.trans h)
    · refine Eventually.of_forall fun t => ?_
      simp only [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  rw [hsplit P inferInstance, hsplit Q inferInstance, sub_sub_sub_cancel_right,
    ← integral_sub (hio P inferInstance) (hio Q inferInstance)]
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Ioc 0 (2 * M))
    (f := fun t => P.real {y | t ≤ f y} - Q.real {y | t ≤ f y}) (C := ε) measure_Ioc_lt_top
    (fun t _ => hPQ _ (measurableSet_le measurable_const hf))
  rw [Real.norm_eq_abs, Real.volume_real_Ioc_of_le (by linarith)] at this
  linarith

/-- A finite product of measurable families of finite measures is measurable. -/
theorem _root_.Measurable.measure_pi {α : Type*} [MeasurableSpace α] {ι : Type*} [Fintype ι]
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
theorem _root_.Measurable.measure_prod {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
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
theorem Measure.prod_bind {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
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
theorem Measure.pi_map_pair {ι : Type*} [Fintype ι] {β : Type*} [MeasurableSpace β]
    {μ : ι → Measure β} [∀ i, IsProbabilityMeasure (μ i)] {i j : ι} (hij : i ≠ j) :
    (Measure.pi μ).map (fun g => (g i, g j)) = (μ i).prod (μ j) := by
  have h := (iIndepFun_pi (μ := μ) (X := fun _ => id) fun _ => aemeasurable_id).indepFun hij
  rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
    (measurable_pi_apply j).aemeasurable).1 h, (measurePreserving_eval μ i).map_eq,
    (measurePreserving_eval μ j).map_eq]

/-- **Expectations of a function with values in `[0, 1]` under two close laws.** If two
probability measures are within `ε` of each other on every measurable set, the integrals of a
measurable function with values in `[0, 1]` almost everywhere differ by at most `ε`. -/
theorem abs_lintegral_toReal_sub_le_of_abs_measureReal_sub_le {Y : Type*} [MeasurableSpace Y]
    {P Q : Measure Y} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {ε : ℝ}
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
theorem Measure.abs_bind_real_sub_le {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    {P Q : Measure Y} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {ε : ℝ}
    (hPQ : ∀ s, MeasurableSet s → |P.real s - Q.real s| ≤ ε) {κ : Y → Measure Z}
    (hκ : Measurable κ) (hκP : ∀ᵐ y ∂P, κ y Set.univ ≤ 1) (hκQ : ∀ᵐ y ∂Q, κ y Set.univ ≤ 1)
    {S : Set Z} (hS : MeasurableSet S) :
    |(P.bind κ).real S - (Q.bind κ).real S| ≤ ε := by
  simp only [measureReal_def, Measure.bind_apply hS hκ.aemeasurable]
  exact abs_lintegral_toReal_sub_le_of_abs_measureReal_sub_le hPQ
    ((Measure.measurable_coe hS).comp hκ)
    (hκP.mono fun y hy => (measure_mono (Set.subset_univ S)).trans hy)
    (hκQ.mono fun y hy => (measure_mono (Set.subset_univ S)).trans hy)

end MeasureTheory
