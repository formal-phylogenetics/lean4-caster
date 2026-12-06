module

public import Mathlib.MeasureTheory.Measure.Decomposition.Hahn
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Sub

/-!
# Laws within a distance on every measurable set

`TVClose μ ν ε`: the measures `μ` and `ν` are within `ε` of each other on every measurable set (a
bound of `ε` on their total variation distance). The relation passes to images (`TVClose.map`), to
products (`TVClose.prod`) and to mixtures by one kernel (`TVClose.bind`).

* `hudson_lintegral_le_of_le_add`: when `μ S ≤ ν S + ε` on every measurable set `S`, the same holds
  for the integrals of measurable functions with values in `[0, 1]`. The proof splits the space
  along a Hahn decomposition of `μ` and `ν`.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Caster.Hudson

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The measures `μ` and `ν` are within `ε` of each other on every measurable set. -/
def TVClose (μ ν : Measure α) (ε : ℝ≥0∞) : Prop :=
  ∀ S, MeasurableSet S → μ S ≤ ν S + ε ∧ ν S ≤ μ S + ε

namespace TVClose

variable {μ ν ρ : Measure α} {ε δ : ℝ≥0∞}

theorem of_eq (h : μ = ν) (ε : ℝ≥0∞) : TVClose μ ν ε := by
  subst h
  exact fun S _ => ⟨le_self_add, le_self_add⟩

theorem symm (h : TVClose μ ν ε) : TVClose ν μ ε := fun S hS => (h S hS).symm

theorem mono (h : TVClose μ ν ε) (hεδ : ε ≤ δ) : TVClose μ ν δ := fun S hS =>
  ⟨(h S hS).1.trans (add_le_add le_rfl hεδ), (h S hS).2.trans (add_le_add le_rfl hεδ)⟩

theorem trans (h₁ : TVClose μ ν ε) (h₂ : TVClose ν ρ δ) : TVClose μ ρ (ε + δ) := fun S hS =>
  ⟨((h₁ S hS).1.trans (add_le_add (h₂ S hS).1 le_rfl)).trans_eq (by ring),
    ((h₂ S hS).2.trans (add_le_add (h₁ S hS).2 le_rfl)).trans_eq (by ring)⟩

theorem map (h : TVClose μ ν ε) {f : α → β} (hf : Measurable f) :
    TVClose (μ.map f) (ν.map f) ε := fun S hS => by
  rw [Measure.map_apply hf hS, Measure.map_apply hf hS]
  exact h _ (hf hS)

end TVClose

/-- **Integrals of functions with values in `[0, 1]`**: when `μ S ≤ ν S + ε` on every measurable
set `S`, the integral of a measurable function with values in `[0, 1]` against `μ` is at most its
integral against `ν` plus `ε`. -/
theorem hudson_lintegral_le_of_le_add {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {ε : ℝ≥0∞} (h : ∀ S, MeasurableSet S → μ S ≤ ν S + ε) {f : α → ℝ≥0∞} (hf1 : ∀ x, f x ≤ 1) :
    ∫⁻ x, f x ∂μ ≤ ∫⁻ x, f x ∂ν + ε := by
  obtain ⟨s, hs, h₁, h₂⟩ := hahn_decomposition μ ν
  have hle₁ : ν.restrict s ≤ μ.restrict s := Measure.le_iff.2 fun t ht => by
    rw [Measure.restrict_apply ht, Measure.restrict_apply ht]
    exact h₁ _ (ht.inter hs) inter_subset_right
  have hle₂ : μ.restrict sᶜ ≤ ν.restrict sᶜ := Measure.le_iff.2 fun t ht => by
    rw [Measure.restrict_apply ht, Measure.restrict_apply ht]
    exact h₂ _ (ht.inter hs.compl) inter_subset_right
  have hD : μ.restrict s - ν.restrict s + ν.restrict s = μ.restrict s :=
    Measure.sub_add_cancel_of_le hle₁
  have hDu : (μ.restrict s - ν.restrict s) univ ≤ ε := by
    rw [Measure.sub_apply MeasurableSet.univ hle₁, Measure.restrict_apply_univ,
      Measure.restrict_apply_univ]
    exact tsub_le_iff_left.2 (h s hs)
  have hs₁ : ∫⁻ x, f x ∂μ.restrict s ≤ ∫⁻ x, f x ∂ν.restrict s + ε := by
    rw [← hD, lintegral_add_measure, add_comm]
    refine add_le_add le_rfl ((lintegral_mono fun x => hf1 x).trans ?_)
    rw [lintegral_one]
    exact hDu
  calc ∫⁻ x, f x ∂μ = ∫⁻ x, f x ∂μ.restrict s + ∫⁻ x, f x ∂μ.restrict sᶜ :=
        (lintegral_add_compl f hs).symm
    _ ≤ (∫⁻ x, f x ∂ν.restrict s + ε) + ∫⁻ x, f x ∂ν.restrict sᶜ :=
        add_le_add hs₁ (lintegral_mono' hle₂ le_rfl)
    _ = ∫⁻ x, f x ∂ν + ε := by rw [add_right_comm, lintegral_add_compl f hs]

namespace TVClose

variable {μ ν : Measure α} {ε : ℝ≥0∞}

/-- **Mixtures by one kernel**: the mixtures of a kernel with values in the probability measures
by two laws within `ε` of each other are within `ε` of each other. -/
theorem bind [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : TVClose μ ν ε) {κ : α → Measure β}
    (hκ : Measurable κ) (hκ1 : ∀ a, IsProbabilityMeasure (κ a)) :
    TVClose (μ.bind κ) (ν.bind κ) ε := fun S hS => by
  rw [Measure.bind_apply hS hκ.aemeasurable, Measure.bind_apply hS hκ.aemeasurable]
  exact ⟨hudson_lintegral_le_of_le_add (fun T hT => (h T hT).1) fun a => prob_le_one,
    hudson_lintegral_le_of_le_add (fun T hT => (h T hT).2) fun a => prob_le_one⟩

/-- **Products**: the products of probability laws within `ε₁` and `ε₂` of each other are within
`ε₁ + ε₂` of each other. -/
theorem prod {μ₁ ν₁ : Measure α} {μ₂ ν₂ : Measure β} [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν₂] {ε₁ ε₂ : ℝ≥0∞}
    (h₁ : TVClose μ₁ ν₁ ε₁) (h₂ : TVClose μ₂ ν₂ ε₂) :
    TVClose (μ₁.prod μ₂) (ν₁.prod ν₂) (ε₁ + ε₂) := by
  have hl : TVClose (μ₁.prod μ₂) (ν₁.prod μ₂) ε₁ := fun S hS => by
    rw [Measure.prod_apply_symm hS, Measure.prod_apply_symm hS]
    have hsec : ∀ y, MeasurableSet ((fun x => (x, y)) ⁻¹' S) :=
      fun y => measurable_prodMk_right hS
    constructor
    · calc _ ≤ ∫⁻ y, (ν₁ ((fun x => (x, y)) ⁻¹' S) + ε₁) ∂μ₂ :=
            lintegral_mono fun y => (h₁ _ (hsec y)).1
        _ = _ := by rw [lintegral_add_right' _ aemeasurable_const, lintegral_const,
            measure_univ, mul_one]
    · calc _ ≤ ∫⁻ y, (μ₁ ((fun x => (x, y)) ⁻¹' S) + ε₁) ∂μ₂ :=
            lintegral_mono fun y => (h₁ _ (hsec y)).2
        _ = _ := by rw [lintegral_add_right' _ aemeasurable_const, lintegral_const,
            measure_univ, mul_one]
  have hr : TVClose (ν₁.prod μ₂) (ν₁.prod ν₂) ε₂ := fun S hS => by
    rw [Measure.prod_apply hS, Measure.prod_apply hS]
    have hsec : ∀ x, MeasurableSet (Prod.mk x ⁻¹' S) := fun x => measurable_prodMk_left hS
    constructor
    · calc _ ≤ ∫⁻ x, (ν₂ (Prod.mk x ⁻¹' S) + ε₂) ∂ν₁ :=
            lintegral_mono fun x => (h₂ _ (hsec x)).1
        _ = _ := by rw [lintegral_add_right' _ aemeasurable_const, lintegral_const,
            measure_univ, mul_one]
    · calc _ ≤ ∫⁻ x, (μ₂ (Prod.mk x ⁻¹' S) + ε₂) ∂ν₁ :=
            lintegral_mono fun x => (h₂ _ (hsec x)).2
        _ = _ := by rw [lintegral_add_right' _ aemeasurable_const, lintegral_const,
            measure_univ, mul_one]
  exact hl.trans hr

end TVClose

end Caster.Hudson
