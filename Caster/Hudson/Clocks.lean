module

public import Caster.Hudson.Kingman

/-!
# Two independent coalescents against one clock

The forests of two sites that evolve as independent Kingman coalescents (the product of two
`kLaw`) have a first-step equation against one clock (`kLaw_prod_eq_lintegral`): after an
exponential time of rate `λ`, at least the sum of the two coalescence rates, each pair of trees of
either forest coalesces with probability `1 / λ`, and otherwise nothing happens.

* `hudson_lintegral_lintegral_expMeasure`: **competing clocks.** Of two independent exponential
  times of rates `a` and `b`, the first comes after an exponential time of rate `a + b`, it is the
  first one with probability `a / (a + b)`, and the other then has, from that time on, the law of
  a fresh exponential time (memorylessness).
-/

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Phylogenetics Wastral Set
open scoped ENNReal

namespace Caster.Hudson

/-! ### Competing clocks -/

/-- Weighting the exponential law of rate `a` by `e^{-b x}` gives the exponential law of rate
`a + b`, scaled by `a / (a + b)`. -/
private theorem hudson_lintegral_exp_mul {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (g : ℝ → ℝ≥0∞) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (-(b * x))) * g x ∂expMeasure a =
      ENNReal.ofReal (a / (a + b)) * ∫⁻ x, g x ∂expMeasure (a + b) := by
  have hab : 0 < a + b := by linarith
  rw [lintegral_expMeasure, lintegral_expMeasure, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [show -((a + b) * x) = -(a * x) + -(b * x) by ring, Real.exp_add]
  field_simp

/-- Memorylessness of the exponential law, on `(x, ∞)`. -/
private theorem hudson_lintegral_indicator_Ioi_expMeasure {r : ℝ} (hr : 0 < r) {x : ℝ} (hx : 0 ≤ x)
    {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ w, (Ioi x).indicator φ w ∂expMeasure r =
      ENNReal.ofReal (Real.exp (-(r * x))) * ∫⁻ w, φ (x + w) ∂expMeasure r := by
  rw [← lintegral_indicator_Ici_expMeasure hr hx hφ]
  refine lintegral_congr_ae ?_
  filter_upwards [(Ioi_ae_eq_Ici (μ := expMeasure r) (a := x))] with w hw
  simp only [indicator]
  by_cases h : w ∈ Ioi x
  · rw [ite_eq_left h, ite_eq_left (hw.1 h)]
  · rw [ite_eq_right h, ite_eq_right fun h' => h (hw.2 h')]

/-- **Competing clocks**: of two independent exponential times `w`, `w'` of rates `a` and `b`, the
first comes after an exponential time `v` of rate `a + b`; it is `w` with probability `a / (a + b)`,
and the other is then `v` plus a fresh exponential time. -/
theorem hudson_lintegral_lintegral_expMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {F : ℝ → ℝ → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    ∫⁻ w, ∫⁻ w', F w w' ∂expMeasure b ∂expMeasure a =
      ∫⁻ v, (ENNReal.ofReal a * ∫⁻ u, F v (v + u) ∂expMeasure b +
        ENNReal.ofReal b * ∫⁻ u, F (v + u) v ∂expMeasure a) / ENNReal.ofReal (a + b)
        ∂expMeasure (a + b) := by
  have := isProbabilityMeasure_expMeasure ha
  have := isProbabilityMeasure_expMeasure hb
  have hab : 0 < a + b := by linarith
  have hF2 : ∀ w, Measurable (F w) := fun w => hF.comp (measurable_const.prodMk measurable_id)
  have hF1 : ∀ w', Measurable fun w => F w w' := fun w' =>
    hF.comp (measurable_id.prodMk measurable_const)
  -- the two parts: `w ≤ w'` and `w' < w`
  have hsplit : ∀ w, ∫⁻ w', F w w' ∂expMeasure b =
      ∫⁻ w', (Ici w).indicator (F w) w' ∂expMeasure b +
        ∫⁻ w', (Iio w).indicator (F w) w' ∂expMeasure b := by
    intro w
    rw [← lintegral_add_left ((hF2 w).indicator measurableSet_Ici), ← compl_Ici]
    refine lintegral_congr fun w' => ?_
    rw [← Pi.add_apply, indicator_self_add_compl]
  have hm1 : Measurable fun w => ∫⁻ w', (Ici w).indicator (F w) w' ∂expMeasure b := by
    have : Measurable fun p : ℝ × ℝ => (Ici p.1).indicator (F p.1) p.2 := by
      have e : (fun p : ℝ × ℝ => (Ici p.1).indicator (F p.1) p.2) =
          fun p => if p.1 ≤ p.2 then Function.uncurry F p else 0 := by
        funext p
        simp [indicator, Function.uncurry]
      rw [e]
      exact Measurable.ite (measurableSet_le measurable_fst measurable_snd) hF measurable_const
    exact this.lintegral_prod_right'
  simp_rw [hsplit]
  rw [lintegral_add_left hm1]
  have hG₁ : Measurable fun v => ∫⁻ u, F v (v + u) ∂expMeasure b :=
    (hF.comp (measurable_fst.prodMk (measurable_fst.add measurable_snd))).lintegral_prod_right'
  have hG₂ : Measurable fun v => ∫⁻ u, F (v + u) v ∂expMeasure a :=
    (hF.comp ((measurable_fst.add measurable_snd).prodMk measurable_fst)).lintegral_prod_right'
  -- the first part: memorylessness of `w'` after `w`
  have hA : ∫⁻ w, ∫⁻ w', (Ici w).indicator (F w) w' ∂expMeasure b ∂expMeasure a =
      ENNReal.ofReal (a / (a + b)) * ∫⁻ v, ∫⁻ u, F v (v + u) ∂expMeasure b
        ∂expMeasure (a + b) := by
    rw [← hudson_lintegral_exp_mul ha hb.le]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_nonneg_expMeasure a] with w hw
    exact lintegral_indicator_Ici_expMeasure hb hw (hF2 w)
  -- the second part: memorylessness of `w` after `w'`
  have hB : ∫⁻ w, ∫⁻ w', (Iio w).indicator (F w) w' ∂expMeasure b ∂expMeasure a =
      ENNReal.ofReal (b / (a + b)) * ∫⁻ v, ∫⁻ u, F (v + u) v ∂expMeasure a
        ∂expMeasure (a + b) := by
    have hmeas : Measurable (Function.uncurry fun w w' => (Iio w).indicator (F w) w') := by
      have e : (Function.uncurry fun w w' => (Iio w).indicator (F w) w') =
          fun p : ℝ × ℝ => if p.2 < p.1 then Function.uncurry F p else 0 := by
        funext p
        simp [indicator, Function.uncurry]
      rw [e]
      exact Measurable.ite (measurableSet_lt measurable_snd measurable_fst) hF measurable_const
    rw [lintegral_lintegral_swap hmeas.aemeasurable, add_comm a b, ← hudson_lintegral_exp_mul hb
      ha.le]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_nonneg_expMeasure b] with w' hw'
    have e : (fun w => (Iio w).indicator (F w) w') = (Ioi w').indicator fun w => F w w' := by
      funext w
      simp [indicator]
    rw [e, hudson_lintegral_indicator_Ioi_expMeasure ha hw' (hF1 w')]
  rw [hA, hB, ← lintegral_const_mul _ hG₁, ← lintegral_const_mul _ hG₂,
    ← lintegral_add_left (hG₁.const_mul _)]
  refine lintegral_congr fun v => ?_
  rw [ENNReal.add_div, ENNReal.ofReal_div_of_pos hab, ENNReal.ofReal_div_of_pos hab,
    ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
    ENNReal.div_eq_inv_mul, mul_comm (ENNReal.ofReal a), mul_comm (ENNReal.ofReal b), mul_assoc,
    mul_assoc, mul_comm (ENNReal.ofReal a), mul_comm (ENNReal.ofReal b)]


/-! ### Products of laws evolving by clocks -/

section Abstract

variable {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]

/-- The probability of a set under a product, the first factor a mixture. -/
private theorem hudson_prod_apply_of_eq_bind {α : Type*} [MeasurableSpace α] {K : Measure β}
    [SFinite K] {m : Measure α} {κ : α → Measure β} (hκ : Measurable κ) (hK : K = m.bind κ)
    {ν : Measure γ} [SFinite ν] {S : Set (β × γ)} (hS : MeasurableSet S)
    [∀ a, SFinite (κ a)] :
    (K.prod ν) S = ∫⁻ a, ((κ a).prod ν) S ∂m := by
  rw [Measure.prod_apply hS]
  conv_lhs => rw [hK]
  rw [Measure.lintegral_bind hκ.aemeasurable (measurable_measure_prodMk_left hS).aemeasurable]
  exact lintegral_congr fun a => (Measure.prod_apply hS).symm

/-- The probability of a set under a product, the second factor a mixture. -/
private theorem hudson_prod_apply_of_eq_bind' {α : Type*} [MeasurableSpace α] {μ : Measure β}
    [SFinite μ] {K : Measure γ} [SFinite K] {m : Measure α} {κ : α → Measure γ} (hκ : Measurable κ)
    (hK : K = m.bind κ) {S : Set (β × γ)} (hS : MeasurableSet S) [∀ a, SFinite (κ a)] :
    (μ.prod K) S = ∫⁻ a, (μ.prod (κ a)) S ∂m := by
  rw [Measure.prod_apply_symm hS]
  conv_lhs => rw [hK]
  rw [Measure.lintegral_bind hκ.aemeasurable (measurable_measure_prodMk_right hS).aemeasurable]
  exact lintegral_congr fun a => (Measure.prod_apply_symm hS).symm

/-- A law `K s` from height `s` that evolves by the first event of a clock of rate `c`, after
which it has the law `step`: constant `δ o` when `c = 0`, a mixture over an exponential time of
rate `c` otherwise. -/
def HasClock (K : ℝ → Measure β) (c : ℝ) (step : ℝ → Measure β) (o : β) : Prop :=
  (c = 0 ∧ ∀ s, K s = Measure.dirac o) ∨
    (0 < c ∧ ∀ s, K s = (expMeasure c).bind fun w => step (s + w))

/-- The probability of a set of pairs is measurable in the two laws when these are kernels. -/
private theorem hudson_measurable_prod_apply {K₁ : ℝ → Measure β} {K₂ : ℝ → Measure γ}
    (h₁ : Measurable K₁) (h₂ : Measurable K₂) [∀ s, IsProbabilityMeasure (K₁ s)]
    [∀ s, IsProbabilityMeasure (K₂ s)] {S : Set (β × γ)} (hS : MeasurableSet S) :
    Measurable fun p : ℝ × ℝ => ((K₁ p.1).prod (K₂ p.2)) S := by
  let κ₁ : Kernel (ℝ × ℝ) β := (⟨K₁, h₁⟩ : Kernel ℝ β).comap Prod.fst measurable_fst
  let κ₂ : Kernel (ℝ × ℝ) γ := (⟨K₂, h₂⟩ : Kernel ℝ γ).comap Prod.snd measurable_snd
  have : IsMarkovKernel κ₁ := ⟨fun p => by simp only [κ₁, Kernel.comap_apply]; infer_instance⟩
  have : IsMarkovKernel κ₂ := ⟨fun p => by simp only [κ₂, Kernel.comap_apply]; infer_instance⟩
  have e : (fun p : ℝ × ℝ => ((K₁ p.1).prod (K₂ p.2)) S) = fun p => (κ₁ ×ₖ κ₂) p S := by
    funext p
    rw [Kernel.prod_apply]
    rfl
  rw [e]
  exact Kernel.measurable_coe _ hS

/-- **Two independent laws evolving by clocks**: the product of two laws evolving by clocks of
rates `c₁` and `c₂` evolves by the first event of a clock of rate `c₁ + c₂`, which is an event of
the first with probability `c₁ / (c₁ + c₂)`. -/
private theorem hudson_prod_eq_lintegral_rate {K₁ step₁ : ℝ → Measure β} {K₂ step₂ : ℝ → Measure γ}
    {c₁ c₂ : ℝ} {o₁ : β} {o₂ : γ} (hK₁ : HasClock K₁ c₁ step₁ o₁) (hK₂ : HasClock K₂ c₂ step₂ o₂)
    (hs₁ : Measurable step₁) (hs₂ : Measurable step₂) [∀ s, IsProbabilityMeasure (K₁ s)]
    [∀ s, IsProbabilityMeasure (K₂ s)] [∀ s, IsProbabilityMeasure (step₁ s)]
    [∀ s, IsProbabilityMeasure (step₂ s)] (hc : 0 < c₁ + c₂) {S : Set (β × γ)}
    (hS : MeasurableSet S) (t : ℝ) :
    ((K₁ t).prod (K₂ t)) S = ∫⁻ v, (ENNReal.ofReal c₁ * ((step₁ (t + v)).prod (K₂ (t + v))) S +
      ENNReal.ofReal c₂ * ((K₁ (t + v)).prod (step₂ (t + v))) S) / ENNReal.ofReal (c₁ + c₂)
      ∂expMeasure (c₁ + c₂) := by
  rcases hK₁ with ⟨hc₁, hd₁⟩ | ⟨hc₁, hb₁⟩ <;> rcases hK₂ with ⟨hc₂, hd₂⟩ | ⟨hc₂, hb₂⟩
  · linarith
  · -- the first law does not move
    subst hc₁
    simp only [zero_add, ENNReal.ofReal_zero, zero_mul] at *
    have := isProbabilityMeasure_expMeasure hc₂
    have hst : Measurable fun w => step₂ (t + w) := hs₂.comp (measurable_const_add t)
    rw [hudson_prod_apply_of_eq_bind' hst (hb₂ t) hS]
    refine lintegral_congr fun v => ?_
    rw [hd₁, hd₁, mul_comm, ENNReal.mul_div_cancel_right (by simpa using hc₂) ENNReal.ofReal_ne_top]
  · -- the second law does not move
    subst hc₂
    simp only [add_zero, ENNReal.ofReal_zero, zero_mul] at *
    have := isProbabilityMeasure_expMeasure hc₁
    have hst : Measurable fun w => step₁ (t + w) := hs₁.comp (measurable_const_add t)
    rw [hudson_prod_apply_of_eq_bind hst (hb₁ t) hS]
    refine lintegral_congr fun v => ?_
    rw [hd₂, hd₂, mul_comm, ENNReal.mul_div_cancel_right (by simpa using hc₁) ENNReal.ofReal_ne_top]
  · -- competing clocks
    have := isProbabilityMeasure_expMeasure hc₁
    have := isProbabilityMeasure_expMeasure hc₂
    have ht₁ : Measurable fun w => step₁ (t + w) := hs₁.comp (measurable_const_add t)
    have ht₂ : Measurable fun w => step₂ (t + w) := hs₂.comp (measurable_const_add t)
    have hF := hudson_measurable_prod_apply ht₁ ht₂ hS
    have hdec : ∀ (μ : Measure β) [IsProbabilityMeasure μ] (s : ℝ),
        (μ.prod (K₂ s)) S = ∫⁻ u, (μ.prod (step₂ (s + u))) S ∂expMeasure c₂ := fun μ _ s =>
      hudson_prod_apply_of_eq_bind' (κ := fun u => step₂ (s + u))
        (hs₂.comp (measurable_const_add s)) (hb₂ s) hS
    have hdec' : ∀ (ν : Measure γ) [IsProbabilityMeasure ν] (s : ℝ),
        ((K₁ s).prod ν) S = ∫⁻ u, ((step₁ (s + u)).prod ν) S ∂expMeasure c₁ := fun ν _ s =>
      hudson_prod_apply_of_eq_bind (κ := fun u => step₁ (s + u))
        (hs₁.comp (measurable_const_add s)) (hb₁ s) hS
    rw [hdec' (K₂ t) t]
    simp_rw [hdec _ t]
    rw [hudson_lintegral_lintegral_expMeasure (F := fun w w' =>
      ((step₁ (t + w)).prod (step₂ (t + w'))) S) hc₁ hc₂ hF]
    refine lintegral_congr fun v => ?_
    rw [hdec _ (t + v), hdec' _ (t + v)]
    simp_rw [add_assoc]

theorem HasClock.nonneg {K step : ℝ → Measure β} {c : ℝ} {o : β} (h : HasClock K c step o) :
    0 ≤ c := by
  rcases h with ⟨rfl, -⟩ | ⟨h, -⟩
  · exact le_rfl
  · exact h.le

/-- **Two independent laws evolving by clocks, against a faster clock** of rate `λ ≥ c₁ + c₂`:
after an exponential time of rate `λ`, if it comes before the top, the first law moves with
probability `c₁ / λ`, the second with probability `c₂ / λ`, and nothing happens otherwise. -/
theorem hudson_prod_eq_lintegral {K₁ step₁ : ℝ → Measure β} {K₂ step₂ : ℝ → Measure γ}
    {c₁ c₂ : ℝ} {o₁ : β} {o₂ : γ} (hK₁ : HasClock K₁ c₁ step₁ o₁) (hK₂ : HasClock K₂ c₂ step₂ o₂)
    (hm₁ : Measurable K₁) (hm₂ : Measurable K₂) (hs₁ : Measurable step₁)
    (hs₂ : Measurable step₂) [∀ s, IsProbabilityMeasure (K₁ s)]
    [∀ s, IsProbabilityMeasure (K₂ s)] [∀ s, IsProbabilityMeasure (step₁ s)]
    [∀ s, IsProbabilityMeasure (step₂ s)] (top : WithTop ℝ)
    (htop₁ : ∀ s : ℝ, ¬ ((s : WithTop ℝ) < top) → K₁ s = Measure.dirac o₁ ∧
      step₁ s = Measure.dirac o₁)
    (htop₂ : ∀ s : ℝ, ¬ ((s : WithTop ℝ) < top) → K₂ s = Measure.dirac o₂ ∧
      step₂ s = Measure.dirac o₂)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam : c₁ + c₂ ≤ lam) {S : Set (β × γ)} (hS : MeasurableSet S)
    (t : ℝ) :
    ((K₁ t).prod (K₂ t)) S = ∫⁻ w, (if ((t + w : ℝ) : WithTop ℝ) < top then
      (ENNReal.ofReal c₁ * ((step₁ (t + w)).prod (K₂ (t + w))) S +
        ENNReal.ofReal c₂ * ((K₁ (t + w)).prod (step₂ (t + w))) S +
        ENNReal.ofReal (lam - c₁ - c₂) * ((K₁ (t + w)).prod (K₂ (t + w))) S) / ENNReal.ofReal lam
      else S.indicator 1 (o₁, o₂)) ∂expMeasure lam := by
  have := isProbabilityMeasure_expMeasure hlam0
  have hlam0' : ENNReal.ofReal lam ≠ 0 := by simpa using hlam0
  have hdd : ((Measure.dirac o₁).prod (Measure.dirac o₂)) S = S.indicator 1 (o₁, o₂) := by
    rw [Measure.dirac_prod_dirac, Measure.dirac_apply' _ hS]
  have h0₁ := hK₁.nonneg
  have h0₂ := hK₂.nonneg
  rcases (add_nonneg h0₁ h0₂).lt_or_eq with hc | hc
  · set c := c₁ + c₂ with hcdef
    let Φ : ℝ → ℝ≥0∞ := fun s => (ENNReal.ofReal c₁ * ((step₁ s).prod (K₂ s)) S +
      ENNReal.ofReal c₂ * ((K₁ s).prod (step₂ s)) S) / ENNReal.ofReal c
    have hΦ : Measurable Φ := by
      have h1 := (hudson_measurable_prod_apply hs₁ hm₂ hS).comp
        (measurable_id.prodMk measurable_id)
      have h2 := (hudson_measurable_prod_apply hm₁ hs₂ hS).comp
        (measurable_id.prodMk measurable_id)
      exact ((h1.const_mul _).add (h2.const_mul _)).div_const _
    have hG : ∀ t', ((K₁ t').prod (K₂ t')) S = ∫⁻ v, Φ (t' + v) ∂expMeasure c := fun t' =>
      hudson_prod_eq_lintegral_rate hK₁ hK₂ hs₁ hs₂ hc hS t'
    rw [hG t, hudson_lintegral_expMeasure_mix (φ := fun v => Φ (t + v)) hc hlam
      (hΦ.comp (measurable_const_add t))]
    refine lintegral_congr fun w => ?_
    have hint : ∫⁻ w', Φ (t + (w + w')) ∂expMeasure c = ((K₁ (t + w)).prod (K₂ (t + w))) S := by
      rw [hG (t + w)]
      simp_rw [add_assoc]
    rw [hint, show lam - c₁ - c₂ = lam - c by ring]
    have hc' : ENNReal.ofReal c ≠ 0 := by simpa using hc
    by_cases hw : ((t + w : ℝ) : WithTop ℝ) < top
    · rw [ite_eq_left hw]
      simp only [Φ]
      rw [ENNReal.mul_div_cancel hc' ENNReal.ofReal_ne_top]
    · rw [ite_eq_right hw]
      obtain ⟨e₁, f₁⟩ := htop₁ _ hw
      obtain ⟨e₂, f₂⟩ := htop₂ _ hw
      have hΦx : Φ (t + w) = S.indicator 1 (o₁, o₂) := by
        simp only [Φ, e₁, f₁, e₂, f₂, hdd]
        rw [← add_mul, ← ENNReal.ofReal_add h0₁ h0₂, mul_comm,
          ENNReal.mul_div_cancel_right hc' ENNReal.ofReal_ne_top]
      rw [hΦx, e₁, e₂, hdd, ← add_mul, ← ENNReal.ofReal_add hc.le (by linarith), add_sub_cancel,
        mul_comm, ENNReal.mul_div_cancel_right hlam0' ENNReal.ofReal_ne_top]
  · -- neither law moves
    have hc₁ : c₁ = 0 := by linarith
    have hc₂ : c₂ = 0 := by linarith
    have hd₁ : ∀ s, K₁ s = Measure.dirac o₁ := by
      rcases hK₁ with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · linarith
    have hd₂ : ∀ s, K₂ s = Measure.dirac o₂ := by
      rcases hK₂ with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · linarith
    have hpt : ∀ w, (if ((t + w : ℝ) : WithTop ℝ) < top then
        (ENNReal.ofReal c₁ * ((step₁ (t + w)).prod (K₂ (t + w))) S +
          ENNReal.ofReal c₂ * ((K₁ (t + w)).prod (step₂ (t + w))) S +
          ENNReal.ofReal (lam - c₁ - c₂) * ((K₁ (t + w)).prod (K₂ (t + w))) S) /
          ENNReal.ofReal lam
        else S.indicator 1 (o₁, o₂)) = S.indicator 1 (o₁, o₂) := by
      intro w
      split_ifs
      · rw [hd₁, hd₂, hdd, hc₁, hc₂, ENNReal.ofReal_zero, zero_mul, zero_mul, zero_add,
          zero_add, sub_zero, sub_zero, mul_comm,
          ENNReal.mul_div_cancel_right hlam0' ENNReal.ofReal_ne_top]
      · rfl
    rw [lintegral_congr hpt, lintegral_const, measure_univ, mul_one, hd₁, hd₂, hdd]

end Abstract


/-! ### Two Kingman coalescents -/

section Kingman

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The forest after the first coalescence of Kingman's coalescent on the forest `o` at the height
`s`: a uniformly chosen pair of its trees coalesces, if `s` is below the top and there is a pair;
the forest itself otherwise. -/
def kStep (N : ℕ) (top : WithTop ℝ) (o : ForestObs X) (s : ℝ) : Measure (ForestObs X) :=
  if (s : WithTop ℝ) < top ∧ 2 ≤ o.1.1.card then
    ((o.1.1.card.choose 2 : ℕ) : ℝ≥0∞)⁻¹ • ∑ P ∈ o.1.1.powersetCard 2, kLaw N s top (o.merge P s)
  else Measure.dirac o

instance (N : ℕ) (top : WithTop ℝ) (o : ForestObs X) (s : ℝ) :
    IsProbabilityMeasure (kStep N top o s) := by
  unfold kStep
  split_ifs with h
  · constructor
    rw [smul_apply, FunLike.coe_sum, Finset.sum_apply]
    simp only [measure_univ, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_one,
      smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast (Nat.choose_pos h.2).ne')
      (ENNReal.natCast_ne_top _)
  · infer_instance

private theorem kStep_apply (N : ℕ) (top : WithTop ℝ) (o : ForestObs X) (s : ℝ)
    {B : Set (ForestObs X)} (hB : MeasurableSet B) :
    kStep N top o s B = if (s : WithTop ℝ) < top ∧ 2 ≤ o.1.1.card then
      (∑ P ∈ o.1.1.powersetCard 2, kLaw N s top (o.merge P s) B) /
        ((o.1.1.card.choose 2 : ℕ) : ℝ≥0∞)
      else B.indicator 1 o := by
  unfold kStep
  split_ifs
  · rw [smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul,
      ENNReal.div_eq_inv_mul]
  · rw [Measure.dirac_apply' _ hB]

private theorem measurable_kStep [Nonempty X] (N : ℕ) (top : WithTop ℝ) (o : ForestObs X) :
    Measurable (kStep N top o) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  simp_rw [kStep_apply N top o _ hB]
  refine Measurable.ite ((Measurable.measurableSet_coe_lt measurable_id top).inter
    (MeasurableSet.const _)) ?_ measurable_const
  exact Measurable.div_const (Finset.measurable_sum _ fun P _ =>
    measurable_kLaw_apply measurable_id (ForestObs.measurable_merge o P) top hB) _

/-- `kLaw` is a measurable function of the height. -/
private theorem measurable_kLaw_height [Nonempty X] (N : ℕ) (top : WithTop ℝ) (o : ForestObs X) :
    Measurable fun s => kLaw N s top o :=
  Measure.measurable_of_measurable_coe _ fun _ hB =>
    measurable_kLaw_apply measurable_id measurable_const top hB

/-- With at most one tree, the coalescent leaves the forest unchanged. -/
theorem kLaw_of_length_le_one {N : ℕ} {L : List (TimedTree X)} (hL : ValidForest L)
    (hN : L.length ≤ N + 1) (h1 : L.length ≤ 1) (top : WithTop ℝ) (s : ℝ) :
    kLaw N s top (forestObs L) = Measure.dirac (forestObs L) := by
  rw [kLaw_forestObs hL hN]
  have e : (fun z : PopSources N => forestObs (popRun top s L z)) = fun _ => forestObs L := by
    funext z
    rw [popRun_of_length_le_one top s h1]
  rw [e, Measure.map_const, measure_univ, one_smul]

/-- **Kingman's coalescent evolves by a clock** of rate `C(m, 2)`. -/
private theorem hasClock_kLaw [Nonempty X] {N : ℕ} {L : List (TimedTree X)} (hL : ValidForest L)
    (hN : L.length ≤ N + 1) (top : WithTop ℝ) :
    HasClock (fun s => kLaw N s top (forestObs L)) ((L.length.choose 2 : ℕ) : ℝ)
      (kStep N top (forestObs L)) (forestObs L) := by
  by_cases h2 : 2 ≤ L.length
  · refine Or.inr ⟨by exact_mod_cast Nat.choose_pos h2, fun s => ?_⟩
    ext B hB
    have hm : Measurable fun w => kStep N top (forestObs L) (s + w) :=
      (measurable_kStep N top _).comp (measurable_const_add s)
    show kLaw N s top (forestObs L) B = _
    rw [Measure.bind_apply hB hm.aemeasurable, kLaw_apply_eq_lintegral_rate hL hN h2 top s hB]
    refine lintegral_congr fun w => ?_
    rw [kStep_apply N top _ _ hB, card_forestObs_roots hL]
    simp only [h2, and_true]
  · refine Or.inl ⟨by simp [Nat.choose_eq_zero_of_lt (by omega : L.length < 2)], fun s => ?_⟩
    exact kLaw_of_length_le_one hL hN (by omega) top s

private theorem kLaw_kStep_of_not_lt [Nonempty X] {N : ℕ} {L : List (TimedTree X)}
    (hL : ValidForest L)
    (hN : L.length ≤ N + 1) (top : WithTop ℝ) {s : ℝ} (hs : ¬ ((s : WithTop ℝ) < top)) :
    kLaw N s top (forestObs L) = Measure.dirac (forestObs L) ∧
      kStep N top (forestObs L) s = Measure.dirac (forestObs L) := by
  refine ⟨kLaw_of_not_lt hL hN top hs, ?_⟩
  unfold kStep
  rw [ite_eq_right fun h => hs h.1]

/-- The first coalescence of the first forest of a pair, weighted by its rate. -/
private theorem kStep_prod_left (N : ℕ) (top : WithTop ℝ) (o : ForestObs X) {s : ℝ}
    (hs : (s : WithTop ℝ) < top) (ν : Measure (ForestObs X)) [SFinite ν]
    {S : Set (ForestObs X × ForestObs X)} (hS : MeasurableSet S) :
    ENNReal.ofReal ((o.1.1.card.choose 2 : ℕ) : ℝ) * ((kStep N top o s).prod ν) S =
      ∑ P ∈ o.1.1.powersetCard 2, ((kLaw N s top (o.merge P s)).prod ν) S := by
  by_cases h2 : 2 ≤ o.1.1.card
  · have hc : ((o.1.1.card.choose 2 : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.choose_pos h2).ne'
    rw [Measure.prod_apply hS]
    simp_rw [← Measure.prod_apply hS]
    unfold kStep
    rw [ite_eq_left ⟨hs, h2⟩, Measure.prod_apply hS, lintegral_smul_measure,
      lintegral_finsetSum_measure, ENNReal.ofReal_natCast, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel hc (ENNReal.natCast_ne_top _), one_mul]
    exact Finset.sum_congr rfl fun P _ => (Measure.prod_apply hS).symm
  · rw [Finset.powersetCard_eq_empty.2 (by omega), Finset.sum_empty,
      Nat.choose_eq_zero_of_lt (by omega : o.1.1.card < 2)]
    simp

/-- The first coalescence of the second forest of a pair, weighted by its rate. -/
private theorem kStep_prod_right (N : ℕ) (top : WithTop ℝ) (o : ForestObs X) {s : ℝ}
    (hs : (s : WithTop ℝ) < top) (μ : Measure (ForestObs X)) [SFinite μ]
    {S : Set (ForestObs X × ForestObs X)} (hS : MeasurableSet S) :
    ENNReal.ofReal ((o.1.1.card.choose 2 : ℕ) : ℝ) * (μ.prod (kStep N top o s)) S =
      ∑ P ∈ o.1.1.powersetCard 2, (μ.prod (kLaw N s top (o.merge P s))) S := by
  by_cases h2 : 2 ≤ o.1.1.card
  · have hc : ((o.1.1.card.choose 2 : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.choose_pos h2).ne'
    unfold kStep
    rw [ite_eq_left ⟨hs, h2⟩, Measure.prod_apply_symm hS, lintegral_smul_measure,
      lintegral_finsetSum_measure, ENNReal.ofReal_natCast, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel hc (ENNReal.natCast_ne_top _), one_mul]
    exact Finset.sum_congr rfl fun P _ => (Measure.prod_apply_symm hS).symm
  · rw [Finset.powersetCard_eq_empty.2 (by omega), Finset.sum_empty,
      Nat.choose_eq_zero_of_lt (by omega : o.1.1.card < 2)]
    simp

/-- **Two independent Kingman coalescents, against one clock** of rate `λ ≥ C(m₁, 2) + C(m₂, 2)`:
after an exponential time of rate `λ`, if it comes before the top, each pair of trees of either
forest coalesces with probability `1 / λ`, and nothing happens otherwise. -/
theorem kLaw_prod_eq_lintegral [Nonempty X] {N : ℕ} {L₁ L₂ : List (TimedTree X)}
    (h₁ : ValidForest L₁) (h₂ : ValidForest L₂) (hN₁ : L₁.length ≤ N + 1)
    (hN₂ : L₂.length ≤ N + 1) (top : WithTop ℝ) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam : ((L₁.length.choose 2 : ℕ) : ℝ) + ((L₂.length.choose 2 : ℕ) : ℝ) ≤ lam)
    {S : Set (ForestObs X × ForestObs X)} (hS : MeasurableSet S) (t : ℝ) :
    ((kLaw N t top (forestObs L₁)).prod (kLaw N t top (forestObs L₂))) S =
      ∫⁻ w, (if ((t + w : ℝ) : WithTop ℝ) < top then
        (∑ P ∈ (forestObs L₁).1.1.powersetCard 2, ((kLaw N (t + w) top
            ((forestObs L₁).merge P (t + w))).prod (kLaw N (t + w) top (forestObs L₂))) S +
          ∑ P ∈ (forestObs L₂).1.1.powersetCard 2, ((kLaw N (t + w) top (forestObs L₁)).prod
            (kLaw N (t + w) top ((forestObs L₂).merge P (t + w)))) S +
          ENNReal.ofReal (lam - (L₁.length.choose 2 : ℕ) - (L₂.length.choose 2 : ℕ)) *
            ((kLaw N (t + w) top (forestObs L₁)).prod (kLaw N (t + w) top (forestObs L₂))) S) /
          ENNReal.ofReal lam
        else S.indicator 1 (forestObs L₁, forestObs L₂)) ∂expMeasure lam := by
  rw [hudson_prod_eq_lintegral (hasClock_kLaw h₁ hN₁ top) (hasClock_kLaw h₂ hN₂ top)
    (measurable_kLaw_height N top _) (measurable_kLaw_height N top _) (measurable_kStep N top _)
    (measurable_kStep N top _) top (fun s hs => kLaw_kStep_of_not_lt h₁ hN₁ top hs)
    (fun s hs => kLaw_kStep_of_not_lt h₂ hN₂ top hs) hlam0 hlam hS t]
  refine lintegral_congr fun w => ?_
  split_ifs with hw
  · congr 2
    rw [← card_forestObs_roots h₁, ← card_forestObs_roots h₂,
      kStep_prod_left N top _ hw _ hS, kStep_prod_right N top _ hw _ hS]
  · rfl

end Kingman

end Caster.Hudson
