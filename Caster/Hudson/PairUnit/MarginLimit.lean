module

public import Caster.Hudson.PairUnit.Margin

/-!
# The margin for general rates: convergence and positivity

For a pair unit (`supp:hudson`):

* `tendsto_betaK`, `tendsto_rootK`, `tendsto_boundK`: the margin in integral form `boundK` is
  continuous under pointwise convergence of the integrated rates (dominated convergence, the
  integrands being at most `e^{-t}`).
* `refundK`: `betaK - e^{-2λ k(x)} (1 - e^{-x}) = ∫₀ˣ e^{-t} (e^{-2λ k(t)} - e^{-2λ k(x)}) dt`, what
  a true pair gains because its killing stops when it merges; `refundK_pos`: positive when `k` is
  nondecreasing and continuous with `k(0) < k(x)`.
* `boundK_pos`: the margin is positive when the integrated rate of `pop1` increases on it.
-/

@[expose] public noncomputable section

open Finset MeasureTheory Set Filter Topology

namespace Caster.Hudson.PairUnit

/-! ### Convergence -/

theorem tendsto_betaK {lam x : ℝ} (hlam : 0 ≤ lam) (hx : 0 ≤ x) {k : ℕ → ℝ → ℝ}
    {k' : ℝ → ℝ} (hk : ∀ n, Measurable (k n)) (hk0 : ∀ n t, 0 ≤ t → 0 ≤ k n t)
    (hc : ∀ t, 0 ≤ t → t ≤ x → Tendsto (fun n => k n t) atTop (𝓝 (k' t))) :
    Tendsto (fun n => betaK lam x (k n)) atTop (𝓝 (betaK lam x k')) := by
  unfold betaK
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun t => Real.exp (-t))
    (Eventually.of_forall fun n => ((by fun_prop : Measurable fun t =>
      Real.exp (-t) * Real.exp (-(2 * lam) * k n t))).aestronglyMeasurable)
    (Eventually.of_forall fun n => ae_of_all _ fun t ht => ?_)
    ((by fun_prop : Continuous fun t : ℝ => Real.exp (-t)).intervalIntegrable 0 x)
    (ae_of_all _ fun t ht => ?_)
  · rw [uIoc_of_le hx] at ht
    exact integrand_bound hlam (hk0 n t ht.1.le)
  · rw [uIoc_of_le hx] at ht
    exact tendsto_const_nhds.mul ((Real.continuous_exp.tendsto _).comp
      ((hc t ht.1.le ht.2).const_mul _))

theorem tendsto_rootK {lam : ℝ} (hlam : 0 ≤ lam) {k : ℕ → ℝ → ℝ} {k' : ℝ → ℝ}
    (hk : ∀ n, Measurable (k n)) (hk0 : ∀ n t, 0 ≤ t → 0 ≤ k n t)
    (hc : ∀ t, 0 < t → Tendsto (fun n => k n t) atTop (𝓝 (k' t))) :
    Tendsto (fun n => rootK lam (k n)) atTop (𝓝 (rootK lam k')) := by
  unfold rootK
  refine tendsto_integral_of_dominated_convergence (fun t => Real.exp (-t))
    (fun n => ((by fun_prop : Measurable fun t =>
      Real.exp (-t) * Real.exp (-(2 * lam) * k n t))).aestronglyMeasurable)
    (integrableOn_exp_neg_Ioi 0) (fun n => ?_) ?_
  · rw [ae_restrict_iff' measurableSet_Ioi]
    exact Eventually.of_forall fun t ht => integrand_bound hlam (hk0 n t (le_of_lt ht))
  · rw [ae_restrict_iff' measurableSet_Ioi]
    exact Eventually.of_forall fun t ht => tendsto_const_nhds.mul
      ((Real.continuous_exp.tendsto _).comp ((hc t ht).const_mul _))

/-- **The margin is continuous in the integrated rates.** -/
theorem tendsto_boundK (bal : Bool) (pendSum : ℝ) {lam x1 x2 : ℝ} (hlam : 0 ≤ lam)
    (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) {k1 k2 kR : ℕ → ℝ → ℝ} {k1' k2' kR' : ℝ → ℝ}
    (hm1 : ∀ n, Measurable (k1 n)) (hm2 : ∀ n, Measurable (k2 n))
    (hmR : ∀ n, Measurable (kR n)) (h01 : ∀ n t, 0 ≤ t → 0 ≤ k1 n t)
    (h02 : ∀ n t, 0 ≤ t → 0 ≤ k2 n t) (h0R : ∀ n t, 0 ≤ t → 0 ≤ kR n t)
    (hc1 : ∀ t, 0 ≤ t → t ≤ x1 → Tendsto (fun n => k1 n t) atTop (𝓝 (k1' t)))
    (hc2 : ∀ t, 0 ≤ t → t ≤ x2 → Tendsto (fun n => k2 n t) atTop (𝓝 (k2' t)))
    (hcR : ∀ t, 0 < t → Tendsto (fun n => kR n t) atTop (𝓝 (kR' t))) :
    Tendsto (fun n => boundK bal pendSum lam x1 x2 (k1 n) (k2 n) (kR n)) atTop
      (𝓝 (boundK bal pendSum lam x1 x2 k1' k2' kR')) := by
  have tb1 := tendsto_betaK hlam hx1 hm1 h01 hc1
  have tb2 := tendsto_betaK hlam hx2 hm2 h02 hc2
  have tr := tendsto_rootK hlam hmR h0R hcR
  have te : ∀ (k : ℕ → ℝ → ℝ) (k' : ℝ → ℝ) (x c : ℝ),
      Tendsto (fun n => k n x) atTop (𝓝 (k' x)) →
      Tendsto (fun n => Real.exp (c * k n x)) atTop (𝓝 (Real.exp (c * k' x))) :=
    fun k k' x c h => (Real.continuous_exp.tendsto _).comp (h.const_mul c)
  have tK1 := te k1 k1' x1 (-(2 * lam)) (hc1 x1 hx1 le_rfl)
  have tK2 := te k2 k2' x2 (-(2 * lam)) (hc2 x2 hx2 le_rfl)
  have tL2 := te k2 k2' x2 (-lam) (hc2 x2 hx2 le_rfl)
  have ta1 : Tendsto (fun n => alphaK lam x1 (k1 n)) atTop (𝓝 (alphaK lam x1 k1')) :=
    tendsto_const_nhds.mul tK1
  have ta2 : Tendsto (fun n => alphaK lam x2 (k2 n)) atTop (𝓝 (alphaK lam x2 k2')) :=
    tendsto_const_nhds.mul tK2
  unfold boundK
  cases bal
  · simp only [Bool.false_eq_true, ite_false]
    exact (tendsto_const_nhds.mul (tL2.mul tr)).mul (tb1.sub (tK1.mul tendsto_const_nhds))
  · simp only [ite_true]
    exact tendsto_const_nhds.mul (((((ta1.add tb1).mul (ta2.add tb2)).sub (tK1.mul tK2)).mul
      tr).add ((tb1.mul tb2).mul (tendsto_const_nhds.sub tr)))

/-! ### Positivity -/

/-- What a true pair gains because its killing stops when it merges. -/
def refundK (lam x : ℝ) (k : ℝ → ℝ) : ℝ :=
  betaK lam x k - Real.exp (-(2 * lam) * k x) * (1 - Real.exp (-x))

theorem refundK_eq {lam x : ℝ} (hlam : 0 ≤ lam) (hx : 0 ≤ x) {k : ℝ → ℝ} (hk : Measurable k)
    (hk0 : ∀ t, 0 ≤ t → 0 ≤ k t) :
    refundK lam x k = ∫ t in (0 : ℝ)..x,
      Real.exp (-t) * (Real.exp (-(2 * lam) * k t) - Real.exp (-(2 * lam) * k x)) := by
  have h1 : ∫ t in (0 : ℝ)..x, Real.exp (-t) = 1 - Real.exp (-x) := by
    have := integral_exp_seg (c := 0) le_rfl x
    simp only [add_zero, neg_mul, one_mul, div_one] at this
    exact this
  unfold refundK betaK
  rw [← h1, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
    (intervalIntegrable_integrand hlam hk hk0 hx)
    (((by fun_prop : Continuous fun t : ℝ => Real.exp (-t)).intervalIntegrable 0 x).const_mul
      _)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  ring

theorem refundK_nonneg {lam x : ℝ} (hlam : 0 ≤ lam) (hx : 0 ≤ x) {k : ℝ → ℝ}
    (hk : Measurable k) (hk0 : ∀ t, 0 ≤ t → 0 ≤ k t) (hmono : ∀ t, 0 ≤ t → t ≤ x → k t ≤ k x) :
    0 ≤ refundK lam x k := by
  rw [refundK_eq hlam hx hk hk0]
  refine intervalIntegral.integral_nonneg hx fun t ht => ?_
  have : Real.exp (-(2 * lam) * k x) ≤ Real.exp (-(2 * lam) * k t) :=
    Real.exp_le_exp.2 (by nlinarith [hmono t ht.1 ht.2])
  have := Real.exp_pos (-t)
  nlinarith

theorem refundK_pos {lam x : ℝ} (hlam : 0 < lam) (hx : 0 ≤ x) {k : ℝ → ℝ}
    (hk : Measurable k) (hk0 : ∀ t, 0 ≤ t → 0 ≤ k t) (hmono : ∀ t, 0 ≤ t → t ≤ x → k t ≤ k x)
    (hcont : ContinuousWithinAt k (Ici 0) 0) (hlt : k 0 < k x) : 0 < refundK lam x k := by
  have hx0 : 0 < x := by
    rcases hx.lt_or_eq with h | h
    · exact h
    · rw [← h] at hlt; exact absurd hlt (lt_irrefl _)
  -- a neighbourhood of `0` where `k < k x`
  obtain ⟨δ, hδ, hδk⟩ : ∃ δ > 0, ∀ t, 0 ≤ t → t < δ → k t < k x := by
    have := hcont.eventually (gt_mem_nhds hlt)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at this
    obtain ⟨ε, hε, h⟩ := this
    refine ⟨ε, hε, fun t ht htε => h ?_ ht⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht]; exact htε
  set δ' := min (δ / 2) x
  have hδ'0 : 0 < δ' := lt_min (by linarith) hx0
  have hδ'x : δ' ≤ x := min_le_right _ _
  have hgi : ∀ a b, 0 ≤ a → a ≤ b → b ≤ x → IntervalIntegrable (fun t => Real.exp (-t) *
      (Real.exp (-(2 * lam) * k t) - Real.exp (-(2 * lam) * k x))) volume a b := by
    intro a b ha hab hb
    have h := ((intervalIntegrable_integrand hlam.le hk hk0 hx).sub
      (((by fun_prop : Continuous fun t : ℝ => Real.exp (-t)).intervalIntegrable 0 x).const_mul
        (Real.exp (-(2 * lam) * k x))))
    refine (h.congr (fun t _ => by ring)).mono_set ?_
    rw [uIcc_of_le hab, uIcc_of_le hx]
    exact Icc_subset_Icc ha hb
  rw [refundK_eq hlam.le hx hk hk0, ← intervalIntegral.integral_add_adjacent_intervals
    (hgi 0 δ' le_rfl hδ'0.le hδ'x) (hgi δ' x hδ'0.le hδ'x le_rfl)]
  have hpos : 0 < ∫ t in (0 : ℝ)..δ', Real.exp (-t) *
      (Real.exp (-(2 * lam) * k t) - Real.exp (-(2 * lam) * k x)) := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on (hgi 0 δ' le_rfl hδ'0.le hδ'x)
      (fun t ht => ?_) hδ'0
    have hlt' : k t < k x := hδk t ht.1.le (lt_of_lt_of_le ht.2 ((min_le_left _ _).trans
      (by linarith)))
    have : Real.exp (-(2 * lam) * k x) < Real.exp (-(2 * lam) * k t) :=
      Real.exp_lt_exp.2 (by nlinarith)
    exact mul_pos (Real.exp_pos _) (sub_pos.2 this)
  have hnn : 0 ≤ ∫ t in δ'..x, Real.exp (-t) *
      (Real.exp (-(2 * lam) * k t) - Real.exp (-(2 * lam) * k x)) := by
    refine intervalIntegral.integral_nonneg hδ'x fun t ht => ?_
    have : Real.exp (-(2 * lam) * k x) ≤ Real.exp (-(2 * lam) * k t) :=
      Real.exp_le_exp.2 (by nlinarith [hmono t (hδ'0.le.trans ht.1) ht.2])
    exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.2 this)
  linarith

theorem betaK_nonneg {lam x : ℝ} (hx : 0 ≤ x) (k : ℝ → ℝ) : 0 ≤ betaK lam x k :=
  intervalIntegral.integral_nonneg hx fun t _ => by positivity

theorem rootK_le_one {lam : ℝ} (hlam : 0 ≤ lam) {k : ℝ → ℝ} (hk : Measurable k)
    (hk0 : ∀ t, 0 ≤ t → 0 ≤ k t) : rootK lam k ≤ 1 := by
  rw [rootK, ← integral_exp_neg_Ioi_zero]
  refine setIntegral_mono_on (integrableOn_integrand hlam hk hk0 0 le_rfl)
    (integrableOn_exp_neg_Ioi 0) measurableSet_Ioi fun t ht => ?_
  have := integrand_bound hlam (hk0 t (le_of_lt ht))
  rw [Real.norm_eq_abs] at this
  exact (le_abs_self _).trans this

theorem rootK_pos {lam : ℝ} (hlam : 0 ≤ lam) {k : ℝ → ℝ} (hk : Measurable k)
    (hk0 : ∀ t, 0 ≤ t → 0 ≤ k t) : 0 < rootK lam k := by
  rw [rootK, ← intervalIntegral.integral_interval_add_Ioi' (b := 1)
    (intervalIntegrable_integrand hlam hk hk0 zero_le_one)
    (integrableOn_integrand hlam hk hk0 1 zero_le_one)]
  have h1 : 0 < ∫ t in (0 : ℝ)..1, Real.exp (-t) * Real.exp (-(2 * lam) * k t) :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      (intervalIntegrable_integrand hlam hk hk0 zero_le_one) (fun t _ => by positivity)
      zero_lt_one
  have h2 : 0 ≤ ∫ t in Ioi (1 : ℝ), Real.exp (-t) * Real.exp (-(2 * lam) * k t) :=
    setIntegral_nonneg measurableSet_Ioi fun t _ => by positivity
  linarith

/-- **The margin in integral form is positive** when the integrated rate of `pop1` increases on
it. -/
theorem boundK_pos (bal : Bool) (pendSum : ℝ) {lam x1 x2 : ℝ} (hlam : 0 < lam) (hx1 : 0 ≤ x1)
    (hx2 : 0 ≤ x2) {k1 k2 kR : ℝ → ℝ} (hm1 : Measurable k1) (hm2 : Measurable k2)
    (hmR : Measurable kR) (h01 : ∀ t, 0 ≤ t → 0 ≤ k1 t) (h02 : ∀ t, 0 ≤ t → 0 ≤ k2 t)
    (h0R : ∀ t, 0 ≤ t → 0 ≤ kR t) (hmono1 : ∀ t, 0 ≤ t → t ≤ x1 → k1 t ≤ k1 x1)
    (hmono2 : ∀ t, 0 ≤ t → t ≤ x2 → k2 t ≤ k2 x2) (hcont : ContinuousWithinAt k1 (Ici 0) 0)
    (hlt : k1 0 < k1 x1) : 0 < boundK bal pendSum lam x1 x2 k1 k2 kR := by
  have hr1 := refundK_pos hlam hx1 hm1 h01 hmono1 hcont hlt
  have hr2 := refundK_nonneg hlam.le hx2 hm2 h02 hmono2
  have hR0 := rootK_pos hlam.le hmR h0R
  have hR1 := rootK_le_one hlam.le hmR h0R
  have hpref := Real.exp_pos (-lam * pendSum)
  have hb1 := betaK_nonneg hx1 k1 (lam := lam)
  have hb2 := betaK_nonneg hx2 k2 (lam := lam)
  have hK1 := Real.exp_pos (-(2 * lam) * k1 x1)
  have hK2 := Real.exp_pos (-(2 * lam) * k2 x2)
  have ha1 : alphaK lam x1 k1 + betaK lam x1 k1 =
      Real.exp (-(2 * lam) * k1 x1) + refundK lam x1 k1 := by
    simp only [alphaK, refundK]; ring
  have ha2 : alphaK lam x2 k2 + betaK lam x2 k2 =
      Real.exp (-(2 * lam) * k2 x2) + refundK lam x2 k2 := by
    simp only [alphaK, refundK]; ring
  unfold boundK
  cases bal
  · simp only [Bool.false_eq_true, ite_false]
    have : betaK lam x1 k1 - Real.exp (-(2 * lam) * k1 x1) * (1 - Real.exp (-x1)) =
        refundK lam x1 k1 := rfl
    rw [this]
    have := Real.exp_pos (-lam * k2 x2)
    positivity
  · simp only [ite_true]
    rw [ha1, ha2]
    apply mul_pos hpref
    have h1 : 0 < ((Real.exp (-(2 * lam) * k1 x1) + refundK lam x1 k1) *
        (Real.exp (-(2 * lam) * k2 x2) + refundK lam x2 k2) -
          Real.exp (-(2 * lam) * k1 x1) * Real.exp (-(2 * lam) * k2 x2)) := by nlinarith
    have h2 := mul_nonneg (mul_nonneg hb1 hb2) (sub_nonneg.2 hR1)
    nlinarith [mul_pos h1 hR0]

end Caster.Hudson.PairUnit
