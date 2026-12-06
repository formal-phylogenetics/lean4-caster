module

public import Caster.Hudson.PairUnit.Premise

/-!
# The margin of premise 3 in integral form

For a pair unit (`supp:hudson`), the margin `pairBound T lam` of a quartet whose rates are
constant on segments depends on the rates only through the integrated rates `segKap` of its
populations, through the integrals

* `betaK lam x k = ∫₀ˣ e^{-t} e^{-2λ k(t)} dt`, the weight of a true pair merging in a population of
  length `x` with integrated rate `k` (killed until it merges),
* `alphaK lam x k = e^{-x} e^{-2λ k(x)}`, the weight of a true pair staying apart,
* `rootK lam k = ∫₀^∞ e^{-t} e^{-2λ k(t)} dt`, the value of a pair apart at the bottom of the root
  population,

in which any integrated rate can be put: `boundK`. `pairBound_eq_boundK` is that identity for
rates constant on segments (`pairCoeffs_snd_eq_betaK`, `rootPair_eq_rootK`).
-/

@[expose] public noncomputable section

open Finset MeasureTheory Set

namespace Caster.Hudson.PairUnit

/-! ### Integrated rates of segments -/

/-- **The integrated rate** of a population cut into segments, from its bottom, the rate `tail`
continuing above the last segment. -/
def segKap : List Seg → ℝ → ℝ → ℝ
  | [], tail, t => tail * t
  | s :: ss, tail, t => if t ≤ s.1 then s.2 * t else s.2 * s.1 + segKap ss tail (t - s.1)

theorem segKap_zero : ∀ {ss : List Seg}, SegsValid ss → ∀ tail, segKap ss tail 0 = 0
  | [], _, tail => by simp [segKap]
  | s :: ss, hss, tail => by
    simp [segKap, (hss s List.mem_cons_self).1]

theorem segKap_nonneg : ∀ {ss : List Seg}, SegsValid ss → ∀ {tail}, 0 ≤ tail → ∀ {t}, 0 ≤ t →
    0 ≤ segKap ss tail t
  | [], _, tail, htail, t, ht => by simp only [segKap]; positivity
  | s :: ss, hss, tail, htail, t, ht => by
    have hs := hss s List.mem_cons_self
    have hrest : SegsValid ss := fun u hu => hss u (List.mem_cons_of_mem _ hu)
    simp only [segKap]
    split_ifs with h
    · exact mul_nonneg hs.2 ht
    · have := segKap_nonneg hrest htail (t := t - s.1) (by linarith)
      have := mul_nonneg hs.2 hs.1
      linarith

theorem segKap_shift {s : Seg} {ss : List Seg} (hss : SegsValid (s :: ss)) (tail : ℝ) {u : ℝ}
    (hu : 0 ≤ u) : segKap (s :: ss) tail (u + s.1) = s.2 * s.1 + segKap ss tail u := by
  have hrest : SegsValid ss := fun v hv => hss v (List.mem_cons_of_mem _ hv)
  simp only [segKap]
  split_ifs with h
  · have : u = 0 := by linarith
    subst this
    rw [segKap_zero hrest, zero_add, add_zero]
  · rw [add_sub_cancel_right]

theorem measurable_segKap : ∀ (ss : List Seg) (tail : ℝ), Measurable (segKap ss tail)
  | [], tail => by simp only [segKap]; fun_prop
  | s :: ss, tail => by
    simp only [segKap]
    exact Measurable.ite measurableSet_Iic (by fun_prop)
      (measurable_const.add ((measurable_segKap ss tail).comp (by fun_prop)))

theorem segLength_nonneg : ∀ {ss : List Seg}, SegsValid ss → 0 ≤ segLength ss
  | [], _ => by simp [segLength]
  | s :: ss, hss => by
    rw [segLength_cons]
    have := segLength_nonneg (fun u hu => hss u (List.mem_cons_of_mem _ hu))
    linarith [(hss s List.mem_cons_self).1]

theorem segSU_nonneg : ∀ {ss : List Seg}, SegsValid ss → 0 ≤ segSU ss
  | [], _ => by simp [segSU]
  | s :: ss, hss => by
    rw [segSU_cons]
    have := segSU_nonneg (fun u hu => hss u (List.mem_cons_of_mem _ hu))
    have := mul_nonneg (hss s List.mem_cons_self).1 (hss s List.mem_cons_self).2
    linarith

/-- The integrated rate at the top of a population is its SU length. -/
theorem segKap_length : ∀ {ss : List Seg}, SegsValid ss → ∀ tail,
    segKap ss tail (segLength ss) = segSU ss
  | [], _, tail => by simp [segKap, segLength, segSU]
  | s :: ss, hss, tail => by
    have hrest : SegsValid ss := fun v hv => hss v (List.mem_cons_of_mem _ hv)
    rw [segLength_cons, add_comm, segKap_shift hss tail (segLength_nonneg hrest),
      segKap_length hrest, segSU_cons]
    ring

/-! ### The integrals -/

/-- The weight of a true pair merging in a population of length `x`, integrated rate `k`. -/
def betaK (lam x : ℝ) (k : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, Real.exp (-t) * Real.exp (-(2 * lam) * k t)

/-- The weight of a true pair staying apart. -/
def alphaK (lam x : ℝ) (k : ℝ → ℝ) : ℝ := Real.exp (-x) * Real.exp (-(2 * lam) * k x)

/-- The value of a pair apart at the bottom of the root population, integrated rate `k`. -/
def rootK (lam : ℝ) (k : ℝ → ℝ) : ℝ :=
  ∫ t in Ioi 0, Real.exp (-t) * Real.exp (-(2 * lam) * k t)

/-- **The margin in integral form**, for the integrated rates `k1`, `k2`, `kR` of `pop1`, `pop2`
and the root population. -/
def boundK (bal : Bool) (pendSum lam x1 x2 : ℝ) (k1 k2 kR : ℝ → ℝ) : ℝ :=
  let pref := Real.exp (-lam * pendSum)
  let U := if bal then rootK lam kR else Real.exp (-lam * k2 x2) * rootK lam kR
  let K1 := Real.exp (-(2 * lam) * k1 x1)
  let K2 := Real.exp (-(2 * lam) * k2 x2)
  if bal then
    pref * (((alphaK lam x1 k1 + betaK lam x1 k1) * (alphaK lam x2 k2 + betaK lam x2 k2) -
      K1 * K2) * U + betaK lam x1 k1 * betaK lam x2 k2 * (1 - U))
  else pref * U * (betaK lam x1 k1 - K1 * (1 - Real.exp (-x1)))

/-- `∫₀ˣ e^{-(1+c)t} dt`. -/
theorem integral_exp_seg {c : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    ∫ t in (0 : ℝ)..x, Real.exp (-(1 + c) * t) = (1 - Real.exp (-(1 + c) * x)) / (1 + c) := by
  have hpos : 0 < 1 + c := by linarith
  have h1c : -(1 + c) ≠ 0 := neg_ne_zero.2 hpos.ne'
  rw [intervalIntegral.integral_comp_mul_left (fun t => Real.exp t) h1c, integral_exp,
    mul_zero, Real.exp_zero, smul_eq_mul]
  have : (1 + c) ≠ 0 := by intro h; apply h1c; rw [h]; ring
  field_simp
  ring

/-- Integrals over a half-line, shifted. -/
theorem integral_Ioi_comp_add (f : ℝ → ℝ) (a d : ℝ) :
    ∫ t in Ioi a, f (t + d) = ∫ t in Ioi (a + d), f t := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_right_eq_self (μ := (volume : Measure ℝ)) ((Ioi (a + d)).indicator f) d]
  congr 1
  funext t
  simp only [indicator, Set.mem_Ioi]
  by_cases h : a < t
  · rw [ite_eq_left h, ite_eq_left (by linarith)]
  · rw [ite_eq_right h, ite_eq_right (by intro h'; apply h; linarith)]

theorem integrand_bound {lam : ℝ} (hlam : 0 ≤ lam) {k : ℝ → ℝ} {t : ℝ} (hk : 0 ≤ k t) :
    ‖Real.exp (-t) * Real.exp (-(2 * lam) * k t)‖ ≤ Real.exp (-t) := by
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  have : Real.exp (-(2 * lam) * k t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  nlinarith [Real.exp_pos (-t)]

theorem intervalIntegrable_integrand {lam : ℝ} (hlam : 0 ≤ lam) {k : ℝ → ℝ} (hk : Measurable k)
    (hk0 : ∀ t, 0 ≤ t → 0 ≤ k t) {x : ℝ} (hx : 0 ≤ x) :
    IntervalIntegrable (fun t => Real.exp (-t) * Real.exp (-(2 * lam) * k t)) volume 0 x := by
  refine (Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 x |>.mono_fun' ?_ ?_
  · exact (by fun_prop : Measurable fun t => Real.exp (-t) * Real.exp (-(2 * lam) * k t))
      |>.aestronglyMeasurable
  · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
    refine Filter.Eventually.of_forall fun t ht => ?_
    rw [uIoc_of_le hx] at ht
    exact integrand_bound hlam (hk0 t ht.1.le)

theorem integrableOn_integrand {lam : ℝ} (hlam : 0 ≤ lam) {k : ℝ → ℝ} (hk : Measurable k)
    (hk0 : ∀ t, 0 ≤ t → 0 ≤ k t) (a : ℝ) (ha : 0 ≤ a) :
    IntegrableOn (fun t => Real.exp (-t) * Real.exp (-(2 * lam) * k t)) (Ioi a) := by
  refine (integrableOn_exp_neg_Ioi a).mono' ?_ ?_
  · exact (by fun_prop : Measurable fun t => Real.exp (-t) * Real.exp (-(2 * lam) * k t))
      |>.aestronglyMeasurable
  · rw [ae_restrict_iff' measurableSet_Ioi]
    exact Filter.Eventually.of_forall fun t ht =>
      integrand_bound hlam (hk0 t (ha.trans (le_of_lt ht)))

/-- **The merged weight of a true pair as an integral**. -/
theorem pairCoeffs_snd_eq_betaK {lam : ℝ} (hlam : 0 ≤ lam) :
    ∀ {ss : List Seg}, SegsValid ss →
      (pairCoeffs lam ss).2 = betaK lam (segLength ss) (segKap ss 0)
  | [], _ => by simp [pairCoeffs, betaK, segLength]
  | s :: ss, hss => by
    have hs := hss s List.mem_cons_self
    have hrest : SegsValid ss := fun v hv => hss v (List.mem_cons_of_mem _ hv)
    have hL := segLength_nonneg hrest
    have hc : 0 ≤ 2 * lam * s.2 := by have := hs.2; positivity
    have hmeas := measurable_segKap (s :: ss) 0
    have hk0 : ∀ t, 0 ≤ t → 0 ≤ segKap (s :: ss) 0 t := fun t ht => segKap_nonneg hss le_rfl ht
    unfold betaK
    rw [segLength_cons, ← intervalIntegral.integral_add_adjacent_intervals
      (b := s.1) (intervalIntegrable_integrand hlam hmeas hk0 hs.1)
      ((intervalIntegrable_integrand hlam hmeas hk0
        (show 0 ≤ s.1 + segLength ss by linarith)).mono_set
        (by rw [uIcc_of_le (by linarith : s.1 ≤ s.1 + segLength ss),
          uIcc_of_le (by linarith : (0 : ℝ) ≤ s.1 + segLength ss)]
            exact Icc_subset_Icc hs.1 le_rfl))]
    have h1 : ∫ t in (0 : ℝ)..s.1, Real.exp (-t) * Real.exp (-(2 * lam) * segKap (s :: ss) 0 t) =
        ∫ t in (0 : ℝ)..s.1, Real.exp (-(1 + 2 * lam * s.2) * t) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hs.1] at ht
      simp only [segKap, ite_eq_left ht.2]
      rw [← Real.exp_add]; congr 1; ring
    have h2 : ∫ t in s.1..s.1 + segLength ss,
        Real.exp (-t) * Real.exp (-(2 * lam) * segKap (s :: ss) 0 t) =
        Real.exp (-(1 + 2 * lam * s.2) * s.1) * betaK lam (segLength ss) (segKap ss 0) := by
      unfold betaK
      rw [← intervalIntegral.integral_const_mul]
      have := intervalIntegral.integral_comp_add_right
        (fun t => Real.exp (-t) * Real.exp (-(2 * lam) * segKap (s :: ss) 0 t))
        (a := 0) (b := segLength ss) s.1
      rw [zero_add, add_comm (segLength ss)] at this
      rw [← this]
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le hL] at hu
      rw [segKap_shift hss 0 hu.1, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [h1, h2, integral_exp_seg hc, ← pairCoeffs_snd_eq_betaK hlam hrest]
    rfl

/-- **The value of a pair in the root population as an integral**. -/
theorem rootPairF_eq_rootK {lam : ℝ} (hlam : 0 ≤ lam) :
    ∀ {ss : List Seg}, SegsValid ss → ∀ {tail : ℝ}, 0 ≤ tail →
      (pairCoeffs lam ss).1 / (1 + 2 * lam * tail) + (pairCoeffs lam ss).2 =
        rootK lam (segKap ss tail)
  | [], _, tail, htail => by
    simp only [pairCoeffs, rootK, segKap]
    have h : ∫ t in Ioi (0 : ℝ), Real.exp (-t) * Real.exp (-(2 * lam) * (tail * t)) =
        ∫ t in Ioi (0 : ℝ), Real.exp (-(1 + 2 * lam * tail) * t) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      rw [← Real.exp_add]; congr 1; ring
    have hpos : 0 < 1 + 2 * lam * tail := by positivity
    rw [h, integral_exp_mul_Ioi (by linarith) 0]
    simp only [mul_zero, Real.exp_zero, add_zero]
    field_simp
  | s :: ss, hss, tail, htail => by
    have hs := hss s List.mem_cons_self
    have hrest : SegsValid ss := fun v hv => hss v (List.mem_cons_of_mem _ hv)
    have hc : 0 ≤ 2 * lam * s.2 := by have := hs.2; positivity
    have hmeas := measurable_segKap (s :: ss) tail
    have hk0 : ∀ t, 0 ≤ t → 0 ≤ segKap (s :: ss) tail t := fun t ht =>
      segKap_nonneg hss htail ht
    unfold rootK
    rw [← intervalIntegral.integral_interval_add_Ioi' (b := s.1)
      (intervalIntegrable_integrand hlam hmeas hk0 hs.1)
      (integrableOn_integrand hlam hmeas hk0 s.1 hs.1)]
    have h1 : ∫ t in (0 : ℝ)..s.1, Real.exp (-t) * Real.exp (-(2 * lam) * segKap (s :: ss) tail t) =
        ∫ t in (0 : ℝ)..s.1, Real.exp (-(1 + 2 * lam * s.2) * t) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hs.1] at ht
      simp only [segKap, ite_eq_left ht.2]
      rw [← Real.exp_add]; congr 1; ring
    have h2 : ∫ t in Ioi s.1, Real.exp (-t) * Real.exp (-(2 * lam) * segKap (s :: ss) tail t) =
        Real.exp (-(1 + 2 * lam * s.2) * s.1) * rootK lam (segKap ss tail) := by
      unfold rootK
      rw [← integral_const_mul]
      have e := integral_Ioi_comp_add
        (fun t => Real.exp (-t) * Real.exp (-(2 * lam) * segKap (s :: ss) tail t)) 0 s.1
      rw [zero_add] at e
      rw [← e]
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
      rw [segKap_shift hss tail (le_of_lt hu), ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [h1, h2, integral_exp_seg hc, ← rootPairF_eq_rootK hlam hrest htail]
    simp only [pairCoeffs]
    ring

theorem rootPair_eq_rootK {T : PairTree} (hT : T.Valid) {lam : ℝ} (hlam : 0 ≤ lam) :
    rootPair T lam = rootK lam (segKap T.rootSegs T.rootRate) :=
  rootPairF_eq_rootK hlam hT.segsR hT.2

/-- **The margin of a quartet with rates constant on segments, in integral form.** -/
theorem pairBound_eq_boundK {T : PairTree} (hT : T.Valid) {lam : ℝ} (hlam : 0 ≤ lam) :
    pairBound T lam = boundK T.balanced (∑ s, T.pend s) lam (segLength T.pop1) (segLength T.pop2)
      (segKap T.pop1 0) (segKap T.pop2 0) (segKap T.rootSegs T.rootRate) := by
  have a1 : (pairCoeffs lam T.pop1).1 = alphaK lam (segLength T.pop1) (segKap T.pop1 0) := by
    rw [pairCoeffs_fst, alphaK, segKap_length hT.segs1, mul_comm]
  have a2 : (pairCoeffs lam T.pop2).1 = alphaK lam (segLength T.pop2) (segKap T.pop2 0) := by
    rw [pairCoeffs_fst, alphaK, segKap_length hT.segs2, mul_comm]
  have b1 := pairCoeffs_snd_eq_betaK hlam hT.segs1
  have b2 := pairCoeffs_snd_eq_betaK hlam hT.segs2
  have k1 := segKap_length hT.segs1 0
  have k2 := segKap_length hT.segs2 0
  have hr := rootPair_eq_rootK hT hlam
  simp only [pairBound, boundK, pairU]
  cases T.balanced <;> simp only [a1, a2, b1, b2, k1, k2, hr]

end Caster.Hudson.PairUnit
