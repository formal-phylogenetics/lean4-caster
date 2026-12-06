module

public import Caster.Hudson.PairUnit.MarginLimit

/-!
# Approximating general rates by rates constant on segments

For a pair unit (`supp:hudson`) whose rate field is any locally integrable field:

* `segRateOf tail ss u`: the rate at the offset `u` along segments, `tail` above them;
  `segKap_eq_integral`: its integral is the integrated rate `segKap`.
* `cellSegs K h k m`: `m` cells of length `h` from `k h`, each with the mean rate of `K` (an
  integrated rate) over it; `segKap_cellSegs_close`: its integrated rate is within `2 ω` of `K`,
  `ω` a modulus of continuity of `K` at the scale `h`.
* `stepPop K x n`, `stepRoot K n`: the approximations of a population of length `x` and of the root
  population; `tendsto_segKap_stepPop`, `tendsto_segKap_stepRoot`: their integrated rates converge.
* `RateTree`: a quartet with any rates on its populations; `genBound`: its margin;
  `genBound_pos`: positive when the rates are positive and `pop1` has positive length.
* `stepTree R n`: the quartet with rates constant on segments approximating `R`;
  `tendsto_pairBound`: the margins of quartets whose integrated rates converge to those of `R`
  converge to `genBound R`; `tendsto_pairBound_stepTree`.
-/

@[expose] public noncomputable section

open Finset MeasureTheory Set Filter Topology

namespace Caster.Hudson.PairUnit

/-! ### Rates along segments -/

/-- The rate at the offset `u` along the segments `ss`, `tail` above them. -/
def segRateOf (tail : ℝ) : List Seg → ℝ → ℝ
  | [], _ => tail
  | s :: ss, u => if u < s.1 then s.2 else segRateOf tail ss (u - s.1)

theorem measurable_segRateOf (tail : ℝ) : ∀ ss : List Seg, Measurable (segRateOf tail ss)
  | [] => measurable_const
  | s :: ss => by
    simp only [segRateOf]
    exact Measurable.ite measurableSet_Iio measurable_const
      ((measurable_segRateOf tail ss).comp (measurable_id.sub_const _))

theorem abs_segRateOf_le (tail : ℝ) : ∀ (ss : List Seg) (u : ℝ),
    |segRateOf tail ss u| ≤ |tail| + (ss.map fun s => |s.2|).sum
  | [], u => by simp [segRateOf]
  | s :: ss, u => by
    simp only [segRateOf, List.map_cons, List.sum_cons]
    have hsum : 0 ≤ (ss.map fun s => |s.2|).sum := List.sum_nonneg fun x hx => by
      obtain ⟨s, -, rfl⟩ := List.mem_map.1 hx; exact abs_nonneg _
    split_ifs
    · linarith [abs_nonneg tail]
    · have := abs_segRateOf_le tail ss (u - s.1)
      linarith [abs_nonneg s.2]

theorem intervalIntegrable_segRateOf (tail : ℝ) (ss : List Seg) (a b : ℝ) :
    IntervalIntegrable (segRateOf tail ss) volume a b := by
  refine (intervalIntegrable_const (c := |tail| + (ss.map fun s => |s.2|).sum)).mono_fun'
    (measurable_segRateOf tail ss).aestronglyMeasurable (ae_of_all _ fun u => ?_)
  show ‖segRateOf tail ss u‖ ≤ _
  rw [Real.norm_eq_abs]
  exact abs_segRateOf_le tail ss u

/-- **The integrated rate is the integral of the rate.** -/
theorem segKap_eq_integral : ∀ {ss : List Seg}, SegsValid ss → ∀ (tail : ℝ) {t : ℝ}, 0 ≤ t →
    segKap ss tail t = ∫ u in (0 : ℝ)..t, segRateOf tail ss u
  | [], _, tail, t, _ => by simp [segKap, segRateOf, mul_comm]
  | s :: ss, hss, tail, t, ht => by
    have hs := hss s List.mem_cons_self
    have hrest : SegsValid ss := fun v hv => hss v (List.mem_cons_of_mem _ hv)
    have hae : ∀ c, c ≤ s.1 → ∫ u in (0 : ℝ)..c, segRateOf tail (s :: ss) u =
        ∫ u in (0 : ℝ)..c, s.2 := by
      intro c hc
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton s.1)] with u hu hmem
      simp only [segRateOf]
      have : u ≤ s.1 := by
        rcases le_total 0 c with h0 | h0
        · rw [uIoc_of_le h0] at hmem; linarith [hmem.2]
        · rw [uIoc_of_ge h0] at hmem; linarith [hmem.2]
      rw [ite_eq_left (lt_of_le_of_ne this (by simpa using hu))]
    simp only [segKap]
    split_ifs with h
    · rw [hae t h, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
    · have h := (not_le.1 h).le
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := s.1)
        (intervalIntegrable_segRateOf tail _ 0 s.1) (intervalIntegrable_segRateOf tail _ s.1 t),
        hae s.1 le_rfl, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
        segKap_eq_integral hrest tail (by linarith : 0 ≤ t - s.1)]
      congr 1
      · ring
      · have := intervalIntegral.integral_comp_add_right (segRateOf tail (s :: ss))
          (a := 0) (b := t - s.1) s.1
        rw [zero_add, sub_add_cancel] at this
        rw [← this]
        refine intervalIntegral.integral_congr fun v hv => ?_
        rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ t - s.1)] at hv
        simp only [segRateOf]
        rw [ite_eq_right (by linarith [hv.1]), add_sub_cancel_right]

/-! ### Cells with mean rates -/

/-- `m` cells of length `h` from `k h`, each with the mean rate of the integrated rate `K`. -/
def cellSegs (K : ℝ → ℝ) (h : ℝ) : ℕ → ℕ → List Seg
  | _, 0 => []
  | k, m + 1 => (h, (K ((k + 1 : ℝ) * h) - K ((k : ℝ) * h)) / h) :: cellSegs K h (k + 1) m

theorem segLength_cellSegs (K : ℝ → ℝ) (h : ℝ) : ∀ (k m : ℕ),
    segLength (cellSegs K h k m) = m * h
  | _, 0 => by simp [cellSegs, segLength]
  | k, m + 1 => by
    rw [cellSegs, segLength_cons, segLength_cellSegs K h (k + 1) m]
    push_cast; ring

theorem segsValid_cellSegs {K : ℝ → ℝ} (hK : Monotone K) {h : ℝ} (hh : 0 ≤ h) :
    ∀ (k m : ℕ), SegsValid (cellSegs K h k m)
  | _, 0 => by simp [cellSegs, SegsValid]
  | k, m + 1 => by
    intro s hs
    rw [cellSegs, List.mem_cons] at hs
    rcases hs with rfl | hs
    · refine ⟨hh, div_nonneg (sub_nonneg.2 (hK ?_)) hh⟩
      nlinarith
    · exact segsValid_cellSegs hK hh (k + 1) m s hs

/-- **The integrated rate of the cells is close to `K`.** -/
theorem segKap_cellSegs_close (K : ℝ → ℝ) {h : ℝ} (hh : 0 < h) {a b ω : ℝ}
    (hω : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, |u - v| ≤ h → |K u - K v| ≤ ω) (tail : ℝ) :
    ∀ (m k : ℕ) {t : ℝ}, 0 ≤ t → t ≤ m * h → a ≤ k * h → k * h + t + h ≤ b →
      |segKap (cellSegs K h k m) tail t - (K (k * h + t) - K (k * h))| ≤ 2 * ω
  | 0, k, t, ht0, htm, ha, hb => by
    have : t = 0 := by simp at htm; linarith
    subst this
    simp only [cellSegs, segKap, mul_zero, add_zero, sub_self, abs_zero]
    have := hω (k * h) ⟨ha, by linarith⟩ (k * h) ⟨ha, by linarith⟩ (by simp; linarith)
    simp at this; linarith
  | m + 1, k, t, ht0, htm, ha, hb => by
    have hω0 : 0 ≤ ω := (abs_nonneg _).trans
      (hω (k * h) ⟨ha, by linarith⟩ (k * h) ⟨ha, by linarith⟩ (by simp; linarith))
    have hkk : ((k + 1 : ℕ) : ℝ) * h = (k : ℝ) * h + h := by push_cast; ring
    simp only [cellSegs, segKap]
    split_ifs with hth
    · -- inside the first cell
      have e1 := hω ((k + 1 : ℝ) * h) ⟨by nlinarith, by nlinarith⟩ (k * h) ⟨ha, by nlinarith⟩
        (by rw [abs_of_nonneg (by nlinarith)]; nlinarith)
      have e2 := hω (k * h + t) ⟨by linarith, by linarith⟩ (k * h) ⟨ha, by linarith⟩
        (by rw [abs_of_nonneg (by linarith)]; linarith)
      have hr : |(K ((k + 1 : ℝ) * h) - K (k * h)) / h * t| ≤ ω := by
        rw [abs_mul, abs_div, abs_of_pos hh, abs_of_nonneg ht0]
        calc |K ((k + 1 : ℝ) * h) - K (k * h)| / h * t ≤ ω / h * h := by gcongr
          _ = ω := by field_simp
      calc |(K ((k + 1 : ℝ) * h) - K (k * h)) / h * t - (K (k * h + t) - K (k * h))|
          ≤ |(K ((k + 1 : ℝ) * h) - K (k * h)) / h * t| + |K (k * h + t) - K (k * h)| :=
            abs_sub _ _
        _ ≤ ω + ω := add_le_add hr e2
        _ = 2 * ω := by ring
    · -- the next cells
      have hth := not_le.1 hth
      have ih := segKap_cellSegs_close K hh hω tail m (k + 1) (t := t - h) (by linarith)
        (by push_cast at htm ⊢; nlinarith) (by rw [hkk]; linarith) (by rw [hkk]; linarith)
      rw [hkk] at ih
      have e : (k : ℝ) * h + h + (t - h) = k * h + t := by ring
      rw [e] at ih
      have hcast : ((k : ℝ) + 1) * h = (k : ℝ) * h + h := by ring
      rw [hcast]
      have : (K ((k : ℝ) * h + h) - K (k * h)) / h * h = K (k * h + h) - K (k * h) := by
        field_simp
      rw [this]
      calc |K (↑k * h + h) - K (↑k * h) + segKap (cellSegs K h (k + 1) m) tail (t - h) -
            (K (↑k * h + t) - K (↑k * h))|
          = |segKap (cellSegs K h (k + 1) m) tail (t - h) - (K (↑k * h + t) - K (↑k * h + h))| := by
            congr 1; ring
        _ ≤ 2 * ω := ih

/-- The approximation of a population of CU length `x` by `n + 1` cells. -/
def stepPop (K : ℝ → ℝ) (x : ℝ) (n : ℕ) : List Seg := cellSegs K (x / (n + 1)) 0 (n + 1)

/-- The approximation of the root population by `(n + 1)²` cells of length `1 / (n + 1)`. -/
def stepRoot (K : ℝ → ℝ) (n : ℕ) : List Seg := cellSegs K (1 / (n + 1)) 0 ((n + 1) * (n + 1))

theorem segLength_stepPop (K : ℝ → ℝ) (x : ℝ) (n : ℕ) : segLength (stepPop K x n) = x := by
  rw [stepPop, segLength_cellSegs]
  push_cast
  field_simp

/-- A uniform modulus of continuity at small scales. -/
private theorem modulus {K : ℝ → ℝ} (hK : Continuous K) (a b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, |u - v| ≤ δ → |K u - K v| ≤ ε := by
  have := (isCompact_Icc (a := a) (b := b)).uniformContinuousOn_of_continuous hK.continuousOn
  rw [Metric.uniformContinuousOn_iff_le] at this
  obtain ⟨δ, hδ, h⟩ := this ε hε
  exact ⟨δ, hδ, fun u hu v hv huv => by
    have := h u hu v hv (by rw [Real.dist_eq]; exact huv)
    rwa [Real.dist_eq] at this⟩

/-- **The integrated rates of the approximations of a population converge.** -/
theorem tendsto_segKap_stepPop {K : ℝ → ℝ} (hK : Continuous K) (hK0 : K 0 = 0) {x : ℝ}
    (hx : 0 ≤ x) (tail : ℝ) {t : ℝ} (ht0 : 0 ≤ t) (htx : t ≤ x) :
    Tendsto (fun n => segKap (stepPop K x n) tail t) atTop (𝓝 (K t)) := by
  rcases hx.lt_or_eq with hx | hx
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hmod⟩ := modulus hK 0 (2 * x) (ε := ε / 3) (by linarith)
    obtain ⟨N, hN⟩ := exists_nat_gt (x / δ)
    refine ⟨N, fun n hn => ?_⟩
    have hn1 : (0 : ℝ) < n + 1 := by positivity
    have hh : 0 < x / (n + 1) := div_pos hx hn1
    have hhδ : x / (n + 1) ≤ δ := by
      rw [div_le_iff₀ hn1]
      have : x / δ < n + 1 := by
        have : (N : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      rw [div_lt_iff₀ hδ] at this
      linarith
    have hh1 : x / (n + 1) ≤ x := div_le_self hx.le (by linarith)
    have := segKap_cellSegs_close K hh (a := 0) (b := 2 * x) (ω := ε / 3)
      (fun u hu v hv huv => hmod u hu v hv (huv.trans hhδ)) tail (n + 1) 0 (t := t) ht0
      (by push_cast; rw [mul_div_cancel₀ _ hn1.ne']; exact htx) (by simp)
      (by simp; linarith)
    simp only [Nat.cast_zero, zero_mul, zero_add, hK0, sub_zero] at this
    rw [Real.dist_eq]
    unfold stepPop
    linarith
  · subst hx
    have : t = 0 := le_antisymm htx ht0
    subst this
    have h0 : ∀ n, segKap (stepPop K 0 n) tail 0 = 0 := fun n => by
      simp [stepPop, cellSegs, segKap]
    simp only [h0, hK0]
    exact tendsto_const_nhds

/-- **The integrated rates of the approximations of the root population converge.** -/
theorem tendsto_segKap_stepRoot {K : ℝ → ℝ} (hK : Continuous K) (hK0 : K 0 = 0) (tail : ℝ)
    {t : ℝ} (ht0 : 0 ≤ t) :
    Tendsto (fun n => segKap (stepRoot K n) tail t) atTop (𝓝 (K t)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hmod⟩ := modulus hK 0 (t + 1) (ε := ε / 3) (by linarith)
  obtain ⟨N, hN⟩ := exists_nat_gt (max t (1 / δ))
  refine ⟨N, fun n hn => ?_⟩
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have hnN : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hh : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have hhδ : 1 / ((n : ℝ) + 1) ≤ δ := by
    rw [div_le_iff₀ hn1]
    have : 1 / δ < n + 1 := by linarith [le_max_right t (1 / δ)]
    rw [div_lt_iff₀ hδ] at this
    linarith
  have hh1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one hn1]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have htm : t ≤ (((n + 1) * (n + 1) : ℕ) : ℝ) * (1 / ((n : ℝ) + 1)) := by
    push_cast
    rw [show ((n : ℝ) + 1) * (n + 1) * (1 / (n + 1)) = n + 1 by field_simp]
    linarith [le_max_left t (1 / δ)]
  have := segKap_cellSegs_close K hh (a := 0) (b := t + 1) (ω := ε / 3)
    (fun u hu v hv huv => hmod u hu v hv (huv.trans hhδ)) tail ((n + 1) * (n + 1)) 0 (t := t)
    ht0 htm (by simp) (by rw [Nat.cast_zero, zero_mul, zero_add]; linarith)
  simp only [Nat.cast_zero, zero_mul, zero_add, hK0, sub_zero] at this
  rw [Real.dist_eq]
  unfold stepRoot
  linarith

/-! ### Quartets with any rates -/

/-- The integrated rate `∫₀ᵗ μ` of a rate `μ`. -/
def kapOf (mu : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, mu s

/-- **A quartet with any rates on its populations**: the shape and the SU lengths of the pendant
branches as in `PairTree`, the CU lengths `x1`, `x2` of `pop1` and `pop2`, and the rates along
`pop1`, `pop2` and the root population, as functions of the time since their bottoms. -/
structure RateTree where
  /-- `false`: the caterpillar; `true`: the balanced tree. -/
  balanced : Bool
  /-- The SU length of each pendant branch. -/
  pend : Fin 4 → ℝ
  /-- The CU length of `pop1`. -/
  x1 : ℝ
  /-- The CU length of `pop2`. -/
  x2 : ℝ
  /-- The rate along `pop1`. -/
  mu1 : ℝ → ℝ
  /-- The rate along `pop2`. -/
  mu2 : ℝ → ℝ
  /-- The rate along the root population. -/
  muR : ℝ → ℝ

/-- Nonnegative lengths, nonnegative and locally integrable rates. -/
structure RateTree.Valid (R : RateTree) : Prop where
  x1_nonneg : 0 ≤ R.x1
  x2_nonneg : 0 ≤ R.x2
  nonneg1 : ∀ t, 0 ≤ R.mu1 t
  nonneg2 : ∀ t, 0 ≤ R.mu2 t
  nonnegR : ∀ t, 0 ≤ R.muR t
  int1 : ∀ a b, IntervalIntegrable R.mu1 volume a b
  int2 : ∀ a b, IntervalIntegrable R.mu2 volume a b
  intR : ∀ a b, IntervalIntegrable R.muR volume a b

/-- **The margin of a quartet with any rates.** -/
def genBound (R : RateTree) (lam : ℝ) : ℝ :=
  boundK R.balanced (∑ s, R.pend s) lam R.x1 R.x2 (kapOf R.mu1) (kapOf R.mu2) (kapOf R.muR)

section Kap

variable {mu : ℝ → ℝ} (h0 : ∀ t, 0 ≤ mu t) (hi : ∀ a b, IntervalIntegrable mu volume a b)
include h0 hi

omit h0 in
theorem continuous_kapOf : Continuous (kapOf mu) :=
  intervalIntegral.continuous_primitive hi 0

theorem monotone_kapOf : Monotone (kapOf mu) := by
  intro s t hst
  have := intervalIntegral.integral_interval_sub_left (hi 0 t) (hi 0 s)
  have hnn : 0 ≤ ∫ u in s..t, mu u := intervalIntegral.integral_nonneg hst fun u _ => h0 u
  unfold kapOf
  linarith

omit h0 hi in
theorem kapOf_zero : kapOf mu 0 = 0 := by simp [kapOf]

theorem kapOf_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ kapOf mu t :=
  kapOf_zero (mu := mu) ▸ monotone_kapOf h0 hi ht

end Kap

/-- **The margin of a quartet with positive rates is positive.** -/
theorem genBound_pos {R : RateTree} (hR : R.Valid) {lam : ℝ} (hlam : 0 < lam) (hx1 : 0 < R.x1)
    (hpos : ∀ t ∈ Ioo 0 R.x1, 0 < R.mu1 t) : 0 < genBound R lam := by
  have c1 := continuous_kapOf hR.int1
  have c2 := continuous_kapOf hR.int2
  have cR := continuous_kapOf hR.intR
  refine boundK_pos _ _ hlam hR.x1_nonneg hR.x2_nonneg c1.measurable c2.measurable cR.measurable
    (fun t ht => kapOf_nonneg hR.nonneg1 hR.int1 ht)
    (fun t ht => kapOf_nonneg hR.nonneg2 hR.int2 ht)
    (fun t ht => kapOf_nonneg hR.nonnegR hR.intR ht)
    (fun t _ ht => monotone_kapOf hR.nonneg1 hR.int1 ht)
    (fun t _ ht => monotone_kapOf hR.nonneg2 hR.int2 ht) c1.continuousWithinAt ?_
  rw [kapOf_zero]
  exact intervalIntegral.intervalIntegral_pos_of_pos_on (hR.int1 0 R.x1) hpos hx1

/-- **The margins converge** when the integrated rates of quartets with rates constant on
segments converge to those of `R`, with the same shape, pendants and lengths. -/
theorem tendsto_pairBound {T : ℕ → PairTree} (hT : ∀ n, (T n).Valid) {R : RateTree}
    (hR : R.Valid) {lam : ℝ} (hlam : 0 ≤ lam) (hbal : ∀ n, (T n).balanced = R.balanced)
    (hpend : ∀ n, ∑ s, (T n).pend s = ∑ s, R.pend s)
    (hl1 : ∀ n, segLength (T n).pop1 = R.x1) (hl2 : ∀ n, segLength (T n).pop2 = R.x2)
    (hc1 : ∀ t, 0 ≤ t → t ≤ R.x1 →
      Tendsto (fun n => segKap (T n).pop1 0 t) atTop (𝓝 (kapOf R.mu1 t)))
    (hc2 : ∀ t, 0 ≤ t → t ≤ R.x2 →
      Tendsto (fun n => segKap (T n).pop2 0 t) atTop (𝓝 (kapOf R.mu2 t)))
    (hcR : ∀ t, 0 < t →
      Tendsto (fun n => segKap (T n).rootSegs (T n).rootRate t) atTop (𝓝 (kapOf R.muR t))) :
    Tendsto (fun n => pairBound (T n) lam) atTop (𝓝 (genBound R lam)) := by
  have e : ∀ n, pairBound (T n) lam = boundK R.balanced (∑ s, R.pend s) lam R.x1 R.x2
      (segKap (T n).pop1 0) (segKap (T n).pop2 0) (segKap (T n).rootSegs (T n).rootRate) := by
    intro n
    rw [pairBound_eq_boundK (hT n) hlam, hbal n, hpend n, hl1 n, hl2 n]
  simp only [e]
  exact tendsto_boundK _ _ hlam hR.x1_nonneg hR.x2_nonneg (fun n => measurable_segKap _ _)
    (fun n => measurable_segKap _ _) (fun n => measurable_segKap _ _)
    (fun n t ht => segKap_nonneg (hT n).segs1 le_rfl ht)
    (fun n t ht => segKap_nonneg (hT n).segs2 le_rfl ht)
    (fun n t ht => segKap_nonneg (hT n).segsR (hT n).2 ht) hc1 hc2 hcR

/-- **The quartet with rates constant on segments approximating `R`.** -/
def stepTree (R : RateTree) (n : ℕ) : PairTree where
  balanced := R.balanced
  pend := R.pend
  pop1 := stepPop (kapOf R.mu1) R.x1 n
  pop2 := stepPop (kapOf R.mu2) R.x2 n
  rootSegs := stepRoot (kapOf R.muR) n
  rootRate := 0

theorem stepTree_valid {R : RateTree} (hR : R.Valid) (n : ℕ) : (stepTree R n).Valid := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have v1 : SegsValid (stepPop (kapOf R.mu1) R.x1 n) :=
    segsValid_cellSegs (monotone_kapOf hR.nonneg1 hR.int1) (div_nonneg hR.x1_nonneg hn.le) _ _
  have v2 : SegsValid (stepPop (kapOf R.mu2) R.x2 n) :=
    segsValid_cellSegs (monotone_kapOf hR.nonneg2 hR.int2) (div_nonneg hR.x2_nonneg hn.le) _ _
  have vR : SegsValid (stepRoot (kapOf R.muR) n) :=
    segsValid_cellSegs (monotone_kapOf hR.nonnegR hR.intR) (by positivity) _ _
  refine ⟨fun s hs => ?_, le_rfl⟩
  simp only [stepTree, List.mem_append] at hs
  rcases hs with (hs | hs) | hs
  · exact v1 s hs
  · exact v2 s hs
  · exact vR s hs

/-- **The margins of the approximations converge to the margin of `R`.** -/
theorem tendsto_pairBound_stepTree {R : RateTree} (hR : R.Valid) {lam : ℝ} (hlam : 0 ≤ lam) :
    Tendsto (fun n => pairBound (stepTree R n) lam) atTop (𝓝 (genBound R lam)) :=
  tendsto_pairBound (stepTree_valid hR) hR hlam (fun _ => rfl) (fun _ => rfl)
    (fun _ => segLength_stepPop _ _ _) (fun _ => segLength_stepPop _ _ _)
    (fun _ ht0 ht => tendsto_segKap_stepPop (continuous_kapOf hR.int1) kapOf_zero
      hR.x1_nonneg 0 ht0 ht)
    (fun _ ht0 ht => tendsto_segKap_stepPop (continuous_kapOf hR.int2) kapOf_zero
      hR.x2_nonneg 0 ht0 ht)
    (fun _ ht => tendsto_segKap_stepRoot (continuous_kapOf hR.intR) kapOf_zero 0
      ht.le)

end Caster.Hudson.PairUnit
