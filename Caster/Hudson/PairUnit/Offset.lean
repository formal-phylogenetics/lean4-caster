module

public import Caster.Hudson.PairUnit.Generator
public import Caster.Hudson.PairUnit.Premise
public import Phylogenetics.ForMathlib.Probability.Distributions.Exponential

/-!
# The transfer of a population from an offset, and its first step

For a pair unit (`supp:hudson`):

* `measurable_segRateD`, `intervalIntegrable_segRateD`: the rate along segments is measurable and
  bounded.
* `remOp A lam R ss u f`: the transfer of a population cut into the segments `ss`, from the offset
  `u` above its bottom to its top; `remOp_zero`: from the bottom it is `popOp`; `remOp_of_le`: from
  the top or above, the identity.
* `lintegral_segOp_firstJump`: the first jump of a segment against a clock of rate `Λ ≥ 6 + 2 R`,
  as a lower integral against the exponential law of rate `Λ`, the killing a factor during the
  holding time (`segOp_firstJump`).
* `remOp_firstStep`: the first step of `remOp` against such a clock, the killing a factor during
  the holding time; by `lintegral_segOp_firstJump` on the segment of `u`, by induction on the
  segments above it and the memorylessness of the clock. `remOp_firstStep_until`: the same up to
  a horizon `a` in the population, from which the chain goes on by `remOp` at `a`.
* `rootVal_firstStep`, `rootRem_firstStep`: the same for the root population, its segments `ss`
  then the rate `d` above them, with `rootVal` above, from any offset.
* `rootFun T lam R b u`: the root population of `T` from the offset `u`, with its first step
  `rootFun_firstStep`, and up to a horizon, `rootFun_firstStep_until`; `rootFun_lump`: with one
  pair merged in both, two configurations that agree on the other pair have the same value
  (Lemma C, `remOp_lump`); `rootFun_merged`, `rootFun_lam_zero`: it is `1` once both pairs have
  merged, and when nothing is killed (`remOp_one_of_unkilled`).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace Caster.Hudson.PairUnit

/-! ### Rates along segments -/

theorem measurable_segRateD (tail : ℝ) : ∀ ss : List Seg, Measurable (segRateD tail ss)
  | [] => measurable_const
  | s :: ss => by
    simp only [segRateD]
    exact Measurable.ite measurableSet_Iio measurable_const
      ((measurable_segRateD tail ss).comp (measurable_id.sub_const _))

theorem abs_segRateD_le (tail : ℝ) : ∀ (ss : List Seg) (u : ℝ),
    |segRateD tail ss u| ≤ |tail| + (ss.map fun s => |s.2|).sum
  | [], u => by simp [segRateD]
  | s :: ss, u => by
    simp only [segRateD, List.map_cons, List.sum_cons]
    have hsum : 0 ≤ (ss.map fun s => |s.2|).sum := List.sum_nonneg fun x hx => by
      obtain ⟨s, -, rfl⟩ := List.mem_map.1 hx; exact abs_nonneg _
    split_ifs
    · linarith [abs_nonneg tail]
    · have := abs_segRateD_le tail ss (u - s.1)
      linarith [abs_nonneg s.2]

theorem intervalIntegrable_segRateD (tail : ℝ) (ss : List Seg) (a b : ℝ) :
    IntervalIntegrable (segRateD tail ss) volume a b := by
  refine (intervalIntegrable_const (c := |tail| + (ss.map fun s => |s.2|).sum)).mono_fun'
    (measurable_segRateD tail ss).aestronglyMeasurable (ae_of_all _ fun u => ?_)
  show ‖segRateD tail ss u‖ ≤ _
  rw [Real.norm_eq_abs]
  exact abs_segRateD_le tail ss u

theorem segRateD_nonneg {tail : ℝ} (htail : 0 ≤ tail) :
    ∀ {ss : List Seg}, SegsValid ss → ∀ u, 0 ≤ segRateD tail ss u
  | [], _, _ => htail
  | s :: ss, hss, u => by
    simp only [segRateD]
    split_ifs
    · exact (hss s (List.mem_cons_self ..)).2
    · exact segRateD_nonneg htail (fun t ht => hss t (List.mem_cons_of_mem _ ht)) _

theorem segRateD_cons_of_lt {d : ℝ} {s : Seg} {ss : List Seg} {h : ℝ} (hh : h < s.1) :
    segRateD d (s :: ss) h = s.2 := by
  rw [segRateD, ite_eq_left hh]

theorem segRateD_cons_of_le {d : ℝ} {s : Seg} {ss : List Seg} {h : ℝ} (hh : s.1 ≤ h) :
    segRateD d (s :: ss) h = segRateD d ss (h - s.1) := by
  rw [segRateD, ite_eq_right (not_lt.2 hh)]

private theorem segsValid_tail {s : Seg} {ss : List Seg} (hss : SegsValid (s :: ss)) :
    SegsValid ss :=
  fun t ht => hss t (List.mem_cons_of_mem _ ht)

private theorem segLength_nonneg_of {ss : List Seg} (hss : SegsValid ss) : 0 ≤ segLength ss :=
  List.sum_nonneg fun x hx => by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
    exact (hss s hs).1

/-- Above the segments, the rate is the one beyond them. -/
theorem segRateD_of_le {d : ℝ} : ∀ {ss : List Seg}, SegsValid ss → ∀ {h : ℝ},
    segLength ss ≤ h → segRateD d ss h = d
  | [], _, _, _ => rfl
  | s :: ss, hss, h, hh => by
    have hL := segLength_nonneg_of (segsValid_tail hss)
    rw [segLength_cons] at hh
    rw [segRateD_cons_of_le (by linarith)]
    exact segRateD_of_le (segsValid_tail hss) (by linarith)

/-- Along the segments, the rate does not depend on the one beyond them. -/
theorem segRateD_indep {d d' : ℝ} : ∀ {ss : List Seg} {h : ℝ}, 0 ≤ h → h < segLength ss →
    segRateD d ss h = segRateD d' ss h
  | [], h, h0, hh => by
    simp [segLength] at hh
    linarith
  | s :: ss, h, h0, hh => by
    by_cases hs : h < s.1
    · rw [segRateD_cons_of_lt hs, segRateD_cons_of_lt hs]
    · rw [segRateD_cons_of_le (not_lt.1 hs), segRateD_cons_of_le (not_lt.1 hs)]
      rw [segLength_cons] at hh
      exact segRateD_indep (by linarith [not_lt.1 hs]) (by linarith)

private theorem ae_ne_real (v : ℝ) : ∀ᵐ h ∂(volume : Measure ℝ), h ≠ v := by
  rw [ae_iff]
  simp [measure_singleton]

theorem integral_segRateD_head {d : ℝ} {s : Seg} {ss : List Seg} {u v : ℝ} (huv : u ≤ v)
    (hv : v ≤ s.1) : ∫ h in u..v, segRateD d (s :: ss) h = s.2 * (v - u) := by
  rw [intervalIntegral.integral_congr_ae (g := fun _ => s.2) ?_, intervalIntegral.integral_const,
    smul_eq_mul, mul_comm]
  filter_upwards [ae_ne_real v] with h hne hh
  rw [uIoc_of_le huv] at hh
  exact segRateD_cons_of_lt ((lt_of_le_of_ne hh.2 hne).trans_le hv)

theorem integral_segRateD_tail {d : ℝ} {s : Seg} {ss : List Seg} {v v' : ℝ} (hv : s.1 ≤ v)
    (hv' : s.1 ≤ v') :
    ∫ h in v..v', segRateD d (s :: ss) h = ∫ h in (v - s.1)..(v' - s.1), segRateD d ss h := by
  rw [← intervalIntegral.integral_comp_sub_right (segRateD d ss) s.1]
  exact intervalIntegral.integral_congr fun h hh => segRateD_cons_of_le ((le_inf hv hv').trans hh.1)

theorem integral_segRateD_above {d : ℝ} {ss : List Seg} (hss : SegsValid ss) {v v' : ℝ}
    (hv : segLength ss ≤ v) (hv' : segLength ss ≤ v') :
    ∫ h in v..v', segRateD d ss h = d * (v' - v) := by
  rw [intervalIntegral.integral_congr (g := fun _ => d)
    fun h hh => segRateD_of_le hss ((le_inf hv hv').trans hh.1), intervalIntegral.integral_const,
    smul_eq_mul, mul_comm]

theorem integral_segRateD_indep {d d' : ℝ} {ss : List Seg} {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hv : v ≤ segLength ss) :
    ∫ h in u..v, segRateD d ss h = ∫ h in u..v, segRateD d' ss h := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_ne_real v] with h hne hh
  rw [uIoc_of_le huv] at hh
  exact segRateD_indep (hu.trans hh.1.le) ((lt_of_le_of_ne hh.2 hne).trans_le hv)

/-! ### The jumps against a clock -/

variable {A : Finset (Fin 4)} {lam R : ℝ}

theorem jumpAvg_mem (hR : 0 ≤ R) {Λ : ℝ} (hΛ : 6 + 2 * R ≤ Λ) {g : Cfg → ℝ}
    (hg : ∀ b, 0 ≤ g b ∧ g b ≤ 1) (b : Cfg) :
    0 ≤ jumpAvg A R Λ g b ∧ jumpAvg A R Λ g b ≤ 1 := by
  have hΛ0 : 0 < Λ := by linarith
  have hM : ((mergePairs A b).card : ℝ) ≤ 6 := by exact_mod_cast card_mergePairs_le A b
  have hS : ((splitLabels A b).card : ℝ) ≤ 2 := by exact_mod_cast card_splitLabels_le A b
  have s1 : 0 ≤ ∑ p ∈ mergePairs A b, g (mergeCfg b p) :=
    Finset.sum_nonneg fun p _ => (hg _).1
  have s1' : ∑ p ∈ mergePairs A b, g (mergeCfg b p) ≤ (mergePairs A b).card := by
    have := Finset.sum_le_sum (s := mergePairs A b) (f := fun p => g (mergeCfg b p))
      (g := fun _ => (1 : ℝ)) fun p _ => (hg _).2
    simpa using this
  have s2 : 0 ≤ ∑ l ∈ splitLabels A b, g (splitCfg b l) :=
    Finset.sum_nonneg fun l _ => (hg _).1
  have s2' : ∑ l ∈ splitLabels A b, g (splitCfg b l) ≤ (splitLabels A b).card := by
    have := Finset.sum_le_sum (s := splitLabels A b) (f := fun l => g (splitCfg b l))
      (g := fun _ => (1 : ℝ)) fun l _ => (hg _).2
    simpa using this
  have hq : 0 ≤ Λ - ((mergePairs A b).card + R * (splitLabels A b).card) := by nlinarith
  have hgb := hg b
  have t1 := mul_le_mul_of_nonneg_left s2' hR
  have t2 := mul_nonneg hR s2
  have t3 := mul_nonneg hq hgb.1
  have t4 := mul_le_of_le_one_right hq hgb.2
  unfold jumpAvg
  constructor
  · exact div_nonneg (by linarith) hΛ0.le
  · rw [div_le_one hΛ0]
    linarith

theorem measurable_jumpAvg {α : Type*} [MeasurableSpace α] {Λ : ℝ} {G : α → Cfg → ℝ}
    (hG : ∀ b, Measurable fun w => G w b) (b : Cfg) :
    Measurable fun w => jumpAvg A R Λ (G w) b := by
  unfold jumpAvg
  exact (((Finset.measurable_sum _ fun p _ => hG _).add
    (measurable_const.mul (Finset.measurable_sum _ fun l _ => hG _))).add
      (measurable_const.mul (hG b))).div_const _

theorem continuous_jumpAvg {Λ : ℝ} {G : ℝ → Cfg → ℝ} (hG : ∀ b, Continuous fun w => G w b)
    (b : Cfg) : Continuous fun w => jumpAvg A R Λ (G w) b := by
  unfold jumpAvg
  exact (((continuous_finsetSum _ fun p _ => hG _).add
    (continuous_const.mul (continuous_finsetSum _ fun l _ => hG _))).add
      (continuous_const.mul (hG b))).div_const _

/-! ### Lower integrals against an exponential clock -/

theorem lintegral_split {μ : Measure ℝ} {F : ℝ → ℝ≥0∞} (hF : Measurable F) (a : ℝ) :
    ∫⁻ w, F w ∂μ = ∫⁻ w, (Iio a).indicator F w ∂μ + ∫⁻ w, (Ici a).indicator F w ∂μ := by
  rw [← lintegral_add_left (hF.indicator measurableSet_Iio)]
  congr 1
  funext w
  rw [← compl_Iio, indicator_self_add_compl_apply]

theorem lintegral_Ici_expMeasure_of_const {Λ : ℝ} (hΛ : 0 < Λ) {a : ℝ} (ha : 0 ≤ a)
    {F : ℝ → ℝ≥0∞} (hF : Measurable F) {C : ℝ≥0∞} (hC : ∀ w, 0 ≤ w → F (a + w) = C) :
    ∫⁻ w, (Ici a).indicator F w ∂expMeasure Λ = ENNReal.ofReal (Real.exp (-(Λ * a))) * C := by
  have := isProbabilityMeasure_expMeasure hΛ
  rw [lintegral_indicator_Ici_expMeasure hΛ ha hF,
    lintegral_congr_ae (g := fun _ => C) ((ae_nonneg_expMeasure Λ).mono fun w hw => hC w hw),
    lintegral_const, measure_univ, mul_one]

/-! ### Segments -/

theorem segOp_length_zero (K : Finset (Fin 4)) (c : ℝ) (f : Cfg → ℝ) :
    segOp A K R c 0 f = f := by
  funext b
  unfold segOp
  rw [mul_zero, tsum_eq_single 0 fun n hn => by simp [poissonW, zero_pow hn]]
  simp [poissonW]

theorem segOp_mem {K : Finset (Fin 4)} {c x : ℝ} (hR : 0 ≤ R) (hc : 0 ≤ c) (hx : 0 ≤ x)
    {f : Cfg → ℝ} (hf : ∀ b, 0 ≤ f b ∧ f b ≤ 1) (b : Cfg) :
    0 ≤ segOp A K R c x f b ∧ segOp A K R c x f b ≤ 1 :=
  ⟨segOp_nonneg hR hc hx (fun b => (hf b).1) b, segOp_le_one hR hc hx (fun b => (hf b).2) b⟩

theorem popOp_mem (hlam : 0 ≤ lam) (hR : 0 ≤ R) {ss : List Seg} (hss : SegsValid ss)
    {f : Cfg → ℝ} (hf : ∀ b, 0 ≤ f b ∧ f b ≤ 1) (b : Cfg) :
    0 ≤ popOp A lam R ss f b ∧ popOp A lam R ss f b ≤ 1 := by
  rw [popOp_eq_popOpK]
  exact ⟨popOpK_nonneg hlam hR hss (fun b => (hf b).1) b,
    popOpK_le_one hlam hR hss (fun b => (hf b).2) b⟩

/-- **The first jump of a segment against a clock** of rate `Λ ≥ 6 + 2 R`, as a lower integral
against the exponential law: the clock rings at `w`; before the top `x`, the chain jumps by
`jumpAvg`, the killing `e^{-c · apart K b · w}` a factor; after it, the chain has crossed the
segment. -/
theorem lintegral_segOp_firstJump {K : Finset (Fin 4)} {c Λ x : ℝ} (hR : 0 ≤ R) (hc : 0 ≤ c)
    (hx : 0 ≤ x) (hΛ : 6 + 2 * R ≤ Λ) {g : Cfg → ℝ} (hg : ∀ b, 0 ≤ g b ∧ g b ≤ 1) (b : Cfg) :
    ENNReal.ofReal (segOp A K R c x g b) =
      ∫⁻ w, (if w < x then
          ENNReal.ofReal (Real.exp (-(c * apart K b * w)) *
            jumpAvg A R Λ (segOp A K R c (x - w) g) b)
        else ENNReal.ofReal (Real.exp (-(c * apart K b * x)) * g b)) ∂expMeasure Λ := by
  have hΛ0 : 0 < Λ := by linarith
  have := isProbabilityMeasure_expMeasure hΛ0
  have hk0 : 0 ≤ c * (apart K b : ℝ) := mul_nonneg hc (Nat.cast_nonneg _)
  have hJc : Continuous fun t => jumpAvg A R Λ (segOp A K R c t g) b :=
    continuous_jumpAvg (fun b' => continuous_segOp_apply hR hc g b') b
  have hJm : ∀ t, 0 ≤ t → 0 ≤ jumpAvg A R Λ (segOp A K R c t g) b ∧
      jumpAvg A R Λ (segOp A K R c t g) b ≤ 1 :=
    fun t ht => jumpAvg_mem hR hΛ (fun b' => segOp_mem hR hc ht hg b') b
  set k := c * (apart K b : ℝ) with hk
  set ψ1 : ℝ → ℝ := fun w => Real.exp (-(k * w)) * jumpAvg A R Λ (segOp A K R c (x - w) g) b
    with hψ1
  set C : ℝ := Real.exp (-(k * x)) * g b with hC
  have hψ1c : Continuous ψ1 :=
    (Real.continuous_exp.comp (continuous_neg.comp (continuous_const.mul continuous_id))).mul
      (hJc.comp (continuous_const.sub continuous_id))
  have hexp : ∀ w, 0 ≤ w → Real.exp (-(k * w)) ≤ 1 := fun w hw =>
    Real.exp_le_one_iff.2 (by nlinarith)
  have hC0 : 0 ≤ C ∧ C ≤ 1 := by
    have := hexp x hx
    have hgb := hg b
    exact ⟨mul_nonneg (Real.exp_pos _).le hgb.1, by nlinarith [Real.exp_pos (-(k * x))]⟩
  have hψ1b : ∀ w, 0 ≤ w → w ≤ x → 0 ≤ ψ1 w ∧ ψ1 w ≤ 1 := fun w hw hwx => by
    have := hexp w hw
    have hj := hJm (x - w) (by linarith)
    exact ⟨mul_nonneg (Real.exp_pos _).le hj.1, by nlinarith [Real.exp_pos (-(k * w))]⟩
  have e1 : ∀ w, (if w < x then ENNReal.ofReal (Real.exp (-(k * w)) *
      jumpAvg A R Λ (segOp A K R c (x - w) g) b) else ENNReal.ofReal C) =
      ENNReal.ofReal ((Iio x).indicator ψ1 w + (Ici x).indicator (fun _ => C) w) := by
    intro w
    by_cases hw : w < x
    · rw [ite_eq_left hw, indicator_of_mem (show w ∈ Iio x from hw),
        indicator_of_notMem (show w ∉ Ici x from not_le.2 hw), add_zero]
    · rw [ite_eq_right hw, indicator_of_notMem (show w ∉ Iio x from hw),
        indicator_of_mem (show w ∈ Ici x from not_lt.1 hw), zero_add]
  have hint1 : Integrable ((Iio x).indicator ψ1) (expMeasure Λ) := by
    refine (integrable_const (1 : ℝ)).mono' (hψ1c.measurable.indicator
      measurableSet_Iio).aestronglyMeasurable ?_
    filter_upwards [ae_nonneg_expMeasure Λ] with w hw
    by_cases hwx : w < x
    · rw [indicator_of_mem (show w ∈ Iio x from hwx), Real.norm_eq_abs,
        abs_of_nonneg (hψ1b w hw hwx.le).1]
      exact (hψ1b w hw hwx.le).2
    · rw [indicator_of_notMem (show w ∉ Iio x from hwx)]
      simp
  have hint2 : Integrable ((Ici x).indicator fun _ => C) (expMeasure Λ) :=
    (integrable_const C).indicator measurableSet_Ici
  have hnn : 0 ≤ᵐ[expMeasure Λ] fun w => (Iio x).indicator ψ1 w + (Ici x).indicator
      (fun _ => C) w := by
    filter_upwards [ae_nonneg_expMeasure Λ] with w hw
    by_cases hwx : w < x
    · rw [indicator_of_mem (show w ∈ Iio x from hwx),
        indicator_of_notMem (show w ∉ Ici x from not_le.2 hwx), add_zero]
      exact (hψ1b w hw hwx.le).1
    · rw [indicator_of_notMem (show w ∉ Iio x from hwx),
        indicator_of_mem (show w ∈ Ici x from not_lt.1 hwx), zero_add]
      exact hC0.1
  rw [lintegral_congr e1, ← ofReal_integral_eq_lintegral_ofReal (f := fun w =>
    (Iio x).indicator ψ1 w + (Ici x).indicator (fun _ => C) w) (hint1.add hint2) hnn]
  congr 1
  rw [integral_add hint1 hint2, integral_indicator_const C measurableSet_Ici,
    expMeasure_real_Ici hΛ0 hx, integral_expMeasure hΛ0]
  have e2 : (fun w => Λ * Real.exp (-(Λ * w)) * (Iio x).indicator ψ1 w) =
      (Iio x).indicator (fun w => Λ * Real.exp (-(Λ * w)) * ψ1 w) := by
    funext w
    by_cases hw : w < x
    · rw [indicator_of_mem (show w ∈ Iio x from hw), indicator_of_mem (show w ∈ Iio x from hw)]
    · rw [indicator_of_notMem (show w ∉ Iio x from hw),
        indicator_of_notMem (show w ∉ Iio x from hw), mul_zero]
  rw [e2, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx,
    segOp_firstJump hR hc hx hΛ g b, ← hk, add_comm, smul_eq_mul]
  congr 1
  · refine intervalIntegral.integral_congr fun w _ => ?_
    simp only [ψ1]
    rw [show -(Λ + k) * w = -(Λ * w) + -(k * w) by ring, Real.exp_add]
    ring
  · simp only [C]
    rw [show -(Λ + k) * x = -(Λ * x) + -(k * x) by ring, Real.exp_add]
    ring

/-! ### The transfer from an offset -/

/-- The transfer of a population from the offset `u` to the end of its segments. -/
def remOp (A : Finset (Fin 4)) (lam R : ℝ) : List Seg → ℝ → (Cfg → ℝ) → Cfg → ℝ
  | [], _, f => f
  | s :: ss, u, f => if u < s.1 then segOp A A R (lam * s.2) (s.1 - u) (popOp A lam R ss f)
      else remOp A lam R ss (u - s.1) f

theorem remOp_cons_of_lt {s : Seg} {ss : List Seg} {u : ℝ} (hu : u < s.1) (f : Cfg → ℝ) :
    remOp A lam R (s :: ss) u f = segOp A A R (lam * s.2) (s.1 - u) (popOp A lam R ss f) := by
  rw [remOp, ite_eq_left hu]

theorem remOp_cons_of_le {s : Seg} {ss : List Seg} {u : ℝ} (hu : s.1 ≤ u) (f : Cfg → ℝ) :
    remOp A lam R (s :: ss) u f = remOp A lam R ss (u - s.1) f := by
  rw [remOp, ite_eq_right (not_lt.2 hu)]

/-- From the bottom, the transfer is that of the population. -/
theorem remOp_zero : ∀ {ss : List Seg}, SegsValid ss → ∀ f : Cfg → ℝ,
    remOp A lam R ss 0 f = popOp A lam R ss f
  | [], _, _ => rfl
  | s :: ss, hss, f => by
    rcases (hss s (List.mem_cons_self ..)).1.lt_or_eq with hs | hs
    · rw [remOp_cons_of_lt hs, sub_zero, popOp]
    · rw [remOp_cons_of_le hs.ge, popOp, ← hs, sub_zero, segOp_length_zero]
      exact remOp_zero (segsValid_tail hss) f

/-- From the top or above, the transfer is the identity. -/
theorem remOp_of_le : ∀ {ss : List Seg}, SegsValid ss → ∀ {u : ℝ}, segLength ss ≤ u →
    ∀ f : Cfg → ℝ, remOp A lam R ss u f = f
  | [], _, _, _, _ => rfl
  | s :: ss, hss, u, hu, f => by
    have hL := segLength_nonneg_of (segsValid_tail hss)
    rw [segLength_cons] at hu
    rw [remOp_cons_of_le (by linarith)]
    exact remOp_of_le (segsValid_tail hss) (by linarith) f

theorem remOp_mem (hlam : 0 ≤ lam) (hR : 0 ≤ R) : ∀ {ss : List Seg}, SegsValid ss → ∀ (u : ℝ)
    {f : Cfg → ℝ}, (∀ b, 0 ≤ f b ∧ f b ≤ 1) → ∀ b,
      0 ≤ remOp A lam R ss u f b ∧ remOp A lam R ss u f b ≤ 1
  | [], _, _, _, hf, b => hf b
  | s :: ss, hss, u, f, hf, b => by
    have hs := hss s (List.mem_cons_self ..)
    by_cases hu : u < s.1
    · rw [remOp_cons_of_lt hu]
      exact segOp_mem hR (mul_nonneg hlam hs.2) (by linarith)
        (popOp_mem hlam hR (segsValid_tail hss) hf) b
    · rw [remOp_cons_of_le (not_lt.1 hu)]
      exact remOp_mem hlam hR (segsValid_tail hss) _ hf b

theorem remOp_nonneg (hlam : 0 ≤ lam) (hR : 0 ≤ R) {ss : List Seg} (hss : SegsValid ss)
    (u : ℝ) {f : Cfg → ℝ} (hf : ∀ b, 0 ≤ f b ∧ f b ≤ 1) (b : Cfg) :
    0 ≤ remOp A lam R ss u f b :=
  (remOp_mem hlam hR hss u hf b).1

theorem remOp_le_one (hlam : 0 ≤ lam) (hR : 0 ≤ R) {ss : List Seg} (hss : SegsValid ss)
    (u : ℝ) {f : Cfg → ℝ} (hf : ∀ b, 0 ≤ f b ∧ f b ≤ 1) (b : Cfg) :
    remOp A lam R ss u f b ≤ 1 :=
  (remOp_mem hlam hR hss u hf b).2

theorem measurable_remOp (hlam : 0 ≤ lam) (hR : 0 ≤ R) : ∀ {ss : List Seg}, SegsValid ss →
    ∀ (f : Cfg → ℝ) (b : Cfg), Measurable fun u => remOp A lam R ss u f b
  | [], _, _, _ => measurable_const
  | s :: ss, hss, f, b => by
    have hs := hss s (List.mem_cons_self ..)
    have e : (fun u => remOp A lam R (s :: ss) u f b) = fun u => if u < s.1 then
        segOp A A R (lam * s.2) (s.1 - u) (popOp A lam R ss f) b
        else remOp A lam R ss (u - s.1) f b := by
      funext u
      by_cases hu : u < s.1
      · rw [remOp_cons_of_lt hu, ite_eq_left hu]
      · rw [remOp_cons_of_le (not_lt.1 hu), ite_eq_right hu]
    rw [e]
    exact Measurable.ite measurableSet_Iio
      ((continuous_segOp_apply hR (mul_nonneg hlam hs.2) _ b).measurable.comp
        (measurable_const.sub measurable_id))
      ((measurable_remOp hlam hR (segsValid_tail hss) f b).comp (measurable_id.sub_const _))

/-! ### The first step from an offset -/

theorem measurable_offsetIntegrand (hlam : 0 ≤ lam) (hR : 0 ≤ R) {ss : List Seg}
    (hss : SegsValid ss) {d Λ u L : ℝ} (κ : ℝ) (f : Cfg → ℝ) (b : Cfg) (C : ℝ≥0∞) :
    Measurable fun w : ℝ => if u + w < L then
      ENNReal.ofReal (Real.exp (-(κ * ∫ h in u..u + w, segRateD d ss h)) *
        jumpAvg A R Λ (remOp A lam R ss (u + w) f) b) else C := by
  refine Measurable.ite (measurableSet_lt (measurable_const.add measurable_id) measurable_const)
    (ENNReal.measurable_ofReal.comp (Measurable.mul ?_ ?_)) measurable_const
  · exact (Real.continuous_exp.comp (continuous_neg.comp (continuous_const.mul
      ((intervalIntegral.continuous_primitive (intervalIntegrable_segRateD d ss) u).comp
        (continuous_const.add continuous_id))))).measurable
  · exact measurable_jumpAvg (fun b' => (measurable_remOp hlam hR hss f b').comp
      (measurable_const.add measurable_id)) b

/-- **The first step of a population from an offset** against a clock of rate `Λ ≥ 6 + 2 R`:
from the offset `u` below the top, the clock rings at `w`; if the chain is still in the
population, it jumps by `jumpAvg`, the killing along `[u, u + w]` a factor; otherwise it has
crossed the population, killed along `[u, top]`. -/
theorem remOp_firstStep (hlam : 0 ≤ lam) (hR : 0 ≤ R) {ss : List Seg} (hss : SegsValid ss)
    {Λ : ℝ} (hΛ : 6 + 2 * R ≤ Λ) {f : Cfg → ℝ} (hf : ∀ b, 0 ≤ f b ∧ f b ≤ 1) (b : Cfg) {u : ℝ}
    (hu0 : 0 ≤ u) (hu : u < segLength ss) :
    ENNReal.ofReal (remOp A lam R ss u f b) =
      ∫⁻ w, (if u + w < segLength ss then
          ENNReal.ofReal (Real.exp (-(lam * apart A b * ∫ h in u..u + w, segRateD 0 ss h)) *
            jumpAvg A R Λ (remOp A lam R ss (u + w) f) b)
        else ENNReal.ofReal (Real.exp (-(lam * apart A b * ∫ h in u..segLength ss,
          segRateD 0 ss h)) * f b)) ∂expMeasure Λ := by
  have hΛ0 : 0 < Λ := by linarith
  have := isProbabilityMeasure_expMeasure hΛ0
  induction ss generalizing u with
  | nil => simp [segLength] at hu; linarith
  | cons s ss ih =>
    have hs := hss s (List.mem_cons_self ..)
    have hss' := segsValid_tail hss
    have hL' := segLength_nonneg_of hss'
    set κ := lam * (apart A b : ℝ) with hκ
    have hκ0 : 0 ≤ κ := mul_nonneg hlam (Nat.cast_nonneg _)
    have hmeas := measurable_offsetIntegrand (A := A) hlam hR hss (d := 0) (Λ := Λ) (u := u)
      (L := segLength (s :: ss)) κ f b (ENNReal.ofReal (Real.exp (-(κ * ∫ h in u..segLength
        (s :: ss), segRateD 0 (s :: ss) h)) * f b))
    by_cases hus : u < s.1
    · -- `u` in the first segment
      set a := s.1 - u with ha
      have ha0 : 0 < a := by linarith
      rw [remOp_cons_of_lt hus, lintegral_segOp_firstJump hR (mul_nonneg hlam hs.2) ha0.le hΛ
        (popOp_mem hlam hR hss' hf) b]
      have hmeas' : Measurable fun w : ℝ => if w < a then ENNReal.ofReal (Real.exp
          (-(lam * s.2 * apart A b * w)) * jumpAvg A R Λ (segOp A A R (lam * s.2) (a - w)
            (popOp A lam R ss f)) b)
          else ENNReal.ofReal (Real.exp (-(lam * s.2 * apart A b * a)) *
            popOp A lam R ss f b) :=
        Measurable.ite measurableSet_Iio (ENNReal.measurable_ofReal.comp
          ((Real.continuous_exp.comp (continuous_neg.comp (continuous_const.mul
            continuous_id))).measurable.mul ((continuous_jumpAvg (fun b' =>
              (continuous_segOp_apply hR (mul_nonneg hlam hs.2) _ b').comp
                (continuous_const.sub continuous_id)) b).measurable))) measurable_const
      rw [lintegral_split hmeas' a, lintegral_split hmeas a]
      congr 1
      · -- before the top of the first segment
        refine lintegral_congr_ae ((ae_nonneg_expMeasure Λ).mono fun w hw0 => ?_)
        by_cases hw : w < a
        · rw [indicator_of_mem (show w ∈ Iio a from hw), indicator_of_mem (show w ∈ Iio a from hw),
            ite_eq_left hw, ite_eq_left (show u + w < segLength (s :: ss) by
              rw [segLength_cons]; linarith),
            integral_segRateD_head (by linarith) (by linarith),
            remOp_cons_of_lt (show u + w < s.1 by linarith),
            show s.1 - (u + w) = a - w by rw [ha]; ring, hκ]
          congr 3
          ring
        · rw [indicator_of_notMem (show w ∉ Iio a from hw),
            indicator_of_notMem (show w ∉ Iio a from hw)]
      · -- after it
        rw [lintegral_Ici_expMeasure_of_const hΛ0 ha0.le hmeas' (C := ENNReal.ofReal
          (Real.exp (-(lam * s.2 * apart A b * a)) * popOp A lam R ss f b))
          fun w hw => by rw [ite_eq_right (by linarith)]]
        rw [lintegral_indicator_Ici_expMeasure hΛ0 ha0.le hmeas]
        congr 1
        -- the rest of the population, from its second segment
        have hstep : ∀ w, 0 ≤ w → (if u + (a + w) < segLength (s :: ss) then
            ENNReal.ofReal (Real.exp (-(κ * ∫ h in u..u + (a + w), segRateD 0 (s :: ss) h)) *
              jumpAvg A R Λ (remOp A lam R (s :: ss) (u + (a + w)) f) b)
            else ENNReal.ofReal (Real.exp (-(κ * ∫ h in u..segLength (s :: ss),
              segRateD 0 (s :: ss) h)) * f b)) =
            ENNReal.ofReal (Real.exp (-(κ * (s.2 * a)))) *
              (if 0 + w < segLength ss then
                ENNReal.ofReal (Real.exp (-(κ * ∫ h in (0 : ℝ)..0 + w, segRateD 0 ss h)) *
                  jumpAvg A R Λ (remOp A lam R ss (0 + w) f) b)
              else ENNReal.ofReal (Real.exp (-(κ * ∫ h in (0 : ℝ)..segLength ss,
                segRateD 0 ss h)) * f b)) := by
          intro w hw
          have hsplit : ∀ v, s.1 ≤ v → ∫ h in u..v, segRateD 0 (s :: ss) h =
              s.2 * a + ∫ h in (0 : ℝ)..(v - s.1), segRateD 0 ss h := by
            intro v hv
            rw [← intervalIntegral.integral_add_adjacent_intervals
              (intervalIntegrable_segRateD 0 _ u s.1) (intervalIntegrable_segRateD 0 _ s.1 v),
              integral_segRateD_head hus.le le_rfl, integral_segRateD_tail le_rfl hv, sub_self]
          have hua : u + (a + w) = s.1 + w := by rw [ha]; ring
          rw [hua, segLength_cons, zero_add]
          by_cases hw' : w < segLength ss
          · rw [ite_eq_left (by linarith), ite_eq_left hw', hsplit _ (by linarith),
              remOp_cons_of_le (by linarith), add_sub_cancel_left, ← ENNReal.ofReal_mul
                (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add]
            congr 3
            ring
          · rw [ite_eq_right (by linarith), ite_eq_right hw', hsplit _ (by linarith),
              add_sub_cancel_left, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc,
              ← Real.exp_add]
            congr 3
            ring
        rw [lintegral_congr_ae ((ae_nonneg_expMeasure Λ).mono fun w hw => hstep w hw),
          lintegral_const_mul _ (measurable_offsetIntegrand hlam hR hss' κ f b _)]
        -- the second segment on
        have hrest : ENNReal.ofReal (popOp A lam R ss f b) = ∫⁻ w, (if 0 + w < segLength ss then
            ENNReal.ofReal (Real.exp (-(κ * ∫ h in (0 : ℝ)..0 + w, segRateD 0 ss h)) *
              jumpAvg A R Λ (remOp A lam R ss (0 + w) f) b)
            else ENNReal.ofReal (Real.exp (-(κ * ∫ h in (0 : ℝ)..segLength ss,
              segRateD 0 ss h)) * f b)) ∂expMeasure Λ := by
          rcases hL'.lt_or_eq with hL | hL
          · rw [← remOp_zero hss' f]
            exact ih hss' le_rfl hL
          · rw [← remOp_zero hss' f, remOp_of_le hss' hL.ge f,
              lintegral_congr_ae (g := fun _ => ENNReal.ofReal (f b))
                ((ae_nonneg_expMeasure Λ).mono fun w hw => by
                  rw [ite_eq_right (by linarith), ← hL, intervalIntegral.integral_same,
                    mul_zero, neg_zero, Real.exp_zero, one_mul]),
              lintegral_const, measure_univ, mul_one]
        rw [← hrest, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        congr 3
        rw [hκ]
        ring
    · -- `u` above the first segment
      have hus' : s.1 ≤ u := not_lt.1 hus
      rw [segLength_cons] at hu
      rw [remOp_cons_of_le hus', ih hss' (by linarith) (by linarith)]
      refine lintegral_congr_ae ((ae_nonneg_expMeasure Λ).mono fun w hw => ?_)
      beta_reduce
      have e1 : ∫ h in u..u + w, segRateD 0 (s :: ss) h =
          ∫ h in (u - s.1)..(u - s.1 + w), segRateD 0 ss h := by
        rw [integral_segRateD_tail hus' (by linarith), show u + w - s.1 = u - s.1 + w by ring]
      have e2 : ∫ h in u..segLength (s :: ss), segRateD 0 (s :: ss) h =
          ∫ h in (u - s.1)..segLength ss, segRateD 0 ss h := by
        rw [integral_segRateD_tail hus' (by rw [segLength_cons]; linarith), segLength_cons,
          add_sub_cancel_left]
      rw [e1, e2, remOp_cons_of_le (show s.1 ≤ u + w by linarith),
        show u + w - s.1 = u - s.1 + w by ring, segLength_cons]
      congr 1
      exact propext ⟨fun h => by linarith, fun h => by linarith⟩

/-- **The first step of a population from an offset, up to a horizon** `a` in the population:
the clock rings at `w`; before `a` the chain jumps, the killing along `[u, u + w]` a factor;
otherwise it reaches `a`, killed along `[u, a]`, and goes on from there. -/
theorem remOp_firstStep_until (hlam : 0 ≤ lam) (hR : 0 ≤ R) {ss : List Seg} (hss : SegsValid ss)
    {Λ : ℝ} (hΛ : 6 + 2 * R ≤ Λ) {f : Cfg → ℝ} (hf : ∀ b, 0 ≤ f b ∧ f b ≤ 1) (b : Cfg)
    {u a : ℝ} (hu0 : 0 ≤ u) (hua : u < a) (ha : a ≤ segLength ss) :
    ENNReal.ofReal (remOp A lam R ss u f b) =
      ∫⁻ w, (if u + w < a then
          ENNReal.ofReal (Real.exp (-(lam * apart A b * ∫ h in u..u + w, segRateD 0 ss h)) *
            jumpAvg A R Λ (remOp A lam R ss (u + w) f) b)
        else ENNReal.ofReal (Real.exp (-(lam * apart A b * ∫ h in u..a, segRateD 0 ss h)) *
          remOp A lam R ss a f b)) ∂expMeasure Λ := by
  have hΛ0 : 0 < Λ := by linarith
  have := isProbabilityMeasure_expMeasure hΛ0
  have hI := intervalIntegrable_segRateD 0 ss
  rw [remOp_firstStep hlam hR hss hΛ hf b hu0 (hua.trans_le ha)]
  have hmL := measurable_offsetIntegrand (A := A) hlam hR hss (d := 0) (Λ := Λ) (u := u)
    (L := segLength ss) (lam * apart A b) f b (ENNReal.ofReal (Real.exp (-(lam * apart A b *
      ∫ h in u..segLength ss, segRateD 0 ss h)) * f b))
  have hma := measurable_offsetIntegrand (A := A) hlam hR hss (d := 0) (Λ := Λ) (u := u)
    (L := a) (lam * apart A b) f b (ENNReal.ofReal (Real.exp (-(lam * apart A b *
      ∫ h in u..a, segRateD 0 ss h)) * remOp A lam R ss a f b))
  rw [lintegral_split hmL (a - u), lintegral_split hma (a - u)]
  congr 1
  · congr 1
    funext w
    by_cases hw : w < a - u
    · rw [indicator_of_mem (show w ∈ Iio (a - u) from hw),
        indicator_of_mem (show w ∈ Iio (a - u) from hw),
        ite_eq_left (show u + w < segLength ss by linarith),
        ite_eq_left (show u + w < a by linarith)]
    · rw [indicator_of_notMem (show w ∉ Iio (a - u) from hw),
        indicator_of_notMem (show w ∉ Iio (a - u) from hw)]
  · rw [lintegral_Ici_expMeasure_of_const hΛ0 (by linarith) hma (C := ENNReal.ofReal
        (Real.exp (-(lam * apart A b * ∫ h in u..a, segRateD 0 ss h)) * remOp A lam R ss a f b))
        fun w hw => by rw [ite_eq_right (by linarith)],
      lintegral_indicator_Ici_expMeasure hΛ0 (by linarith) hmL]
    congr 1
    have hstep : ∀ w, (if u + (a - u + w) < segLength ss then
        ENNReal.ofReal (Real.exp (-(lam * apart A b * ∫ h in u..u + (a - u + w),
          segRateD 0 ss h)) * jumpAvg A R Λ (remOp A lam R ss (u + (a - u + w)) f) b)
        else ENNReal.ofReal (Real.exp (-(lam * apart A b * ∫ h in u..segLength ss,
          segRateD 0 ss h)) * f b)) =
        ENNReal.ofReal (Real.exp (-(lam * apart A b * ∫ h in u..a, segRateD 0 ss h))) *
          (if a + w < segLength ss then
            ENNReal.ofReal (Real.exp (-(lam * apart A b * ∫ h in a..a + w, segRateD 0 ss h)) *
              jumpAvg A R Λ (remOp A lam R ss (a + w) f) b)
          else ENNReal.ofReal (Real.exp (-(lam * apart A b * ∫ h in a..segLength ss,
            segRateD 0 ss h)) * f b)) := by
      intro w
      rw [show u + (a - u + w) = a + w by ring]
      split_ifs
      · rw [← intervalIntegral.integral_add_adjacent_intervals (hI u a) (hI a (a + w)), mul_add,
          neg_add, Real.exp_add, mul_assoc, ENNReal.ofReal_mul (Real.exp_pos _).le]
      · rw [← intervalIntegral.integral_add_adjacent_intervals (hI u a) (hI a (segLength ss)),
          mul_add, neg_add, Real.exp_add, mul_assoc, ENNReal.ofReal_mul (Real.exp_pos _).le]
    rw [lintegral_congr hstep, lintegral_const_mul _ (measurable_offsetIntegrand hlam hR hss
      (lam * apart A b) f b _),
      ENNReal.ofReal_mul (Real.exp_pos (-(lam * apart A b * ∫ h in u..a, segRateD 0 ss h))).le]
    congr 1
    rcases ha.lt_or_eq with ha' | ha'
    · exact (remOp_firstStep hlam hR hss hΛ hf b (by linarith) ha').symm
    · rw [ha', remOp_of_le hss le_rfl,
        lintegral_congr_ae (g := fun _ => ENNReal.ofReal (f b))
          ((ae_nonneg_expMeasure Λ).mono fun w hw => by
            rw [ite_eq_right (by linarith), intervalIntegral.integral_same, mul_zero, neg_zero,
              Real.exp_zero, one_mul]),
        lintegral_const, measure_univ, mul_one]

/-! ### The root population -/

/-- **The first step of the root population** against a clock of rate `Λ ≥ 6 + 2 R`: the killing
at rate `c` per apart atom runs until the clock rings, and the chain then jumps by `jumpAvg`. -/
theorem rootVal_firstStep {c : ℝ} (hR : 0 ≤ R) (hc : 0 ≤ c) {Λ : ℝ} (hΛ : 6 + 2 * R ≤ Λ)
    (b : Cfg) :
    ENNReal.ofReal (rootVal R c b) =
      ∫⁻ w, ENNReal.ofReal (Real.exp (-(c * apart Finset.univ b * w)) *
        jumpAvg Finset.univ R Λ (rootVal R c) b) ∂expMeasure Λ := by
  have hΛ0 : 0 < Λ := by linarith
  set k := c * (apart Finset.univ b : ℝ) with hk
  have hk0 : 0 ≤ k := mul_nonneg hc (Nat.cast_nonneg _)
  have hr : ∀ b, 0 ≤ rootVal R c b ∧ rootVal R c b ≤ 1 := fun b => by
    rw [rootVal_eq_rootValK]
    exact ⟨rootValK_nonneg hR hc b, rootValK_le_one hR hc b⟩
  have hJ := jumpAvg_mem (A := Finset.univ) hR hΛ hr b
  -- the fixed point of the kernel
  have hfix := congrFun (kernel_rootVal hR hc) b
  have hU := unifRate_pos hR hc
  have hval : Λ * jumpAvg Finset.univ R Λ (rootVal R c) b = (Λ + k) * rootVal R c b := by
    unfold jumpAvg
    unfold kernel at hfix
    field_simp
    field_simp at hfix
    rw [hk]
    nlinarith [hfix]
  rw [lintegral_congr fun w => ENNReal.ofReal_mul' hJ.1, lintegral_mul_const' _ _
    ENNReal.ofReal_ne_top, ← ofReal_integral_eq_lintegral_ofReal
      ?_ (ae_of_all _ fun w => (Real.exp_pos _).le), ← ENNReal.ofReal_mul
        (integral_nonneg fun w => (Real.exp_pos _).le), integral_exp_neg_mul_expMeasure hΛ0
          (by linarith)]
  · congr 1
    field_simp
    linarith
  · exact integrable_exp_neg_mul_expMeasure hΛ0 hk0

/-- **The first step of the root population from an offset** against a clock of rate
`Λ ≥ 6 + 2 R`: its segments `ss` then the rate `d` above them, and `rootVal` above. -/
theorem rootRem_firstStep (hlam : 0 ≤ lam) (hR : 0 ≤ R) {ss : List Seg} (hss : SegsValid ss)
    {d : ℝ} (hd : 0 ≤ d) {Λ : ℝ} (hΛ : 6 + 2 * R ≤ Λ) (b : Cfg) {u : ℝ} (hu0 : 0 ≤ u) :
    ENNReal.ofReal (remOp Finset.univ lam R ss u (rootVal R (lam * d)) b) =
      ∫⁻ w, ENNReal.ofReal (Real.exp (-(lam * apart Finset.univ b *
          ∫ h in u..u + w, segRateD d ss h)) *
        jumpAvg Finset.univ R Λ (remOp Finset.univ lam R ss (u + w) (rootVal R (lam * d))) b)
        ∂expMeasure Λ := by
  have hΛ0 : 0 < Λ := by linarith
  have hc : 0 ≤ lam * d := mul_nonneg hlam hd
  have hr : ∀ b, 0 ≤ rootVal R (lam * d) b ∧ rootVal R (lam * d) b ≤ 1 := fun b => by
    rw [rootVal_eq_rootValK]
    exact ⟨rootValK_nonneg hR hc b, rootValK_le_one hR hc b⟩
  set κ := lam * (apart Finset.univ b : ℝ) with hκ
  set L := segLength ss with hLdef
  set g := rootVal R (lam * d) with hg
  -- above the segments, the root value
  have habove : ∀ v, L ≤ v → ∀ w, 0 ≤ w → ENNReal.ofReal (Real.exp (-(κ *
      ∫ h in v..v + w, segRateD d ss h)) * jumpAvg Finset.univ R Λ
        (remOp Finset.univ lam R ss (v + w) g) b) =
      ENNReal.ofReal (Real.exp (-(lam * d * apart Finset.univ b * w)) *
        jumpAvg Finset.univ R Λ g b) := by
    intro v hv w hw
    rw [integral_segRateD_above hss hv (by linarith), remOp_of_le hss (by linarith)]
    congr 3
    rw [hκ]
    ring
  rcases lt_or_ge u L with hu | hu
  · rw [remOp_firstStep hlam hR hss hΛ hr b hu0 hu]
    have hmeas := measurable_offsetIntegrand (A := Finset.univ) hlam hR hss (d := 0) (Λ := Λ)
      (u := u) (L := L) κ g b (ENNReal.ofReal (Real.exp (-(κ * ∫ h in u..L,
        segRateD 0 ss h)) * g b))
    have hmeasR : Measurable fun w : ℝ => ENNReal.ofReal (Real.exp (-(κ *
        ∫ h in u..u + w, segRateD d ss h)) * jumpAvg Finset.univ R Λ
          (remOp Finset.univ lam R ss (u + w) g) b) := by
      have := measurable_offsetIntegrand (A := Finset.univ) hlam hR hss (d := d) (Λ := Λ)
        (u := u) (L := u + 1) (lam := lam) (R := R) κ g b 0
      refine (ENNReal.measurable_ofReal.comp (Measurable.mul ?_ ?_))
      · exact (Real.continuous_exp.comp (continuous_neg.comp (continuous_const.mul
          ((intervalIntegral.continuous_primitive (intervalIntegrable_segRateD d ss) u).comp
            (continuous_const.add continuous_id))))).measurable
      · exact measurable_jumpAvg (fun b' => (measurable_remOp hlam hR hss g b').comp
          (measurable_const.add measurable_id)) b
    set a := L - u with ha
    have ha0 : 0 < a := by linarith
    rw [lintegral_split hmeas a, lintegral_split hmeasR a]
    congr 1
    · refine lintegral_congr_ae ((ae_nonneg_expMeasure Λ).mono fun w hw => ?_)
      by_cases hwa : w < a
      · rw [indicator_of_mem (show w ∈ Iio a from hwa), indicator_of_mem (show w ∈ Iio a from hwa),
          ite_eq_left (show u + w < L by linarith),
          integral_segRateD_indep (d' := d) hu0 (by linarith) (by linarith)]
      · rw [indicator_of_notMem (show w ∉ Iio a from hwa),
          indicator_of_notMem (show w ∉ Iio a from hwa)]
    · rw [lintegral_Ici_expMeasure_of_const hΛ0 ha0.le hmeas (C := ENNReal.ofReal
          (Real.exp (-(κ * ∫ h in u..L, segRateD 0 ss h)) * g b))
          fun w hw => by rw [ite_eq_right (by linarith)],
        lintegral_indicator_Ici_expMeasure hΛ0 ha0.le hmeasR]
      congr 1
      have hstep : ∀ w, 0 ≤ w → ENNReal.ofReal (Real.exp (-(κ * ∫ h in u..u + (a + w),
          segRateD d ss h)) * jumpAvg Finset.univ R Λ
            (remOp Finset.univ lam R ss (u + (a + w)) g) b) =
          ENNReal.ofReal (Real.exp (-(κ * ∫ h in u..L, segRateD 0 ss h))) *
            ENNReal.ofReal (Real.exp (-(lam * d * apart Finset.univ b * w)) *
              jumpAvg Finset.univ R Λ g b) := by
        intro w hw
        have hua : u + (a + w) = L + w := by rw [ha]; ring
        rw [hua, ← intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_segRateD d ss u L) (intervalIntegrable_segRateD d ss L (L + w)),
          integral_segRateD_indep (d' := 0) hu0 hu.le le_rfl, mul_add, neg_add, Real.exp_add,
          mul_assoc, ENNReal.ofReal_mul (Real.exp_pos _).le, ← habove L le_rfl w hw]
      rw [lintegral_congr_ae ((ae_nonneg_expMeasure Λ).mono fun w hw => hstep w hw),
        lintegral_const_mul _ ?_, ← rootVal_firstStep hR hc hΛ b,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine ENNReal.measurable_ofReal.comp ((Real.continuous_exp.comp (continuous_neg.comp
        (continuous_const.mul continuous_id))).measurable.mul measurable_const)
  · rw [remOp_of_le hss hu, rootVal_firstStep hR hc hΛ b]
    refine lintegral_congr_ae ((ae_nonneg_expMeasure Λ).mono fun w hw => ?_)
    beta_reduce
    rw [habove u hu w hw]

/-! ### The root function -/

/-- **The root function**: the root population of `T` from the offset `u`, its segments and then
`rootVal`, from the configuration `b`. -/
def rootFun (T : PairTree) (lam R : ℝ) (b : Cfg) (u : ℝ) : ℝ :=
  remOp Finset.univ lam R T.rootSegs u (rootVal R (lam * T.rootRate)) b

theorem rootFun_zero {T : PairTree} (hT : T.Valid) (b : Cfg) :
    rootFun T lam R b 0 = popOp Finset.univ lam R T.rootSegs (rootVal R (lam * T.rootRate)) b := by
  rw [rootFun, remOp_zero hT.segsR]

theorem rootFun_mem {T : PairTree} (hT : T.Valid) (hlam : 0 ≤ lam) (hR : 0 ≤ R) (b : Cfg)
    (u : ℝ) : 0 ≤ rootFun T lam R b u ∧ rootFun T lam R b u ≤ 1 :=
  remOp_mem hlam hR hT.segsR u (fun b => by
    rw [rootVal_eq_rootValK]
    exact ⟨rootValK_nonneg hR (mul_nonneg hlam hT.2) b,
      rootValK_le_one hR (mul_nonneg hlam hT.2) b⟩) b

theorem measurable_rootFun {T : PairTree} (hT : T.Valid) (hlam : 0 ≤ lam) (hR : 0 ≤ R)
    (b : Cfg) : Measurable fun u => rootFun T lam R b u :=
  measurable_remOp hlam hR hT.segsR _ b

/-- **The first step of the root function** against a clock of rate `Λ ≥ 6 + 2 R`, from any
offset `u ≥ 0`. -/
theorem rootFun_firstStep {T : PairTree} (hT : T.Valid) (hlam : 0 ≤ lam) (hR : 0 ≤ R) {Λ : ℝ}
    (hΛ : 6 + 2 * R ≤ Λ) (b : Cfg) {u : ℝ} (hu0 : 0 ≤ u) :
    ENNReal.ofReal (rootFun T lam R b u) =
      ∫⁻ w, ENNReal.ofReal (Real.exp (-(lam * apart Finset.univ b *
          ∫ h in u..u + w, segRateD T.rootRate T.rootSegs h)) *
        jumpAvg Finset.univ R Λ (fun b' => rootFun T lam R b' (u + w)) b) ∂expMeasure Λ :=
  rootRem_firstStep hlam hR hT.segsR hT.2 hΛ b hu0

/-- **The first step of the root function, up to a horizon** `a`. -/
theorem rootFun_firstStep_until {T : PairTree} (hT : T.Valid) (hlam : 0 ≤ lam) (hR : 0 ≤ R)
    {Λ : ℝ} (hΛ : 6 + 2 * R ≤ Λ) (b : Cfg) {u a : ℝ} (hu0 : 0 ≤ u) (hua : u < a) :
    ENNReal.ofReal (rootFun T lam R b u) =
      ∫⁻ w, (if u + w < a then
          ENNReal.ofReal (Real.exp (-(lam * apart Finset.univ b *
            ∫ h in u..u + w, segRateD T.rootRate T.rootSegs h)) *
            jumpAvg Finset.univ R Λ (fun b' => rootFun T lam R b' (u + w)) b)
        else ENNReal.ofReal (Real.exp (-(lam * apart Finset.univ b *
          ∫ h in u..a, segRateD T.rootRate T.rootSegs h)) * rootFun T lam R b a))
        ∂expMeasure Λ := by
  have hΛ0 : 0 < Λ := by linarith
  have hI := intervalIntegrable_segRateD T.rootRate T.rootSegs
  have hmR : ∀ v, Measurable fun w : ℝ => ENNReal.ofReal (Real.exp (-(lam * apart Finset.univ b *
      ∫ h in v..v + w, segRateD T.rootRate T.rootSegs h)) *
      jumpAvg Finset.univ R Λ (fun b' => rootFun T lam R b' (v + w)) b) := fun v =>
    ENNReal.measurable_ofReal.comp (Measurable.mul
      (Real.continuous_exp.comp (continuous_neg.comp (continuous_const.mul
        ((intervalIntegral.continuous_primitive hI v).comp
          (continuous_const.add continuous_id))))).measurable
      (measurable_jumpAvg (fun b' => (measurable_rootFun hT hlam hR b').comp
        (measurable_const.add measurable_id)) b))
  have hma : Measurable fun w : ℝ => if u + w < a then
      ENNReal.ofReal (Real.exp (-(lam * apart Finset.univ b *
        ∫ h in u..u + w, segRateD T.rootRate T.rootSegs h)) *
        jumpAvg Finset.univ R Λ (fun b' => rootFun T lam R b' (u + w)) b)
      else ENNReal.ofReal (Real.exp (-(lam * apart Finset.univ b *
        ∫ h in u..a, segRateD T.rootRate T.rootSegs h)) * rootFun T lam R b a) :=
    Measurable.ite (measurableSet_lt (measurable_const.add measurable_id) measurable_const)
      (hmR u) measurable_const
  rw [rootFun_firstStep hT hlam hR hΛ b hu0, lintegral_split (hmR u) (a - u),
    lintegral_split hma (a - u)]
  congr 1
  · congr 1
    funext w
    by_cases hw : w < a - u
    · rw [indicator_of_mem (show w ∈ Iio (a - u) from hw),
        indicator_of_mem (show w ∈ Iio (a - u) from hw), ite_eq_left (show u + w < a by linarith)]
    · rw [indicator_of_notMem (show w ∉ Iio (a - u) from hw),
        indicator_of_notMem (show w ∉ Iio (a - u) from hw)]
  · rw [lintegral_indicator_Ici_expMeasure hΛ0 (by linarith) (hmR u),
      lintegral_Ici_expMeasure_of_const hΛ0 (by linarith) hma (C := ENNReal.ofReal
        (Real.exp (-(lam * apart Finset.univ b * ∫ h in u..a, segRateD T.rootRate T.rootSegs h)) *
          rootFun T lam R b a)) fun w hw => by rw [ite_eq_right (by linarith)]]
    congr 1
    have hstep : ∀ w, ENNReal.ofReal (Real.exp (-(lam * apart Finset.univ b *
        ∫ h in u..u + (a - u + w), segRateD T.rootRate T.rootSegs h)) *
        jumpAvg Finset.univ R Λ (fun b' => rootFun T lam R b' (u + (a - u + w))) b) =
        ENNReal.ofReal (Real.exp (-(lam * apart Finset.univ b *
          ∫ h in u..a, segRateD T.rootRate T.rootSegs h))) *
        ENNReal.ofReal (Real.exp (-(lam * apart Finset.univ b *
          ∫ h in a..a + w, segRateD T.rootRate T.rootSegs h)) *
          jumpAvg Finset.univ R Λ (fun b' => rootFun T lam R b' (a + w)) b) := by
      intro w
      rw [show u + (a - u + w) = a + w by ring,
        ← intervalIntegral.integral_add_adjacent_intervals (hI u a) (hI a (a + w)), mul_add,
        neg_add, Real.exp_add, mul_assoc, ENNReal.ofReal_mul (Real.exp_pos _).le]
    rw [lintegral_congr hstep, lintegral_const_mul _ (hmR a),
      ← rootFun_firstStep hT hlam hR hΛ b (by linarith : (0 : ℝ) ≤ a),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]

/-! ### Without killing -/

theorem iter_one_of_unkilled {A K : Finset (Fin 4)} {R c : ℝ} {S : Cfg → Prop}
    (hS : EvClosed A S) (hk : ∀ z, S z → c * apart K z = 0) :
    ∀ (n : ℕ) {z : Cfg}, S z → (kernel A K R c)^[n] (fun _ => 1) z = 1
  | 0, _, _ => rfl
  | n + 1, z, hz => by
    rw [Function.iterate_succ_apply', kernel_congr hS (g := fun _ => 1)
      (fun y hy => iter_one_of_unkilled hS hk n hy) hz, kernel_const, hk z hz]
    simp

/-- **A segment keeps the value `1`** on a closed set where nothing is killed. -/
theorem segOp_one_of_unkilled {A K : Finset (Fin 4)} {R c : ℝ} {S : Cfg → Prop}
    (hS : EvClosed A S) (hk : ∀ z, S z → c * apart K z = 0) (x : ℝ) {z : Cfg} (hz : S z) :
    segOp A K R c x (fun _ => 1) z = 1 := by
  have h : ∀ n, (kernel A K R c)^[n] (fun _ => 1) z = 1 := fun n =>
    iter_one_of_unkilled hS hk n hz
  unfold segOp
  simp only [h, mul_one, tsum_poissonW]

theorem popOp_one_of_unkilled {S : Cfg → Prop} (hS : EvClosed Finset.univ S)
    (hk : ∀ z, S z → lam * apart Finset.univ z = 0) {F : Cfg → ℝ} (hF : ∀ z, S z → F z = 1) :
    ∀ (ss : List Seg) {z : Cfg}, S z → popOp Finset.univ lam R ss F z = 1
  | [], z, hz => hF z hz
  | s :: ss, z, hz => by
    rw [popOp, segOp_congr hS (g := fun _ => 1)
      (fun y hy => popOp_one_of_unkilled hS hk hF ss hy) hz]
    exact segOp_one_of_unkilled hS (fun y hy => by rw [mul_right_comm, hk y hy, zero_mul]) _ hz

/-- **A population from any offset keeps the value `1`** on a closed set where nothing is
killed. -/
theorem remOp_one_of_unkilled {S : Cfg → Prop} (hS : EvClosed Finset.univ S)
    (hk : ∀ z, S z → lam * apart Finset.univ z = 0) {F : Cfg → ℝ} (hF : ∀ z, S z → F z = 1) :
    ∀ (ss : List Seg) (u : ℝ) {z : Cfg}, S z → remOp Finset.univ lam R ss u F z = 1
  | [], _, z, hz => hF z hz
  | s :: ss, u, z, hz => by
    by_cases hu : u < s.1
    · rw [remOp_cons_of_lt hu, segOp_congr hS (g := fun _ => 1)
        (fun y hy => popOp_one_of_unkilled hS hk hF ss hy) hz]
      exact segOp_one_of_unkilled hS (fun y hy => by rw [mul_right_comm, hk y hy, zero_mul]) _ hz
    · rw [remOp_cons_of_le (not_lt.1 hu)]
      exact remOp_one_of_unkilled hS hk hF ss _ hz

/-- Without killing, the root value is one. -/
theorem rootVal_zero {R : ℝ} (_hR : 0 ≤ R) (b : Cfg) : rootVal R 0 b = 1 := by
  have hS : EvClosed Finset.univ fun _ => True := fun _ _ =>
    ⟨fun _ _ => trivial, fun _ _ => trivial⟩
  have h : ∀ n, (kernel Finset.univ Finset.univ R 0)^[n] (fun _ => 1) b = 1 := fun n =>
    iter_one_of_unkilled hS (fun _ _ => zero_mul _) n trivial
  rw [rootVal]
  simp only [h]
  exact ciInf_const

/-- Once both pairs have merged, nothing is killed. -/
theorem rootFun_merged {T : PairTree} (hT : T.Valid) (hlam : 0 ≤ lam) (hR : 0 ≤ R) {b : Cfg}
    (h01 : b 0 = b 1) (h23 : b 2 = b 3) (u : ℝ) : rootFun T lam R b u = 1 := by
  have hS : EvClosed Finset.univ fun z => z 0 = z 1 ∧ z 2 = z 3 :=
    (evClosed_merged1 Finset.univ).and (evClosed_merged2 Finset.univ)
  have hap : ∀ z, (z 0 = z 1 ∧ z 2 = z 3) → apart Finset.univ z = 0 := by
    intro z hz
    rw [apart, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    fin_cases i <;> simp [partner, hz.1, hz.2]
  exact remOp_one_of_unkilled hS (fun z hz => by rw [hap z hz]; simp)
    (fun z hz => rootVal_eq_one hR (mul_nonneg hlam hT.2) hz.1 hz.2) T.rootSegs u ⟨h01, h23⟩

/-- With `lam = 0`, the root function is one. -/
theorem rootFun_lam_zero {T : PairTree} (_hT : T.Valid) {R : ℝ} (hR : 0 ≤ R) (b : Cfg)
    (u : ℝ) : rootFun T 0 R b u = 1 := by
  have hS : EvClosed Finset.univ fun _ => True := fun _ _ =>
    ⟨fun _ _ => trivial, fun _ _ => trivial⟩
  exact remOp_one_of_unkilled hS (fun _ _ => zero_mul _)
    (fun z _ => by rw [zero_mul]; exact rootVal_zero hR z) T.rootSegs u trivial

/-- **Lemma C from an offset**: on a closed set where the killing is that of `K` and the kernel
of `K` lumps to the status `st` of a pair, the transfer from any offset of a function of `st`
takes the same value at two configurations of the same status. -/
theorem remOp_lump {K : Finset (Fin 4)} {S : Cfg → Prop} {st : Cfg → Bool}
    (hS : EvClosed Finset.univ S) (hK : ∀ b, S b → apart Finset.univ b = apart K b)
    (hl : ∀ c, 0 ≤ c → ∀ b, S b → ∀ g : Bool → ℝ,
      kernel Finset.univ K R c (fun b => g (st b)) b = lumpK 1 (c * 2) (unifRate R c) g (st b))
    (hlam : 0 ≤ lam) (hR : 0 ≤ R) {F : Cfg → ℝ} {G : Bool → ℝ}
    (hF : ∀ b, S b → F b = G (st b)) :
    ∀ {ss : List Seg}, SegsValid ss → ∀ (u : ℝ) {b b' : Cfg}, S b → S b' → st b = st b' →
      remOp Finset.univ lam R ss u F b = remOp Finset.univ lam R ss u F b'
  | [], _, _, b, b', hb, hb', hst => by
    show F b = F b'
    rw [hF b hb, hF b' hb', hst]
  | s :: ss, hss, u, b, b', hb, hb', hst => by
    have hs := hss s (List.mem_cons_self ..)
    by_cases hu : u < s.1
    · have hc : 0 ≤ lam * s.2 := mul_nonneg hlam hs.2
      have hpop : ∀ z, S z → popOp Finset.univ lam R ss F z = lumpPop 1 2 lam ss G (st z) :=
        fun z hz => by
          rw [popOp_eq_popOpK, popOpK_agree hS hK ss (g := fun b => G (st b)) hF hz]
          exact popOpK_lump hS hl (Or.inr rfl) (by norm_num) hlam hR (segsValid_tail hss) G hz
      have hseg : ∀ z, S z → segOp Finset.univ Finset.univ R (lam * s.2) (s.1 - u)
          (popOp Finset.univ lam R ss F) z =
          lumpSeg 1 (lam * s.2 * 2) (s.1 - u) (lumpPop 1 2 lam ss G) (st z) := fun z hz => by
        rw [segOp_congr hS (g := fun b => lumpPop 1 2 lam ss G (st b)) hpop hz,
          segOp_agree hS hK _ hz]
        exact segOp_lump hS (hl _ hc) (Or.inr rfl) (mul_nonneg hc (by norm_num)) hR hc _ _ hz
      rw [remOp_cons_of_lt hu, hseg b hb, hseg b' hb', hst]
    · rw [remOp_cons_of_le (not_lt.1 hu)]
      exact remOp_lump hS hK hl hlam hR hF (segsValid_tail hss) _ hb hb' hst

/-- **The root function lumps**: with one pair merged in both configurations, and the other pair
merged in both or in neither, the root function takes the same value at every offset. -/
theorem rootFun_lump {T : PairTree} (hT : T.Valid) (hlam : 0 ≤ lam) (hR : 0 ≤ R) {b b' : Cfg}
    (hb : Canonical b) (hb' : Canonical b')
    (h : (b 0 = b 1 ∧ b' 0 = b' 1 ∧ (b 2 = b 3 ↔ b' 2 = b' 3)) ∨
      (b 2 = b 3 ∧ b' 2 = b' 3 ∧ (b 0 = b 1 ↔ b' 0 = b' 1))) (u : ℝ) :
    rootFun T lam R b u = rootFun T lam R b' u := by
  have hc : 0 ≤ lam * T.rootRate := mul_nonneg hlam hT.2
  unfold rootFun
  rcases h with ⟨h0, h0', h2⟩ | ⟨h2, h2', h0⟩
  · have hS : EvClosed Finset.univ fun z => Inv Finset.univ z ∧ z 0 = z 1 :=
      (evClosed_inv Finset.univ).and (evClosed_merged1 Finset.univ)
    have hK : ∀ z, (Inv Finset.univ z ∧ z 0 = z 1) → apart Finset.univ z = apart {2, 3} z :=
      fun z hz => apart_of_merged1 hz.2 (by decide)
    have hl : ∀ c, 0 ≤ c → ∀ z, (Inv Finset.univ z ∧ z 0 = z 1) → ∀ g : Bool → ℝ,
        kernel Finset.univ {2, 3} R c (fun z => g (st2 z)) z =
          lumpK 1 (c * 2) (unifRate R c) g (st2 z) := by
      intro c _ z hz g
      rw [kernel_lump2 subset_rfl hz.1 g]
      simp
    have hF : ∀ z, (Inv Finset.univ z ∧ z 0 = z 1) →
        rootVal R (lam * T.rootRate) z = rootLump (lam * T.rootRate * 2) (st2 z) :=
      fun z hz => by
        rw [rootVal_eq_rootValK, rootValK_agree hS hK hz]
        exact rootValK_lump hS (hl _ hc) (mul_nonneg hc (by norm_num)) (by linarith) hR hc hz
    exact remOp_lump hS hK hl hlam hR hF hT.segsR u ⟨inv_univ hb, h0⟩ ⟨inv_univ hb', h0'⟩
      (decide_eq_decide.2 h2)
  · have hS : EvClosed Finset.univ fun z => Inv Finset.univ z ∧ z 2 = z 3 :=
      (evClosed_inv Finset.univ).and (evClosed_merged2 Finset.univ)
    have hK : ∀ z, (Inv Finset.univ z ∧ z 2 = z 3) → apart Finset.univ z = apart {0, 1} z :=
      fun z hz => apart_of_merged2 hz.2 (by decide)
    have hl : ∀ c, 0 ≤ c → ∀ z, (Inv Finset.univ z ∧ z 2 = z 3) → ∀ g : Bool → ℝ,
        kernel Finset.univ {0, 1} R c (fun z => g (st1 z)) z =
          lumpK 1 (c * 2) (unifRate R c) g (st1 z) := by
      intro c _ z hz g
      rw [kernel_lump1 subset_rfl hz.1 g]
      simp
    have hF : ∀ z, (Inv Finset.univ z ∧ z 2 = z 3) →
        rootVal R (lam * T.rootRate) z = rootLump (lam * T.rootRate * 2) (st1 z) :=
      fun z hz => by
        rw [rootVal_eq_rootValK, rootValK_agree hS hK hz]
        exact rootValK_lump hS (hl _ hc) (mul_nonneg hc (by norm_num)) (by linarith) hR hc hz
    exact remOp_lump hS hK hl hlam hR hF hT.segsR u ⟨inv_univ hb, h2⟩ ⟨inv_univ hb', h2'⟩
      (decide_eq_decide.2 h0)

end Caster.Hudson.PairUnit
