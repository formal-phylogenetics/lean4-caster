module

public import Caster.Hudson.Kingman
public import Mathlib.Probability.BorelCantelli
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.MeasureTheory.Group.LIntegral

/-!
# The sources of one population

The sources of one population are independent pairs `(E, U)`, `E` exponential with rate `1` and
`U` uniform on `[0, 1)` (`Caster.Hudson.popSourceLaw`).

* `lintegral_uniform01_pickEvent`: `U` picks each event with probability its rate over the total
  rate.
* `map_expMeasure_one_div`: `E / λ` is exponential with rate `λ`.
* `measurePreserving_consSeq`, `popSourceLaw_eq_lintegral`: the first source is independent of the
  others, which have the same law (the first-step decomposition).
* `ae_unbounded`: almost surely the clocks `E` add up to infinity (the second Borel–Cantelli
  lemma), so finitely many events happen in a population of finite length.
-/

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

open Finset MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace Caster.Hudson

/-! ### Picking an event -/

/-- The event picked by a value `x` in `[0, ∑ w)` is the `i`-th with probability `w i`. -/
private theorem lintegral_Ico_pickEvent {α : Type*} :
    ∀ (l : List (α × ℝ)), (∀ p ∈ l, 0 ≤ p.2) → ∀ g : Option α → ℝ≥0∞,
      ∫⁻ x in Set.Ico 0 (l.map Prod.snd).sum, g (pickEvent l x) =
        (l.map fun p => ENNReal.ofReal p.2 * g (some p.1)).sum
  | [], _, g => by simp
  | (e, w) :: rest, hw, g => by
    have hw0 : 0 ≤ w := hw (e, w) List.mem_cons_self
    have hrest : ∀ p ∈ rest, 0 ≤ p.2 := fun p hp => hw p (List.mem_cons_of_mem _ hp)
    have hW : 0 ≤ (rest.map Prod.snd).sum :=
      List.sum_nonneg fun x hx => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
        exact hrest p hp
    simp only [List.map_cons, List.sum_cons]
    rw [← Set.Ico_union_Ico_eq_Ico hw0 (by linarith), lintegral_union measurableSet_Ico
      (Set.Ico_disjoint_Ico_same)]
    have h1 : ∫⁻ x in Set.Ico 0 w, g (pickEvent ((e, w) :: rest) x) =
        ENNReal.ofReal w * g (some e) := by
      rw [setLIntegral_congr_fun measurableSet_Ico (g := fun _ => g (some e)) fun x hx => by
        simp [pickEvent, hx.2], setLIntegral_const, Real.volume_Ico, sub_zero, mul_comm]
    have h2 : ∫⁻ x in Set.Ico w (w + (rest.map Prod.snd).sum), g (pickEvent ((e, w) :: rest) x) =
        ∫⁻ x in Set.Ico 0 (rest.map Prod.snd).sum, g (pickEvent rest x) := by
      rw [setLIntegral_congr_fun measurableSet_Ico (g := fun x => g (pickEvent rest (x - w)))
        fun x hx => by simp [pickEvent, not_lt.2 hx.1]]
      rw [← lintegral_indicator measurableSet_Ico, ← lintegral_indicator measurableSet_Ico]
      rw [← lintegral_sub_right_eq_self (fun y => (Set.Ico 0 (rest.map Prod.snd).sum).indicator
        (fun x => g (pickEvent rest x)) y) w]
      refine lintegral_congr fun x => ?_
      simp only [Set.indicator, Set.mem_Ico]
      congr 1
      apply propext
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    rw [h1, h2, lintegral_Ico_pickEvent rest hrest g]

/-- **The uniform choice of an event**: for `U` uniform on `[0, 1)` and events with nonnegative
rates of positive sum `λ`, `U λ` picks each event with probability its rate over `λ`. -/
theorem lintegral_uniform01_pickEvent {α : Type*} (l : List (α × ℝ)) (hw : ∀ p ∈ l, 0 ≤ p.2)
    (hpos : 0 < (l.map Prod.snd).sum) (g : Option α → ℝ≥0∞) :
    ∫⁻ u, g (pickEvent l (u * (l.map Prod.snd).sum)) ∂uniform01 =
      (l.map fun p => ENNReal.ofReal p.2 * g (some p.1)).sum /
        ENNReal.ofReal (l.map Prod.snd).sum := by
  set L := (l.map Prod.snd).sum with hL
  have hne : L ≠ 0 := hpos.ne'
  rw [← lintegral_Ico_pickEvent l hw g, uniform01, ← lintegral_indicator measurableSet_Ico]
  have e1 : ∀ u : ℝ, (Set.Ico 0 1).indicator (fun u => g (pickEvent l (u * L))) u =
      (Set.Ico 0 L).indicator (fun x => g (pickEvent l x)) (MeasurableEquiv.mulRight₀ L hne u) := by
    intro u
    simp only [Set.indicator, Set.mem_Ico, MeasurableEquiv.coe_mulRight₀]
    congr 1
    apply propext
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨mul_nonneg h1 hpos.le, by nlinarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨nonneg_of_mul_nonneg_left h1 hpos, by nlinarith⟩
  simp_rw [e1]
  rw [← lintegral_map_equiv, MeasurableEquiv.coe_mulRight₀, Real.map_volume_mul_right hne,
    lintegral_smul_measure, lintegral_indicator measurableSet_Ico, abs_inv,
    abs_of_pos hpos, ENNReal.ofReal_inv_of_pos hpos, ENNReal.div_eq_inv_mul, smul_eq_mul]

/-! ### Exponential clocks -/

/-- `E / λ` is exponential with rate `λ` when `E` is exponential with rate `1`. -/
theorem map_expMeasure_one_div {lam : ℝ} (hlam : 0 < lam) :
    (expMeasure 1).map (fun E => E / lam) = expMeasure lam := by
  have := isProbabilityMeasure_expMeasure (one_pos : (0 : ℝ) < 1)
  have := isProbabilityMeasure_expMeasure hlam
  have hm : Measurable fun E : ℝ => E / lam := measurable_id.div_const lam
  refine Measure.ext_of_Ici _ _ fun y => ?_
  rw [Measure.map_apply hm measurableSet_Ici]
  have hpre : (fun E : ℝ => E / lam) ⁻¹' Set.Ici y = Set.Ici (y * lam) := by
    ext E
    simp only [Set.mem_preimage, Set.mem_Ici, le_div_iff₀ hlam]
  rw [hpre, ← ofReal_measureReal, ← ofReal_measureReal]
  congr 1
  rcases le_or_gt y 0 with hy | hy
  · rw [expMeasure_real_Ici_of_nonpos one_pos (by nlinarith),
      expMeasure_real_Ici_of_nonpos hlam hy]
  · rw [expMeasure_real_Ici one_pos (by positivity), expMeasure_real_Ici hlam hy.le]
    ring_nf

/-! ### The first source and the others -/

/-- The law of one source `(E, U)`. -/
def sourceLaw : Measure (ℝ × ℝ) := (expMeasure 1).prod uniform01

instance : IsProbabilityMeasure sourceLaw := by
  unfold sourceLaw
  infer_instance

/-- The sequence of sources `p, ω 0, ω 1, …`. -/
def consSeq (p : ℝ × ℝ) (ω : ℕ → ℝ × ℝ) : ℕ → ℝ × ℝ := fun n => Nat.casesOn n p ω

@[simp] theorem consSeq_zero (p : ℝ × ℝ) (ω : ℕ → ℝ × ℝ) : consSeq p ω 0 = p := rfl

@[simp] theorem consSeq_succ (p : ℝ × ℝ) (ω : ℕ → ℝ × ℝ) (n : ℕ) :
    consSeq p ω (n + 1) = ω n := rfl

theorem measurable_consSeq :
    Measurable fun q : (ℝ × ℝ) × (ℕ → ℝ × ℝ) => consSeq q.1 q.2 := by
  refine measurable_pi_iff.2 fun n => ?_
  cases n with
  | zero => exact measurable_fst
  | succ m => exact (measurable_pi_apply m).comp measurable_snd

/-- **The first source is independent of the others**, which have the law of the sources. -/
theorem measurePreserving_consSeq :
    MeasurePreserving (fun q : (ℝ × ℝ) × (ℕ → ℝ × ℝ) => consSeq q.1 q.2)
      (sourceLaw.prod popSourceLaw) popSourceLaw := by
  refine ⟨measurable_consSeq, ?_⟩
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply measurable_consSeq (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  set s' := s.preimage Nat.succ (Nat.succ_injective.injOn) with hs'
  have hpre : (fun q : (ℝ × ℝ) × (ℕ → ℝ × ℝ) => consSeq q.1 q.2) ⁻¹' Set.pi (↑s) t =
      {p | 0 ∈ s → p ∈ t 0} ×ˢ Set.pi (↑s') (fun i => t (i + 1)) := by
    ext ⟨p, ω⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Set.mem_ofPred_eq, hs',
      Finset.mem_preimage]
    constructor
    · intro h
      exact ⟨fun h0 => h 0 h0, fun i hi => h (i + 1) hi⟩
    · rintro ⟨h0, h1⟩ i hi
      cases i with
      | zero => exact h0 hi
      | succ m => exact h1 m hi
  have hA : MeasurableSet {p : ℝ × ℝ | 0 ∈ s → p ∈ t 0} := by
    by_cases h0 : 0 ∈ s
    · simpa [h0] using ht 0
    · simp [h0]
  rw [hpre, Measure.prod_prod, popSourceLaw, Measure.infinitePi_pi _ fun i _ => ht (i + 1)]
  have hshift : ∏ i ∈ s', sourceLaw (t (i + 1)) = ∏ i ∈ s.erase 0, sourceLaw (t i) := by
    refine Finset.prod_nbij' (fun i => i + 1) (fun i => i - 1) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      rw [hs', Finset.mem_preimage] at hi
      exact Finset.mem_erase.2 ⟨by omega, hi⟩
    · intro i hi
      have hi' := Finset.mem_erase.1 hi
      rw [hs', Finset.mem_preimage]
      show i - 1 + 1 ∈ s
      rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hi'.1)]
      exact hi'.2
    · intro i _
      simp
    · intro i hi
      exact Nat.sub_add_cancel (Nat.pos_of_ne_zero (Finset.mem_erase.1 hi).1)
    · intro i _
      rfl
  show sourceLaw _ * ∏ i ∈ s', sourceLaw (t (i + 1)) = ∏ i ∈ s, sourceLaw (t i)
  rw [hshift]
  by_cases h0 : 0 ∈ s
  · rw [← Finset.mul_prod_erase s _ h0]
    simp [h0]
  · rw [Finset.erase_eq_of_notMem h0]
    simp [h0]

/-- **The first-step decomposition**: the probability of a measurable set of sources is the
integral, against the law of the first source `p`, of the probability that `p` followed by the
other sources lies in it. -/
theorem popSourceLaw_eq_lintegral {S : Set (ℕ → ℝ × ℝ)} (hS : MeasurableSet S) :
    popSourceLaw S = ∫⁻ p, popSourceLaw {ω | consSeq p ω ∈ S} ∂sourceLaw := by
  have h := measurePreserving_consSeq.map_eq
  calc popSourceLaw S = (sourceLaw.prod popSourceLaw).map (fun q => consSeq q.1 q.2) S := by
        rw [h]
    _ = _ := by
        rw [Measure.map_apply measurable_consSeq hS, Measure.prod_apply (measurable_consSeq hS)]
        rfl

/-! ### The clocks add up to infinity -/

/-- The law of one clock. -/
private theorem map_clock (i : ℕ) : popSourceLaw.map (fun ω => (ω i).1) = expMeasure 1 := by
  have := isProbabilityMeasure_expMeasure (one_pos : (0 : ℝ) < 1)
  have h1 : (fun ω : ℕ → ℝ × ℝ => (ω i).1) = Prod.fst ∘ fun ω => ω i := rfl
  rw [h1, ← Measure.map_map measurable_fst (measurable_pi_apply i), popSourceLaw,
    Measure.infinitePi_map_eval, Measure.map_fst_prod, measure_univ, one_smul]

/-- The clocks are nonnegative almost surely. -/
theorem ae_clock_nonneg : ∀ᵐ ω ∂popSourceLaw, ∀ i, 0 ≤ (ω i).1 := by
  refine ae_all_iff.2 fun i => ?_
  have h := ae_nonneg_expMeasure (1 : ℝ)
  rw [← map_clock i] at h
  exact ae_of_ae_map (measurable_fst.comp (measurable_pi_apply i)).aemeasurable h

/-- **The clocks add up to infinity** almost surely: infinitely many of them are at least `1`
(the second Borel–Cantelli lemma), and they are nonnegative. -/
theorem ae_unbounded : ∀ᵐ ω ∂popSourceLaw, ∀ c : ℝ, ∃ n, c ≤ ∑ i ∈ range n, (ω i).1 := by
  set s : ℕ → Set (ℕ → ℝ × ℝ) := fun n => {ω | 1 ≤ (ω n).1} with hs
  have hsm : ∀ n, MeasurableSet (s n) := fun n =>
    measurableSet_le measurable_const (measurable_fst.comp (measurable_pi_apply n))
  have hind : iIndepSet s popSourceLaw := by
    rw [iIndepSet_iff]
    intro S f hf
    have hX : iIndepFun (fun i (ω : ℕ → ℝ × ℝ) => ω i) popSourceLaw :=
      iIndepFun_infinitePi (P := fun _ => sourceLaw) (X := fun _ => id) fun _ => measurable_id
    refine hX.meas_biInter fun i hi => ?_
    refine (MeasurableSpace.generateFrom_le ?_) _ (hf i hi)
    intro u hu
    rw [Set.mem_singleton_iff] at hu
    subst hu
    exact ⟨{p | 1 ≤ p.1}, measurableSet_le measurable_const measurable_fst, rfl⟩
  have hsum : ∑' n, popSourceLaw (s n) = ∞ := by
    have hn : ∀ n, popSourceLaw (s n) = ENNReal.ofReal (Real.exp (-1)) := by
      intro n
      have : s n = (fun ω : ℕ → ℝ × ℝ => (ω n).1) ⁻¹' Set.Ici 1 := rfl
      have hm : Measurable fun ω : ℕ → ℝ × ℝ => (ω n).1 :=
        measurable_fst.comp (measurable_pi_apply n)
      rw [this, ← Measure.map_apply hm measurableSet_Ici, map_clock, ← ofReal_measureReal,
        expMeasure_real_Ici one_pos zero_le_one, one_mul]
    simp_rw [hn]
    exact ENNReal.tsum_const_eq_top_of_ne_zero (by simp [Real.exp_pos])
  have hBC := measure_limsup_eq_one hsm hind hsum
  have hae : ∀ᵐ ω ∂popSourceLaw, ω ∈ limsup s atTop := by
    have hm : MeasurableSet (limsup s atTop) := MeasurableSet.measurableSet_limsup hsm
    exact (mem_ae_iff_prob_eq_one hm).2 hBC
  filter_upwards [hae, ae_clock_nonneg] with ω h1 h2
  have hfreq : ∀ a, ∃ b ≥ a, 1 ≤ (ω b).1 :=
    Filter.frequently_atTop.1 (mem_limsup_iff_frequently_mem.1 h1)
  have hnat : ∀ m : ℕ, ∃ n, (m : ℝ) ≤ ∑ i ∈ range n, (ω i).1 := by
    intro m
    induction m with
    | zero => exact ⟨0, by simp⟩
    | succ m ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨b, hb, hb1⟩ := hfreq n
      refine ⟨b + 1, ?_⟩
      have hsub : insert b (range n) ⊆ range (b + 1) := by
        intro i hi
        rw [Finset.mem_insert, Finset.mem_range] at hi
        rw [Finset.mem_range]
        omega
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => h2 i
      rw [Finset.sum_insert (by simp; omega)] at hle
      push_cast
      linarith
  intro c
  obtain ⟨n, hn⟩ := hnat ⌈c⌉₊
  exact ⟨n, (Nat.le_ceil c).trans hn⟩

end Caster.Hudson
