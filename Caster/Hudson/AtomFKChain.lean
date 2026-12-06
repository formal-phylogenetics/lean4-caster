module

public import Caster.Hudson.AtomPeel

/-!
# The transfers of the populations along the quartet

On a population of the species tree whose rate is that of a list of segments of the chain from an
offset, the killed functional of the population is the transfer of the chain from that offset:

* `fk_remOp`: a population inside a population of the quartet tree (`remOp`);
* `fk_rootFun`: a population of the root population of the quartet tree, below the root of the
  species tree (`rootFun`);
* `fk_root`: the root population of the species tree, of infinite length (`rootFun`), by the
  contraction of `hudsonRoot_eq_of_firstStep`.
-/

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

open Finset MeasureTheory ProbabilityTheory Phylogenetics Wastral
open Caster.Hudson.PairUnit
open scoped ENNReal

namespace Caster.Hudson

variable {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X] (sp : Fin 4 → X)

/-- The integral of a rate on a population, as an integral of the rate of the segments of the
chain from the offset. -/
private theorem integral_rate_shift {ρ' r : ℝ → ℝ} {bot top τ : ℝ}
    (hrate : ∀ h, bot ≤ h → h < top → ρ' h = r (h - τ)) {t v : ℝ} (ht : bot ≤ t) (htv : t ≤ v)
    (hv : v ≤ top) : ∫ h in t..v, ρ' h = ∫ h in (t - τ)..(v - τ), r h := by
  rw [← intervalIntegral.integral_comp_sub_right (fun h => r h) τ]
  exact integral_congr_Ico htv fun h h1 h2 => hrate h (ht.trans h1) (h2.trans_le hv)

/-- **A population inside a population of the quartet tree**: when the rate of the population of
`D` is that of the segments `ss` from the offset `τ`, its killed functional, with the transfer of
the chain from the offset of its top, is the transfer of the chain from the offset of its
bottom. -/
theorem fk_remOp (σ : SpeciesTree X) {ρ : MSCRateField X} (hρ0 : ∀ D h, 0 ≤ ρ D h)
    (hρi : ∀ D a b, IntervalIntegrable (ρ D) volume a b) {R : ℝ} (hR : 0 ≤ R) {lam : ℝ}
    (hlam : 0 ≤ lam) {Λ : ℝ} (hΛ : 6 + 2 * R ≤ Λ)
    (hΛs : ∀ s : State X 2, s.Valid → rate (fun _ => R) s ≤ Λ) {D : Finset X}
    (hD : D ∈ σ.clusters) (hDu : D ≠ univ) {ss : List Seg} (hss : SegsValid ss) {τ : ℝ}
    (hτ : τ ≤ speciesHeight σ D) (htop : speciesHeight σ D + σ.length D ≤ τ + segLength ss)
    (hrate : ∀ h, speciesHeight σ D ≤ h → h < speciesHeight σ D + σ.length D →
      ρ D h = segRateD 0 ss (h - τ))
    {A : Finset (Fin 4)} (hA : atomsIn sp D = A)
    {f : Cfg → ℝ} (hf : ∀ b, 0 ≤ f b ∧ f b ≤ 1) {s : State X 2} (hs : s.Valid)
    (hcov : s.Covers D) :
    hudsonKill sp R lam (speciesHeight σ D + σ.length D) (atomsIn sp D) (ρ D)
        (fun c => remOp A lam R ss (speciesHeight σ D + σ.length D - τ) f c)
        (s, speciesHeight σ D) =
      ENNReal.ofReal (remOp A lam R ss (speciesHeight σ D - τ) f (s.cfg sp)) := by
  subst hA
  have hlen := σ.length_pos D hD hDu
  have hΛ0 : 0 < Λ := by linarith
  refine hudsonKill_eq_of_firstStep (sp := sp) hR hDu (hρi D) (hρ0 D) hlam
    (fun b => remOp_mem hlam hR hss _ hf b)
    (Gc := fun b t => remOp (atomsIn sp D) lam R ss (t - τ) f b)
    (fun b t => remOp_mem hlam hR hss _ hf b) hΛ0 hΛs ?_ hs hcov le_rfl (by linarith)
  intro b t ht₀ ht
  rw [remOp_firstStep_until (A := atomsIn sp D) hlam hR hss hΛ hf b (u := t - τ)
    (a := speciesHeight σ D + σ.length D - τ) (by linarith) (by linarith) (by linarith)]
  refine lintegral_congr_ae ((ae_nonneg_expMeasure Λ).mono fun w hw => ?_)
  dsimp only
  by_cases hc : t - τ + w < speciesHeight σ D + σ.length D - τ
  · have hc' : ((t + w : ℝ) : WithTop ℝ) < ((speciesHeight σ D + σ.length D : ℝ) : WithTop ℝ) :=
      WithTop.coe_lt_coe.2 (by linarith)
    rw [ite_eq_left hc, ite_eq_left hc', integral_rate_shift hrate ht₀ (by linarith) (by linarith),
      mul_assoc, show t + w - τ = t - τ + w by ring]
    rfl
  · have hc' : ¬ ((t + w : ℝ) : WithTop ℝ) <
        ((speciesHeight σ D + σ.length D : ℝ) : WithTop ℝ) := fun h =>
      hc (by have := WithTop.coe_lt_coe.1 h; linarith)
    rw [ite_eq_right hc, ite_eq_right hc', integral_rate_shift hrate ht₀ ht.le le_rfl, mul_assoc]
    rfl

/-- **A population of the root population of the quartet tree below the root**: as `fk_remOp`,
with the root function of the chain. -/
theorem fk_rootFun (σ : SpeciesTree X) {ρ : MSCRateField X} (hρ0 : ∀ D h, 0 ≤ ρ D h)
    (hρi : ∀ D a b, IntervalIntegrable (ρ D) volume a b) {R : ℝ} (hR : 0 ≤ R) {lam : ℝ}
    (hlam : 0 ≤ lam) {Λ : ℝ} (hΛ : 6 + 2 * R ≤ Λ)
    (hΛs : ∀ s : State X 2, s.Valid → rate (fun _ => R) s ≤ Λ) {T : PairTree} (hT : T.Valid)
    {D : Finset X} (hD : D ∈ σ.clusters) (hDu : D ≠ univ) (hA : atomsIn sp D = univ) {τ : ℝ}
    (hτ : τ ≤ speciesHeight σ D)
    (hrate : ∀ h, speciesHeight σ D ≤ h → h < speciesHeight σ D + σ.length D →
      ρ D h = segRateD T.rootRate T.rootSegs (h - τ))
    {s : State X 2} (hs : s.Valid) (hcov : s.Covers D) :
    hudsonKill sp R lam (speciesHeight σ D + σ.length D) (atomsIn sp D) (ρ D)
        (fun c => rootFun T lam R c (speciesHeight σ D + σ.length D - τ))
        (s, speciesHeight σ D) =
      ENNReal.ofReal (rootFun T lam R (s.cfg sp) (speciesHeight σ D - τ)) := by
  have hlen := σ.length_pos D hD hDu
  have hΛ0 : 0 < Λ := by linarith
  refine hudsonKill_eq_of_firstStep (sp := sp) hR hDu (hρi D) (hρ0 D) hlam
    (fun b => rootFun_mem hT hlam hR b _) (Gc := fun b t => rootFun T lam R b (t - τ))
    (fun b t => rootFun_mem hT hlam hR b _) hΛ0 hΛs ?_ hs hcov le_rfl (by linarith)
  intro b t ht₀ ht
  rw [rootFun_firstStep_until hT hlam hR hΛ b (u := t - τ)
    (a := speciesHeight σ D + σ.length D - τ) (by linarith) (by linarith)]
  refine lintegral_congr_ae ((ae_nonneg_expMeasure Λ).mono fun w hw => ?_)
  dsimp only
  have hA' : (univ.filter fun a => sp a ∈ D) = univ := hA
  rw [hA']
  by_cases hc : t - τ + w < speciesHeight σ D + σ.length D - τ
  · have hc' : ((t + w : ℝ) : WithTop ℝ) < ((speciesHeight σ D + σ.length D : ℝ) : WithTop ℝ) :=
      WithTop.coe_lt_coe.2 (by linarith)
    rw [ite_eq_left hc, ite_eq_left hc', integral_rate_shift hrate ht₀ (by linarith) (by linarith),
      mul_assoc, show t + w - τ = t - τ + w by ring]
  · have hc' : ¬ ((t + w : ℝ) : WithTop ℝ) <
        ((speciesHeight σ D + σ.length D : ℝ) : WithTop ℝ) := fun h =>
      hc (by have := WithTop.coe_lt_coe.1 h; linarith)
    rw [ite_eq_right hc, ite_eq_right hc', integral_rate_shift hrate ht₀ ht.le le_rfl, mul_assoc]

/-- The killed SU length of an atom from a height above the segments is the length times the rate
beyond them. -/
private theorem integral_rate_beyond {ρ' : ℝ → ℝ} {T : PairTree} (hT : T.Valid) {τ t₁ : ℝ}
    (hrate : ∀ h, t₁ ≤ h → ρ' h = segRateD T.rootRate T.rootSegs (h - τ))
    (hL : τ + segLength T.rootSegs ≤ t₁) {t v : ℝ} (ht : t₁ ≤ t) (htv : t ≤ v) :
    ∫ h in t..v, ρ' h = (v - t) * T.rootRate := by
  rw [show (v - t) * T.rootRate = ∫ _ in t..v, T.rootRate by simp]
  refine intervalIntegral.integral_congr fun h hh => ?_
  rw [Set.uIcc_of_le htv] at hh
  rw [hrate h (ht.trans hh.1), segRateD_of_le hT.segsR (by linarith [hh.1])]

/-- **The root population of the species tree**: when its rate is that of the root population of
the quartet tree from the offset `τ`, its killed functional is the root function of the chain. -/
theorem fk_root (σ : SpeciesTree X) {ρ : MSCRateField X} (hρ0 : ∀ D h, 0 ≤ ρ D h)
    (hρi : ∀ D a b, IntervalIntegrable (ρ D) volume a b) {R : ℝ} (hR : 0 ≤ R) {lam : ℝ}
    (hlam : 0 ≤ lam) {Λ : ℝ} (hΛ : 6 + 2 * R ≤ Λ)
    (hΛs : ∀ s : State X 2, s.Valid → rate (fun _ => R) s ≤ Λ) {T : PairTree} (hT : T.Valid)
    {τ : ℝ} (hτ : τ ≤ speciesHeight σ univ)
    (hrate : ∀ h, speciesHeight σ univ ≤ h → ρ univ h = segRateD T.rootRate T.rootSegs (h - τ))
    {s : State X 2} (hs : s.Valid) (hcov : s.Covers univ) :
    hudsonRoot sp R lam univ (ρ univ) (s, speciesHeight σ univ) =
      ENNReal.ofReal (rootFun T lam R (s.cfg sp) (speciesHeight σ univ - τ)) := by
  set t₀ := speciesHeight σ univ
  set L := τ + segLength T.rootSegs
  have hΛ0 : 0 < Λ := by linarith
  have := isProbabilityMeasure_expMeasure hΛ0
  have hstep : ∀ b t, t₀ ≤ t → ENNReal.ofReal (rootFun T lam R b (t - τ)) = ∫⁻ w,
      ENNReal.ofReal (Real.exp (-(lam * (apart univ b * ∫ h in t..t + w, ρ univ h))) *
        jumpAvg univ R Λ (fun b' => rootFun T lam R b' (t + w - τ)) b) ∂expMeasure Λ := by
    intro b t ht
    rw [rootFun_firstStep hT hlam hR hΛ b (u := t - τ) (by linarith)]
    refine lintegral_congr_ae ((ae_nonneg_expMeasure Λ).mono fun w hw => ?_)
    dsimp only
    rw [integral_rate_shift (top := t + w + 1) (fun h h1 _ => hrate h (ht.trans h1)) le_rfl
      (by linarith) (by linarith), mul_assoc, show t + w - τ = t - τ + w by ring]
  have hlump : ∀ t, Lumpable fun b => rootFun T lam R b (t - τ) := fun t b b' hb hb' h =>
    rootFun_lump hT hlam hR hb hb' h _
  have hmerged : ∀ b t, b 0 = b 1 → b 2 = b 3 → rootFun T lam R b (t - τ) = 1 :=
    fun b t h01 h23 => rootFun_merged hT hlam hR h01 h23 _
  have hint0 : ∀ t w, 0 ≤ w → 0 ≤ ∫ h in t..t + w, ρ univ h := fun t w hw =>
    intervalIntegral.integral_nonneg (by linarith) fun h _ => hρ0 univ h
  rcases (mul_nonneg hlam hT.2).lt_or_eq with hc | hc
  · -- killing at a positive rate above the segments: no horizon
    set a := max 0 (L - t₀) + 1
    have ha1 : (1 : ℝ) ≤ a := by
      show (1 : ℝ) ≤ max 0 (L - t₀) + 1
      linarith [le_max_left 0 (L - t₀)]
    have haL : L - t₀ + 1 ≤ a := by
      show L - t₀ + 1 ≤ max 0 (L - t₀) + 1
      linarith [le_max_right 0 (L - t₀)]
    set E := Real.exp (-(Λ * a))
    have hE : 0 < E := Real.exp_pos _
    have hc' : Real.exp (-(lam * T.rootRate)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    refine hudsonRoot_eq_of_firstStep (sp := sp) hR (hρi univ) (hρ0 univ) hlam
      (fun b t => rootFun_mem hT hlam hR b _) hlump hmerged hΛ0 hΛs hstep (Tz := ⊤)
      (fun _ _ _ t _ h => absurd (WithTop.coe_lt_top t) h)
      (q := ENNReal.ofReal (1 - E * (1 - Real.exp (-(lam * T.rootRate)))))
      (ENNReal.ofReal_lt_one.2 (by nlinarith)) ?_ hs hcov le_rfl
    intro t ht _ k hk
    have hbound : ∀ᵐ w ∂expMeasure Λ, ENNReal.ofReal (Real.exp (-(lam * (k * ∫ h in t..t + w,
        ρ univ h)))) * {w : ℝ | ((t + w : ℝ) : WithTop ℝ) < ⊤}.indicator 1 w ≤
        (Set.Iio a).indicator 1 w +
          (Set.Ici a).indicator (fun _ => ENNReal.ofReal (Real.exp (-(lam * T.rootRate)))) w := by
      filter_upwards [ae_nonneg_expMeasure Λ] with w hw
      rw [Set.indicator_of_mem (show w ∈ {w : ℝ | ((t + w : ℝ) : WithTop ℝ) < ⊤} from
        WithTop.coe_lt_top _), Pi.one_apply, mul_one]
      have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      by_cases hwa : w < a
      · rw [Set.indicator_of_mem (show w ∈ Set.Iio a from hwa),
          Set.indicator_of_notMem (show w ∉ Set.Ici a from fun h => absurd h (not_le.2 hwa)),
          Pi.one_apply, add_zero, ENNReal.ofReal_le_one, Real.exp_le_one_iff, neg_nonpos]
        exact mul_nonneg hlam (mul_nonneg (by linarith) (hint0 t w hw))
      · rw [not_lt] at hwa
        rw [Set.indicator_of_notMem (show w ∉ Set.Iio a from fun h => absurd hwa (not_le.2 h)),
          Set.indicator_of_mem (show w ∈ Set.Ici a from hwa), zero_add]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg ?_))
        have hsplit := intervalIntegral.integral_add_adjacent_intervals (hρi univ t (t + w - 1))
          (hρi univ (t + w - 1) (t + w))
        have h1 : 0 ≤ ∫ h in t..t + w - 1, ρ univ h :=
          intervalIntegral.integral_nonneg (by linarith) fun h _ => hρ0 univ h
        have h2 : ∫ h in t + w - 1..t + w, ρ univ h = (t + w - (t + w - 1)) * T.rootRate :=
          integral_rate_beyond hT (t₁ := t + w - 1) (fun h h1 => hrate h (by linarith))
            (by linarith) le_rfl (by linarith)
        have hI : T.rootRate ≤ ∫ h in t..t + w, ρ univ h := by
          rw [← hsplit, h2]; linarith
        have : lam * T.rootRate ≤ lam * (k * ∫ h in t..t + w, ρ univ h) := by
          refine mul_le_mul_of_nonneg_left ?_ hlam
          nlinarith [hT.2]
        exact this
    refine (lintegral_mono_ae hbound).trans_eq ?_
    rw [lintegral_add_left (measurable_one.indicator measurableSet_Iio),
      lintegral_indicator_one measurableSet_Iio,
      lintegral_Ici_expMeasure_of_const hΛ0 (by positivity) measurable_const fun _ _ => rfl,
      ← ofReal_measureReal (measure_ne_top _ _), expMeasure_real_Iio hΛ0 (by positivity),
      ← ENNReal.ofReal_mul hE.le, ← ENNReal.ofReal_add (by
        have := Real.exp_le_one_iff.2 (show -(Λ * a) ≤ 0 by nlinarith [le_max_left 0 (L - t₀)])
        linarith) (by positivity)]
    congr 1
    ring
  · -- no killing above the segments: the horizon `L`
    have hzero : ∀ s' : State X 2, s'.Valid → s'.Covers univ → ∀ t, t₀ ≤ t →
        ¬ ((t : WithTop ℝ) < (L : WithTop ℝ)) →
        hudsonRoot sp R lam univ (ρ univ) (s', t) =
          ENNReal.ofReal (rootFun T lam R (s'.cfg sp) (t - τ)) := by
      intro s' _ _ t ht hL
      rw [WithTop.coe_lt_coe, not_lt] at hL
      rw [rootFun, remOp_of_le hT.segsR (by linarith), ← hc, rootVal_zero hR, ENNReal.ofReal_one]
      unfold hudsonRoot
      have hkill : ∀ F, lam * rootKill sp univ (ρ univ) (s'.cfg sp) t F = 0 := by
        intro F
        unfold rootKill
        rw [Finset.mul_sum]
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [integral_rate_beyond hT (t₁ := t) (fun h h1 => hrate h (ht.trans h1)) hL le_rfl
          (le_max_left _ _), mul_left_comm, ← hc, mul_zero]
      simp only [hkill, neg_zero, Real.exp_zero, ENNReal.ofReal_one, lintegral_const,
        measure_univ, mul_one]
    refine hudsonRoot_eq_of_firstStep (sp := sp) hR (hρi univ) (hρ0 univ) hlam
      (fun b t => rootFun_mem hT hlam hR b _) hlump hmerged hΛ0 hΛs hstep
      (Tz := (L : WithTop ℝ)) hzero
      (q := ENNReal.ofReal (1 - Real.exp (-(Λ * (L - t₀)))))
      (ENNReal.ofReal_lt_one.2 (by linarith [Real.exp_pos (-(Λ * (L - t₀)))])) ?_ hs hcov le_rfl
    intro t ht _ k _
    have hmeas : MeasurableSet {w : ℝ | ((t + w : ℝ) : WithTop ℝ) < (L : WithTop ℝ)} := by
      simp only [WithTop.coe_lt_coe]
      exact measurableSet_lt (measurable_const.add measurable_id) measurable_const
    refine (lintegral_mono_ae ?_).trans ((lintegral_indicator_one hmeas).trans_le
      (expMeasure_lt_top_le hΛ0 ht))
    filter_upwards [ae_nonneg_expMeasure Λ] with w hw
    refine mul_le_of_le_one_left bot_le ?_
    rw [ENNReal.ofReal_le_one, Real.exp_le_one_iff, neg_nonpos]
    exact mul_nonneg hlam (mul_nonneg (Nat.cast_nonneg k) (hint0 t w hw))

end Caster.Hudson
