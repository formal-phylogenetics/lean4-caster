module

public import Caster.Hudson.AtomKill

/-!
# The killed functional of a population is the transfer of the chain

In a population of finite length, away from the root, the killed functional of the atoms of a pair
unit (`hudsonKill`) depends on the entering state only through its configuration, and is the
transfer of the chain of `Caster.Hudson.PairUnit.Chain` (`hudsonKill_eq_of_firstStep`): both have
the same first-step equation against one clock, since the events of the state, read through the
configuration, are the moves of the chain (`State.sum_events_cfg`), and the largest difference
between them over the heights above `t₀` is at most `1 - e^{-Λ (T - t₀)}` times itself.
-/

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

open Finset MeasureTheory ProbabilityTheory Phylogenetics Wastral
open Caster.Hudson.PairUnit
open scoped ENNReal

namespace Caster.Hudson

variable {X : Type*} [Fintype X] [DecidableEq X] {sp : Fin 4 → X}

/-- In a valid state covering `C`, the atoms carried are those of the species of `C`. -/
private theorem State.active_eq_of_covers {s : State X 2} (hs : s.Valid) {C : Finset X}
    (hC : C ≠ univ) (hcov : s.Covers C) : s.active sp = univ.filter fun a => sp a ∈ C := by
  have hnf := State.found_eq_none_of_covers hs hC hcov
  ext a
  simp only [State.active, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨l, hl, ha⟩
    exact hcov.leafSet_subset (State.tree_mem_forest hl ha.1) ha.2
  · intro ha
    have hx : sp a ∈ lineageTaxa (s.forest (atomSite a)) :=
      (hcov (atomSite a)).symm.subset (Finset.mem_toList.2 ha)
    obtain ⟨T, hT, hxT⟩ := List.mem_flatMap.1 hx
    rw [State.forest_eq, hnf, Option.toList_none, List.append_nil] at hT
    obtain ⟨l, hl, hlT⟩ := List.mem_filterMap.1 hT
    unfold Lineage.siteTree at hlT
    split_ifs at hlT with hj
    cases Option.some_inj.1 hlT
    exact ⟨l, hl, hj, List.mem_toFinset.2 hxT⟩

theorem ofReal_list_sum_map' {α : Type*} (l : List α) (g : α → ℝ) (hg : ∀ a ∈ l, 0 ≤ g a) :
    ENNReal.ofReal (l.map g).sum = (l.map fun a => ENNReal.ofReal (g a)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
      ENNReal.ofReal_add (hg a List.mem_cons_self)
        (List.sum_nonneg fun x hx => by
          obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
          exact hg b (List.mem_cons_of_mem _ hb)),
      ih fun b hb => hg b (List.mem_cons_of_mem _ hb)]

/-- **The jumps of the chain against a clock `Λ`, through the events of the state.** -/
private theorem State.ofReal_jumpAvg {R : ℝ} (hR : 0 ≤ R) {s : State X 2} (hs : s.Valid)
    {C : Finset X} (hC : C ≠ univ) (hcov : s.Covers C) {Λ : ℝ} (hΛ : 0 < Λ)
    (hsΛ : rate (fun _ => R) s ≤ Λ) (t : ℝ) {Q : Cfg → ℝ} (hQ : ∀ b, 0 ≤ Q b) :
    ENNReal.ofReal (jumpAvg (s.active sp) R Λ Q (s.cfg sp)) =
      (((events (fun _ => R) s).map fun p => ENNReal.ofReal p.2 *
          ENNReal.ofReal (Q (((s.apply p.1 t).settle).cfg sp))).sum +
        ENNReal.ofReal (Λ - rate (fun _ => R) s) * ENNReal.ofReal (Q (s.cfg sp))) /
        ENNReal.ofReal Λ := by
  have hpush := State.sum_events_cfg (sp := sp) (R := R) hs hC hcov t Q
  have hnum : (∑ p ∈ mergePairs (s.active sp) (s.cfg sp), Q (mergeCfg (s.cfg sp) p)) +
      R * ∑ l ∈ splitLabels (s.active sp) (s.cfg sp), Q (splitCfg (s.cfg sp) l) +
      (Λ - ((mergePairs (s.active sp) (s.cfg sp)).card +
        R * (splitLabels (s.active sp) (s.cfg sp)).card)) * Q (s.cfg sp) =
      ((events (fun _ => R) s).map fun p => p.2 * Q (((s.apply p.1 t).settle).cfg sp)).sum +
        (Λ - rate (fun _ => R) s) * Q (s.cfg sp) := by
    rw [hpush]
    unfold jumps evRate
    ring
  have hev : ∀ p ∈ events (fun _ => R) s, 0 ≤ p.2 * Q (((s.apply p.1 t).settle).cfg sp) :=
    fun p hp => mul_nonneg (events_nonneg (fun _ => hR) p hp) (hQ _)
  unfold jumpAvg
  rw [hnum, ENNReal.ofReal_div_of_pos hΛ,
    ENNReal.ofReal_add (List.sum_nonneg fun x hx => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
        exact hev p hp)
      (mul_nonneg (sub_nonneg.2 hsΛ) (hQ _)),
    ofReal_list_sum_map' _ _ hev, ENNReal.ofReal_mul (sub_nonneg.2 hsΛ)]
  congr 3
  refine List.map_congr_left fun p hp => ?_
  rw [ENNReal.ofReal_mul (events_nonneg (fun _ => hR) p hp)]

theorem list_sum_mul_le_add {α : Type*} (l : List α) (a x y : α → ℝ≥0∞) (D : ℝ≥0∞)
    (h : ∀ i ∈ l, x i ≤ y i + D) :
    (l.map fun i => a i * x i).sum ≤ (l.map fun i => a i * y i).sum + D * (l.map a).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 : a i * x i ≤ a i * (y i + D) := mul_le_mul' le_rfl (h i List.mem_cons_self)
    have h2 := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
    calc a i * x i + (l.map fun i => a i * x i).sum
        ≤ a i * (y i + D) + ((l.map fun i => a i * y i).sum + D * (l.map a).sum) :=
          add_le_add h1 h2
      _ = _ := by ring

/-- The rates of the events add up to the total rate. -/
theorem sum_ofReal_rates {R : ℝ} (hR : 0 ≤ R) (s : State X 2) :
    ((events (fun _ => R) s).map fun p => ENNReal.ofReal p.2).sum =
      ENNReal.ofReal (rate (fun _ => R) s) := by
  rw [rate, ofReal_list_sum_map' _ _ fun p hp => events_nonneg (fun _ => hR) p hp]

/-- **The killed functional of a population is the transfer of the chain**, for a class `Kc` of
valid states closed under the events: a function `Gc` of the configuration and the height, with
values in `[0, 1]`, that has the first-step equation of the chain against the clock `Λ` at every
height in `[t₀, T)`, and whose jumps are those of the events of the states of `Kc`, is the
killed functional there. -/
private theorem hudsonKill_eq_of_firstStep' [Nonempty X] {R : ℝ} (hR : 0 ≤ R) (A : Finset (Fin 4))
    {ρ' : ℝ → ℝ} (hρ' : ∀ a b, IntervalIntegrable ρ' volume a b)
    (hρ0 : ∀ h, 0 ≤ ρ' h) {lam : ℝ} (hlam : 0 ≤ lam) {T t₀ : ℝ} {f : Cfg → ℝ}
    (hf : ∀ b, 0 ≤ f b ∧ f b ≤ 1) {Gc : Cfg → ℝ → ℝ} (hG : ∀ b t, 0 ≤ Gc b t ∧ Gc b t ≤ 1)
    {Λ : ℝ} (hΛ : 0 < Λ) (hΛs : ∀ s : State X 2, s.Valid → rate (fun _ => R) s ≤ Λ)
    (Kc : State X 2 → Prop) (hKv : ∀ s, Kc s → s.Valid)
    (hKe : ∀ s, Kc s → ∀ e, s.IsEvent e → ∀ t, Kc ((s.apply e t).settle))
    (hpush : ∀ s, Kc s → ∀ t', ENNReal.ofReal (jumpAvg A R Λ (fun b' => Gc b' t') (s.cfg sp)) =
      (((events (fun _ => R) s).map fun p => ENNReal.ofReal p.2 *
          ENNReal.ofReal (Gc (((s.apply p.1 t').settle).cfg sp) t')).sum +
        ENNReal.ofReal (Λ - rate (fun _ => R) s) * ENNReal.ofReal (Gc (s.cfg sp) t')) /
        ENNReal.ofReal Λ)
    (hstep : ∀ b t, t₀ ≤ t → t < T → ENNReal.ofReal (Gc b t) = ∫⁻ w,
      (if ((t + w : ℝ) : WithTop ℝ) < (T : WithTop ℝ) then
        ENNReal.ofReal (Real.exp (-(lam * (apart A b * ∫ h in t..t + w, ρ' h))) *
          jumpAvg A R Λ (fun b' => Gc b' (t + w)) b)
      else ENNReal.ofReal (Real.exp (-(lam * (apart A b * ∫ h in t..T, ρ' h))) * f b))
        ∂expMeasure Λ)
    {s : State X 2} (hs : Kc s) {t : ℝ} (ht₀ : t₀ ≤ t) (ht : t < T) :
    hudsonKill sp R lam T A ρ' f (s, t) = ENNReal.ofReal (Gc (s.cfg sp) t) := by
  set HK := hudsonKill sp R lam T A ρ' f
  have := isProbabilityMeasure_expMeasure hΛ
  have hΛ0 : ENNReal.ofReal Λ ≠ 0 := by simpa using hΛ
  -- the class of states
  let K : State X 2 → ℝ → Prop := fun x t' => Kc x ∧ t₀ ≤ t' ∧ t' < T
  -- the killed functional is at most one
  have hkill0 : ∀ b t' v, 0 ≤ killSum sp A ρ' b t' T v := fun b t' v =>
    Finset.sum_nonneg fun a _ => intervalIntegral.integral_nonneg (le_max_left _ _)
      fun u _ => hρ0 u
  have hHK1 : ∀ x t', HK (x, t') ≤ 1 := by
    intro x t'
    refine (lintegral_mono fun ω => ?_).trans_eq (by rw [lintegral_const, measure_univ, one_mul])
    unfold killG
    rw [ENNReal.ofReal_le_one]
    calc _ ≤ 1 * 1 := mul_le_mul (Real.exp_le_one_iff.2 (neg_nonpos.2
            (mul_nonneg hlam (hkill0 _ _ _)))) (hf _).2 (hf _).1 zero_le_one
      _ = 1 := one_mul 1
  set D₁ := ⨆ (x : State X 2) (t' : ℝ) (_ : K x t'),
    (HK (x, t') - ENNReal.ofReal (Gc (x.cfg sp) t')) with hD₁
  set D₂ := ⨆ (x : State X 2) (t' : ℝ) (_ : K x t'),
    (ENNReal.ofReal (Gc (x.cfg sp) t') - HK (x, t')) with hD₂
  have hle₁ : ∀ x t', K x t' → HK (x, t') ≤ ENNReal.ofReal (Gc (x.cfg sp) t') + D₁ := by
    intro x t' hk
    rw [add_comm]
    exact tsub_le_iff_right.1 (le_iSup_of_le x (le_iSup_of_le t'
      (le_iSup (f := fun (_ : K x t') => _) hk)))
  have hle₂ : ∀ x t', K x t' → ENNReal.ofReal (Gc (x.cfg sp) t') ≤ HK (x, t') + D₂ := by
    intro x t' hk
    rw [add_comm]
    exact tsub_le_iff_right.1 (le_iSup_of_le x (le_iSup_of_le t'
      (le_iSup (f := fun (_ : K x t') => _) hk)))
  set q := ENNReal.ofReal (1 - Real.exp (-(Λ * (T - t₀))))
  have hq : q < 1 := by
    rw [ENNReal.ofReal_lt_one]
    linarith [Real.exp_pos (-(Λ * (T - t₀)))]
  -- the steps of the class stay in it
  have hK : ∀ x t', K x t' → ∀ w, 0 ≤ w → t' + w < T → ∀ p ∈ events (fun _ => R) x,
      K ((x.apply p.1 (t' + w)).settle) (t' + w) := by
    intro x t' hk w hw htw p hp
    have he : x.IsEvent p.1 := isEvent_of_mem_events (List.mem_map_of_mem hp)
    exact ⟨hKe x hk.1 p.1 he _, by linarith [hk.2.1], htw⟩
  -- the integrands of the two first steps
  have hfirst : ∀ x t', K x t' → ∀ (D : ℝ≥0∞) (B : State X 2 → ℝ → ℝ≥0∞)
      (B' : State X 2 → ℝ → ℝ≥0∞),
      (∀ y u, K y u → B y u ≤ B' y u + D) →
      ∀ w, 0 ≤ w → ((t' + w : ℝ) : WithTop ℝ) < (T : WithTop ℝ) →
        ENNReal.ofReal (Real.exp (-(lam *
          ((A.filter fun a => x.cfg sp a ≠ x.cfg sp (partner a)).card *
            ∫ h in t'..t' + w, ρ' h)))) *
          ((((events (fun _ => R) x).map fun p => ENNReal.ofReal p.2 *
            B ((x.apply p.1 (t' + w)).settle) (t' + w)).sum +
            ENNReal.ofReal (Λ - rate (fun _ => R) x) * B x (t' + w)) / ENNReal.ofReal Λ) ≤
        ENNReal.ofReal (Real.exp (-(lam *
          ((A.filter fun a => x.cfg sp a ≠ x.cfg sp (partner a)).card *
            ∫ h in t'..t' + w, ρ' h)))) *
          ((((events (fun _ => R) x).map fun p => ENNReal.ofReal p.2 *
            B' ((x.apply p.1 (t' + w)).settle) (t' + w)).sum +
            ENNReal.ofReal (Λ - rate (fun _ => R) x) * B' x (t' + w)) / ENNReal.ofReal Λ) + D := by
    intro x t' hk D B B' hB w hw hlt
    have htw : t' + w < T := WithTop.coe_lt_coe.1 hlt
    have hkx : K x (t' + w) := ⟨hk.1, by linarith [hk.2.1], htw⟩
    have hsum := list_sum_mul_le_add (events (fun _ => R) x) (fun p => ENNReal.ofReal p.2)
      (fun p => B ((x.apply p.1 (t' + w)).settle) (t' + w))
      (fun p => B' ((x.apply p.1 (t' + w)).settle) (t' + w)) D
      fun p hp => hB _ _ (hK x t' hk w hw htw p hp)
    have hstay : ENNReal.ofReal (Λ - rate (fun _ => R) x) * B x (t' + w) ≤
        ENNReal.ofReal (Λ - rate (fun _ => R) x) * (B' x (t' + w) + D) :=
      mul_le_mul' le_rfl (hB x (t' + w) hkx)
    have hnum : ((events (fun _ => R) x).map fun p => ENNReal.ofReal p.2 *
        B ((x.apply p.1 (t' + w)).settle) (t' + w)).sum +
        ENNReal.ofReal (Λ - rate (fun _ => R) x) * B x (t' + w) ≤
        (((events (fun _ => R) x).map fun p => ENNReal.ofReal p.2 *
          B' ((x.apply p.1 (t' + w)).settle) (t' + w)).sum +
          ENNReal.ofReal (Λ - rate (fun _ => R) x) * B' x (t' + w)) + D * ENNReal.ofReal Λ := by
      have hrate := sum_ofReal_rates hR x
      have hsplit : ENNReal.ofReal Λ = ENNReal.ofReal (rate (fun _ => R) x) +
          ENNReal.ofReal (Λ - rate (fun _ => R) x) := by
        rw [← ENNReal.ofReal_add (rate_nonneg_of (fun _ => hR) x)
          (sub_nonneg.2 (hΛs x (hKv x hk.1)))]
        ring_nf
      calc _ ≤ ((events (fun _ => R) x).map fun p => ENNReal.ofReal p.2 *
            B' ((x.apply p.1 (t' + w)).settle) (t' + w)).sum +
            D * ((events (fun _ => R) x).map fun p => ENNReal.ofReal p.2).sum +
            ENNReal.ofReal (Λ - rate (fun _ => R) x) * (B' x (t' + w) + D) := add_le_add hsum hstay
        _ = _ := by rw [hrate, hsplit]; ring
    have hE : ENNReal.ofReal (Real.exp (-(lam * ((A.filter fun a => x.cfg sp a ≠
        x.cfg sp (partner a)).card * ∫ h in t'..t' + w, ρ' h)))) ≤ 1 := by
      rw [ENNReal.ofReal_le_one, Real.exp_le_one_iff, neg_nonpos]
      exact mul_nonneg hlam (mul_nonneg (Nat.cast_nonneg _)
        (intervalIntegral.integral_nonneg (by linarith) fun u _ => hρ0 u))
    calc _ ≤ ENNReal.ofReal (Real.exp (-(lam * ((A.filter fun a => x.cfg sp a ≠
          x.cfg sp (partner a)).card * ∫ h in t'..t' + w, ρ' h)))) *
          (((((events (fun _ => R) x).map fun p => ENNReal.ofReal p.2 *
            B' ((x.apply p.1 (t' + w)).settle) (t' + w)).sum +
            ENNReal.ofReal (Λ - rate (fun _ => R) x) * B' x (t' + w)) + D * ENNReal.ofReal Λ) /
              ENNReal.ofReal Λ) := mul_le_mul' le_rfl (ENNReal.div_le_div_right hnum _)
      _ = ENNReal.ofReal (Real.exp (-(lam * ((A.filter fun a => x.cfg sp a ≠
          x.cfg sp (partner a)).card * ∫ h in t'..t' + w, ρ' h)))) *
          ((((events (fun _ => R) x).map fun p => ENNReal.ofReal p.2 *
            B' ((x.apply p.1 (t' + w)).settle) (t' + w)).sum +
            ENNReal.ofReal (Λ - rate (fun _ => R) x) * B' x (t' + w)) / ENNReal.ofReal Λ) +
          ENNReal.ofReal (Real.exp (-(lam * ((A.filter fun a => x.cfg sp a ≠
          x.cfg sp (partner a)).card * ∫ h in t'..t' + w, ρ' h)))) * D := by
          rw [ENNReal.add_div, ENNReal.mul_div_cancel_right hΛ0 ENNReal.ofReal_ne_top, mul_add]
      _ ≤ _ := add_le_add le_rfl (mul_le_of_le_one_left zero_le hE)
  -- the chain integrand through the events
  have hjump : ∀ x t', K x t' → ∀ w,
      ENNReal.ofReal (Real.exp (-(lam * (apart A (x.cfg sp) * ∫ h in t'..t' + w, ρ' h))) *
        jumpAvg A R Λ (fun b' => Gc b' (t' + w)) (x.cfg sp)) =
      ENNReal.ofReal (Real.exp (-(lam * ((A.filter fun a => x.cfg sp a ≠
          x.cfg sp (partner a)).card * ∫ h in t'..t' + w, ρ' h)))) *
        ((((events (fun _ => R) x).map fun p => ENNReal.ofReal p.2 *
          ENNReal.ofReal (Gc (((x.apply p.1 (t' + w)).settle).cfg sp) (t' + w))).sum +
          ENNReal.ofReal (Λ - rate (fun _ => R) x) * ENNReal.ofReal (Gc (x.cfg sp) (t' + w))) /
            ENNReal.ofReal Λ) := by
    intro x t' hk w
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le, hpush x hk.1 (t' + w)]
    rfl
  have hmeasI : ∀ t' (D : ℝ≥0∞), Measurable fun w : ℝ =>
      {w : ℝ | ((t' + w : ℝ) : WithTop ℝ) < (T : WithTop ℝ)}.indicator (fun _ => D) w :=
    fun t' D => Measurable.indicator measurable_const
      (Measurable.measurableSet_coe_lt (measurable_const_add t') _)
  have hstep₁ : ∀ x t', K x t' → HK (x, t') ≤ ENNReal.ofReal (Gc (x.cfg sp) t') + q * D₁ := by
    intro x t' hk
    obtain ⟨hxk, ht0', ht'⟩ := hk
    have hx := hKv x hxk
    rw [show HK (x, t') = hudsonKill sp R lam T A ρ' f (x, t') from rfl,
      hudsonKill_firstStep (sp := sp) hR hρ' lam T f hx hΛ (hΛs x hx) ht'.le,
      hstep (x.cfg sp) t' ht0' ht']
    calc _ ≤ ∫⁻ w, ((if ((t' + w : ℝ) : WithTop ℝ) < (T : WithTop ℝ) then
          ENNReal.ofReal (Real.exp (-(lam * (apart A (x.cfg sp) * ∫ h in t'..t' + w, ρ' h))) *
            jumpAvg A R Λ (fun b' => Gc b' (t' + w)) (x.cfg sp))
          else ENNReal.ofReal (Real.exp (-(lam * (apart A (x.cfg sp) * ∫ h in t'..T, ρ' h))) *
            f (x.cfg sp))) +
          {w : ℝ | ((t' + w : ℝ) : WithTop ℝ) < (T : WithTop ℝ)}.indicator (fun _ => D₁) w)
          ∂expMeasure Λ := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_nonneg_expMeasure Λ] with w hw
          by_cases hlt : ((t' + w : ℝ) : WithTop ℝ) < (T : WithTop ℝ)
          · rw [ite_eq_left hlt, ite_eq_left hlt, Set.indicator_of_mem (show w ∈ {w : ℝ |
              ((t' + w : ℝ) : WithTop ℝ) < (T : WithTop ℝ)} from hlt), hjump x t' ⟨hxk, ht0', ht'⟩]
            exact hfirst x t' ⟨hxk, ht0', ht'⟩ D₁ (fun y u => HK (y, u))
              (fun y u => ENNReal.ofReal (Gc (y.cfg sp) u)) hle₁ w hw hlt
          · rw [ite_eq_right hlt, ite_eq_right hlt]
            exact le_self_add
      _ = _ := by
          rw [lintegral_add_right _ (hmeasI t' D₁),
            lintegral_indicator_const (Measurable.measurableSet_coe_lt (measurable_const_add t') _)]
      _ ≤ _ := by
          rw [mul_comm q]
          exact add_le_add le_rfl (mul_le_mul' le_rfl (expMeasure_lt_top_le hΛ ht0'))
  have hstep₂ : ∀ x t', K x t' → ENNReal.ofReal (Gc (x.cfg sp) t') ≤ HK (x, t') + q * D₂ := by
    intro x t' hk
    obtain ⟨hxk, ht0', ht'⟩ := hk
    have hx := hKv x hxk
    rw [show HK (x, t') = hudsonKill sp R lam T A ρ' f (x, t') from rfl,
      hudsonKill_firstStep (sp := sp) hR hρ' lam T f hx hΛ (hΛs x hx) ht'.le,
      hstep (x.cfg sp) t' ht0' ht']
    set IH : ℝ → ℝ≥0∞ := fun w => if ((t' + w : ℝ) : WithTop ℝ) < (T : WithTop ℝ) then
      ENNReal.ofReal (Real.exp (-(lam * ((A.filter fun a => x.cfg sp a ≠
          x.cfg sp (partner a)).card * ∫ h in t'..t' + w, ρ' h)))) *
        ((((events (fun _ => R) x).map fun p => ENNReal.ofReal p.2 *
          hudsonKill sp R lam T A ρ' f ((x.apply p.1 (t' + w)).settle, t' + w)).sum +
          ENNReal.ofReal (Λ - rate (fun _ => R) x) * hudsonKill sp R lam T A ρ' f (x, t' + w)) /
            ENNReal.ofReal Λ)
      else ENNReal.ofReal (Real.exp (-(lam * ((A.filter fun a => x.cfg sp a ≠
          x.cfg sp (partner a)).card * ∫ h in t'..T, ρ' h))) * f (x.cfg sp)) with hIH
    calc _ ≤ ∫⁻ w, (IH w +
          {w : ℝ | ((t' + w : ℝ) : WithTop ℝ) < (T : WithTop ℝ)}.indicator (fun _ => D₂) w)
          ∂expMeasure Λ := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_nonneg_expMeasure Λ] with w hw
          by_cases hlt : ((t' + w : ℝ) : WithTop ℝ) < (T : WithTop ℝ)
          · rw [hIH]
            simp only
            rw [ite_eq_left hlt, ite_eq_left hlt, Set.indicator_of_mem (show w ∈ {w : ℝ |
              ((t' + w : ℝ) : WithTop ℝ) < (T : WithTop ℝ)} from hlt), hjump x t' ⟨hxk, ht0', ht'⟩]
            exact hfirst x t' ⟨hxk, ht0', ht'⟩ D₂
              (fun y u => ENNReal.ofReal (Gc (y.cfg sp) u)) (fun y u => HK (y, u)) hle₂ w hw hlt
          · rw [hIH]
            simp only
            rw [ite_eq_right hlt, ite_eq_right hlt]
            exact le_self_add
      _ = _ := by
          rw [lintegral_add_right _ (hmeasI t' D₂),
            lintegral_indicator_const (Measurable.measurableSet_coe_lt (measurable_const_add t') _)]
      _ ≤ _ := by
          rw [mul_comm q]
          exact add_le_add le_rfl (mul_le_mul' le_rfl (expMeasure_lt_top_le hΛ ht0'))
  have hD₁q : D₁ ≤ q * D₁ := iSup₂_le fun x t' => iSup_le fun hk =>
    tsub_le_iff_left.2 (hstep₁ x t' hk)
  have hD₂q : D₂ ≤ q * D₂ := iSup₂_le fun x t' => iSup_le fun hk =>
    tsub_le_iff_left.2 (hstep₂ x t' hk)
  have hD₁top : D₁ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    (iSup₂_le fun x t' => iSup_le fun _ => tsub_le_self.trans (hHK1 x t'))
  have hD₂top : D₂ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    (iSup₂_le fun x t' => iSup_le fun _ => tsub_le_self.trans
      (ENNReal.ofReal_le_one.2 (hG _ _).2))
  have h1 := hle₁ s t ⟨hs, ht₀, ht⟩
  have h2 := hle₂ s t ⟨hs, ht₀, ht⟩
  rw [hudson_eq_zero_of_le_mul hD₁top hq hD₁q, add_zero] at h1
  rw [hudson_eq_zero_of_le_mul hD₂top hq hD₂q, add_zero] at h2
  exact le_antisymm h1 h2

/-- **The killed functional of a population away from the root is the transfer of the chain**:
`hudsonKill_eq_of_firstStep'` for the valid states covering a cluster `C ≠ univ`, whose events
push forward to the moves of the chain (`State.ofReal_jumpAvg`). -/
theorem hudsonKill_eq_of_firstStep [Nonempty X] {R : ℝ} (hR : 0 ≤ R) {C : Finset X}
    (hC : C ≠ univ) {ρ' : ℝ → ℝ} (hρ' : ∀ a b, IntervalIntegrable ρ' volume a b)
    (hρ0 : ∀ h, 0 ≤ ρ' h) {lam : ℝ} (hlam : 0 ≤ lam) {T t₀ : ℝ} {f : Cfg → ℝ}
    (hf : ∀ b, 0 ≤ f b ∧ f b ≤ 1) {Gc : Cfg → ℝ → ℝ} (hG : ∀ b t, 0 ≤ Gc b t ∧ Gc b t ≤ 1)
    {Λ : ℝ} (hΛ : 0 < Λ) (hΛs : ∀ s : State X 2, s.Valid → rate (fun _ => R) s ≤ Λ)
    (hstep : ∀ b t, t₀ ≤ t → t < T → ENNReal.ofReal (Gc b t) = ∫⁻ w,
      (if ((t + w : ℝ) : WithTop ℝ) < (T : WithTop ℝ) then
        ENNReal.ofReal (Real.exp (-(lam * (apart (univ.filter fun a => sp a ∈ C) b *
          ∫ h in t..t + w, ρ' h))) *
          jumpAvg (univ.filter fun a => sp a ∈ C) R Λ (fun b' => Gc b' (t + w)) b)
      else ENNReal.ofReal (Real.exp (-(lam * (apart (univ.filter fun a => sp a ∈ C) b *
          ∫ h in t..T, ρ' h))) * f b)) ∂expMeasure Λ)
    {s : State X 2} (hs : s.Valid) (hcov : s.Covers C) {t : ℝ} (ht₀ : t₀ ≤ t) (ht : t < T) :
    hudsonKill sp R lam T (univ.filter fun a => sp a ∈ C) ρ' f (s, t) =
      ENNReal.ofReal (Gc (s.cfg sp) t) :=
  hudsonKill_eq_of_firstStep' hR _ hρ' hρ0 hlam hf hG hΛ hΛs
    (fun x => x.Valid ∧ x.Covers C) (fun x hx => hx.1)
    (fun x hx e he t' => ⟨hx.1.apply_settle he t', hx.2.apply_settle he t'⟩)
    (fun x hx t' => by
      rw [← State.active_eq_of_covers hx.1 hC hx.2]
      exact State.ofReal_jumpAvg hR hx.1 hC hx.2 hΛ (hΛs x hx.1) t' fun b' => (hG _ _).1)
    hstep ⟨hs, hcov⟩ ht₀ ht

end Caster.Hudson
