module

public import Caster.Hudson.PairDecode
public import Caster.Hudson.PairPopulation

/-!
# The law of a pair of sites depends only on its pair view

In a population of finite length `T`, the law of the pair view of the state leaving it depends on
the entering state only through its pair view and on the rates only through the total rate `R`
between the two sites (`pairLeaveP_eq`): two valid settled states, of genomes of any numbers of
sites, with the same pair view and the same `R`, give the same law. So does the law of the
eventual forests of the two sites, in any population (`pairEvP_eq`).

## Proof

Both laws have a first-step equation against one fast clock `Λ` (`popSourceLaw_firstStep_unif`).
Over the events of either state, weighted by their rates, a function of the pair view after the
event adds up to the same sum over the moves of the pair view (`sum_events_pairView`). So the
largest difference between the two laws, over the pairs of states with the same pair view and the
heights above a given `t₀`, is at most the probability `1 - e^{-Λ (T - t₀)}` of an event before
the top times itself, hence zero. For the eventual forests, the largest difference over the pairs
of states with a given number of trees of the two sites is at most `1 - 1 / Λ` times itself,
since the trees of a site with two trees or more coalesce at rate at least `1`.
-/

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

open Finset MeasureTheory ProbabilityTheory Phylogenetics Wastral Set
open scoped ENNReal

namespace Caster.Hudson

variable {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}

/-! ### The state leaving a population, read step by step -/

open Classical in
/-- The state leaving a population, or the empty state when the lineages never leave. -/
def outPopD (r : ℕ → ℝ) (top : WithTop ℝ) (st : State X k × ℝ) (ω : ℕ → ℝ × ℝ) : State X k :=
  if ∃ n, stepPop r top (ω n) (runPop r top n st ω) = none then outPop r top st ω
  else State.empty

/-- After a step that does not leave, the run is the run from the next state. -/
private theorem runPop_succ_of_step {r : ℕ → ℝ} {top : WithTop ℝ} {st st' : State X k × ℝ}
    {ω : ℕ → ℝ × ℝ} (h : stepPop r top (ω 0) st = some st') (n : ℕ) :
    runPop r top (n + 1) st ω = runPop r top n st' fun m => ω (m + 1) := by
  rw [runPop, h]

/-- The state leaving a population is the run at any step at which the lineages leave. -/
private theorem outPop_eq_of_stop {r : ℕ → ℝ} {top : WithTop ℝ} {st : State X k × ℝ}
    {ω : ℕ → ℝ × ℝ} {n : ℕ} (h : stepPop r top (ω n) (runPop r top n st ω) = none) :
    outPop r top st ω = (runPop r top n st ω).1 := by
  classical
  have hex : ∃ n, stepPop r top (ω n) (runPop r top n st ω) = none := ⟨n, h⟩
  rw [outPop, dite_eq_left_of_eq_true (eq_true hex)]
  have hle : Nat.find hex ≤ n := Nat.find_min' hex h
  have := runPop_of_stopped r top (Nat.find hex) st ω (Nat.find_spec hex)
    (fun m hm => Nat.find_min hex hm) (n - Nat.find hex)
  rw [Nat.add_sub_cancel' hle] at this
  rw [this]

/-- **The state leaving a population after a first step** is the state leaving it from the next
state. -/
theorem outPopD_of_step {r : ℕ → ℝ} {top : WithTop ℝ} {st st' : State X k × ℝ}
    {ω : ℕ → ℝ × ℝ} (h : stepPop r top (ω 0) st = some st') :
    outPopD r top st ω = outPopD r top st' fun m => ω (m + 1) := by
  classical
  have hiff : (∃ n, stepPop r top (ω n) (runPop r top n st ω) = none) ↔
      ∃ n, stepPop r top (ω (n + 1)) (runPop r top n st' fun m => ω (m + 1)) = none := by
    constructor
    · rintro ⟨n, hn⟩
      rcases n with _ | n
      · rw [show runPop r top 0 st ω = st from rfl, h] at hn
        exact absurd hn (by simp)
      · exact ⟨n, by rwa [runPop_succ_of_step h] at hn⟩
    · rintro ⟨n, hn⟩
      exact ⟨n + 1, by rwa [runPop_succ_of_step h]⟩
  unfold outPopD
  by_cases hs : ∃ n, stepPop r top (ω n) (runPop r top n st ω) = none
  · obtain ⟨n, hn⟩ := hiff.1 hs
    rw [ite_eq_left hs, ite_eq_left ⟨n, hn⟩, outPop_eq_of_stop hn]
    have hn' : stepPop r top (ω (n + 1)) (runPop r top (n + 1) st ω) = none := by
      rwa [runPop_succ_of_step h]
    rw [outPop_eq_of_stop hn', runPop_succ_of_step h]
  · rw [ite_eq_right hs, ite_eq_right (fun h' => hs (hiff.2 h'))]

/-- When the lineages leave at once, the state leaving is the entering state. -/
theorem outPopD_of_none {r : ℕ → ℝ} {top : WithTop ℝ} {st : State X k × ℝ}
    {ω : ℕ → ℝ × ℝ} (h : stepPop r top (ω 0) st = none) : outPopD r top st ω = st.1 := by
  classical
  have h0 : stepPop r top (ω 0) (runPop r top 0 st ω) = none := h
  unfold outPopD
  rw [ite_eq_left ⟨0, h0⟩, outPop_eq_of_stop h0]
  rfl

/-- In a population of finite length, the two readings of the state leaving agree almost
surely. -/
theorem ae_outPopD_eq {r : ℕ → ℝ} (hr : ∀ b, 0 ≤ r b) (T : ℝ) {st : State X k × ℝ}
    (hst : st.1.Valid) : ∀ᵐ ω ∂popSourceLaw, outPopD r T st ω = outPop r T st ω := by
  classical
  filter_upwards [ae_stops hr T hst] with ω hω
  unfold outPopD
  rw [ite_eq_left hω]

/-- The pair view of the state leaving a population, read step by step, is measurable along a
good family. -/
theorem GoodState.measurable_pairView_outPopD [Nonempty X] {Ω : Type*} [MeasurableSpace Ω]
    {S : Ω → State X k × ℝ} (hS : GoodState S) (r : ℕ → ℝ) (top : WithTop ℝ)
    {W : Ω → ℕ → ℝ × ℝ} (hW : Measurable W) (a a' : Fin k) :
    Measurable fun q => pairView a a' (outPopD r top (S q) (W q)) := by
  classical
  obtain ⟨x⟩ := ‹Nonempty X›
  have hstop : MeasurableSet {q | ∃ n, Caster.Hudson.stepPop r top (W q n)
      (Caster.Hudson.runPop r top n (S q) (W q)) = none} := by
    have : {q | ∃ n, Caster.Hudson.stepPop r top (W q n)
        (Caster.Hudson.runPop r top n (S q) (W q)) = none} =
        ⋃ n, {q | Caster.Hudson.stepPop r top (W q n)
          (Caster.Hudson.runPop r top n (S q) (W q)) = none} := by
      ext q; simp
    rw [this]
    exact MeasurableSet.iUnion fun n => hS.measurableSet_stop x r top hW n
  have e : (fun q => pairView a a' (outPopD r top (S q) (W q))) = fun q =>
      if ∃ n, Caster.Hudson.stepPop r top (W q n)
          (Caster.Hudson.runPop r top n (S q) (W q)) = none then
        pairView a a' (Caster.Hudson.outPop r top (S q) (W q)) else pairView a a' State.empty := by
    funext q
    unfold outPopD
    split_ifs <;> rfl
  rw [e]
  exact Measurable.ite hstop ((hS.outPop x r top hW (measurable_const (a := (0 : ℝ)))
    ).measurable_pairView a a') measurable_const

/-! ### The first step against a fast clock -/

/-- **A first-step equation against a faster clock**: a function of the height that evolves by
the first event of a clock of rate `a` evolves by the first event of a clock of rate `Λ ≥ a`, after
which nothing happens with probability `1 - a / Λ`. -/
private theorem lintegral_faster_clock {a Λ : ℝ} (ha : 0 < a) (haΛ : a ≤ Λ) (top : WithTop ℝ)
    (c : ℝ≥0∞) {H g : ℝ → ℝ≥0∞} (hg : Measurable g)
    (hH : ∀ t, H t = ∫⁻ w, (if ((t + w : ℝ) : WithTop ℝ) < top then
      g (t + w) / ENNReal.ofReal a else c) ∂expMeasure a) (t : ℝ) :
    H t = ∫⁻ w, (if ((t + w : ℝ) : WithTop ℝ) < top then
      (g (t + w) + ENNReal.ofReal (Λ - a) * H (t + w)) / ENNReal.ofReal Λ else c)
      ∂expMeasure Λ := by
  have := isProbabilityMeasure_expMeasure ha
  have hΛ : 0 < Λ := ha.trans_le haΛ
  have := isProbabilityMeasure_expMeasure hΛ
  have ha0 : ENNReal.ofReal a ≠ 0 := by simpa using ha
  have hΛ0 : ENNReal.ofReal Λ ≠ 0 := by simpa using hΛ
  set φ : ℝ → ℝ≥0∞ := fun w => if ((t + w : ℝ) : WithTop ℝ) < top then
    g (t + w) / ENNReal.ofReal a else c
  have hφ : Measurable φ :=
    Measurable.ite (Measurable.measurableSet_coe_lt (measurable_const_add t) top)
      ((hg.comp (measurable_const_add t)).div_const _) measurable_const
  rw [hH t, hudson_lintegral_expMeasure_mix ha haΛ hφ]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_nonneg_expMeasure Λ] with w hw
  have hint : ∫⁻ w', φ (w + w') ∂expMeasure a = H (t + w) := by
    rw [hH (t + w)]
    simp only [φ, add_assoc]
  rw [hint]
  by_cases hlt : ((t + w : ℝ) : WithTop ℝ) < top
  · simp only [φ, ite_eq_left hlt]
    rw [ENNReal.mul_div_cancel ha0 ENNReal.ofReal_ne_top]
  · rw [ite_eq_right hlt]
    have hHc : H (t + w) = c := by
      rw [hH (t + w)]
      have : ∀ᵐ w' ∂expMeasure a, (if (((t + w) + w' : ℝ) : WithTop ℝ) < top then
          g ((t + w) + w') / ENNReal.ofReal a else c) = c := by
        filter_upwards [ae_nonneg_expMeasure a] with w' hw'
        rw [ite_eq_right]
        intro h
        exact hlt (lt_of_le_of_lt (by exact_mod_cast (by linarith : t + w ≤ t + w + w')) h)
      rw [lintegral_congr_ae this, lintegral_const, measure_univ, mul_one]
    simp only [φ, ite_eq_right hlt, hHc]
    rw [← add_mul, ← ENNReal.ofReal_add ha.le (by linarith), add_sub_cancel, mul_comm,
      ENNReal.mul_div_cancel_right hΛ0 ENNReal.ofReal_ne_top]

theorem rate_nonneg_of {r : ℕ → ℝ} (hr : ∀ b, 0 ≤ r b) (s : State X k) : 0 ≤ rate r s :=
  List.sum_nonneg fun x hx => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    exact events_nonneg hr p hp

/-- With total rate `0`, every event has rate `0`. -/
private theorem events_eq_zero_of_rate {r : ℕ → ℝ} (hr : ∀ b, 0 ≤ r b) {s : State X k}
    (h : rate r s = 0) : ∀ p ∈ events r s, p.2 = 0 := by
  intro p hp
  have h0 : ∀ x ∈ (events r s).map Prod.snd, 0 ≤ x := fun x hx => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
    exact events_nonneg hr q hq
  have h1 := List.single_le_sum h0 _ (List.mem_map.2 ⟨p, hp, rfl⟩)
  rw [show ((events r s).map Prod.snd).sum = rate r s from rfl, h] at h1
  exact le_antisymm h1 (events_nonneg hr p hp)

/-- The probability that the pair view of the state leaving a population is in `B`. -/
def pairLeaveP (r : ℕ → ℝ) (T : ℝ) (a a' : Fin k) (B : Set (PairView X))
    (st : State X k × ℝ) : ℝ≥0∞ :=
  popSourceLaw {ω | pairView a a' (outPopD r T st ω) ∈ B}

theorem GoodState.measurable_pairLeaveP [Nonempty X] {Ω : Type*} [MeasurableSpace Ω]
    {S : Ω → State X k × ℝ} (hS : GoodState S) (r : ℕ → ℝ) (T : ℝ) (a a' : Fin k)
    {B : Set (PairView X)} (hB : MeasurableSet B) :
    Measurable fun q => pairLeaveP r T a a' B (S q) := by
  have hm := (hS.comp measurable_fst).measurable_pairView_outPopD (Ω := Ω × (ℕ → ℝ × ℝ)) r T
    measurable_snd a a'
  exact measurable_measure_prodMk_left (hm hB)

/-- **The first step of an observable of the run, against a fast clock** `Λ` at least the total
rate: for an observable `Φ` that follows the first step and is `φ₀` of the state when the lineages
leave at once. -/
theorem popSourceLaw_firstStep_unif [Nonempty X] {r : ℕ → ℝ} (hr : ∀ b, 0 ≤ r b)
    (top : WithTop ℝ) {β : Type*} [MeasurableSpace β] (Φ : State X k × ℝ → (ℕ → ℝ × ℝ) → β)
    {s : State X k} (φ₀ : β)
    (hshift : ∀ (t' : ℝ) (st' : State X k × ℝ) (ω : ℕ → ℝ × ℝ),
      stepPop r top (ω 0) (s, t') = some st' → Φ (s, t') ω = Φ st' fun m => ω (m + 1))
    (hnone : ∀ (t' : ℝ) (ω : ℕ → ℝ × ℝ), stepPop r top (ω 0) (s, t') = none →
      Φ (s, t') ω = φ₀)
    (hmeas : ∀ (Ω : Type) [MeasurableSpace Ω] (S : Ω → State X k × ℝ) (W : Ω → ℕ → ℝ × ℝ),
      GoodState S → Measurable W → Measurable fun q => Φ (S q) (W q))
    {Λ : ℝ} (hΛ : 0 < Λ) (hsΛ : rate r s ≤ Λ) {B : Set β}
    (hB : MeasurableSet B) (t : ℝ) :
    popSourceLaw {ω | Φ (s, t) ω ∈ B} = ∫⁻ w, (if ((t + w : ℝ) : WithTop ℝ) < top then
      (((events r s).map fun p => ENNReal.ofReal p.2 *
          popSourceLaw {ω | Φ ((s.apply p.1 (t + w)).settle, t + w) ω ∈ B}).sum +
        ENNReal.ofReal (Λ - rate r s) * popSourceLaw {ω | Φ (s, t + w) ω ∈ B}) / ENNReal.ofReal Λ
      else B.indicator 1 φ₀) ∂expMeasure Λ := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have := isProbabilityMeasure_expMeasure hΛ
  have hΛ0 : ENNReal.ofReal Λ ≠ 0 := by simpa using hΛ
  have hP : ∀ (Ω : Type) [MeasurableSpace Ω] (S : Ω → State X k × ℝ), GoodState S →
      Measurable fun q => popSourceLaw {ω | Φ (S q) ω ∈ B} := by
    intro Ω _ S hS
    exact measurable_measure_prodMk_left
      ((hmeas (Ω × (ℕ → ℝ × ℝ)) _ _ (hS.comp measurable_fst) measurable_snd) hB)
  rcases (rate_nonneg_of hr s).lt_or_eq with hpos | hzero
  · have hfs : ∀ t', popSourceLaw {ω | Φ (s, t') ω ∈ B} = ∫⁻ w, (if ((t' + w : ℝ) : WithTop ℝ) <
        top then ((events r s).map fun p => ENNReal.ofReal p.2 *
          popSourceLaw {ω | Φ ((s.apply p.1 (t' + w)).settle, t' + w) ω ∈ B}).sum /
          ENNReal.ofReal (rate r s)
        else B.indicator 1 φ₀) ∂expMeasure (rate r s) := by
      intro t'
      exact popSourceLaw_firstStep hr top Φ φ₀ (st := (s, t')) hpos
        (fun st' ω h => hshift t' st' ω h) (fun ω h => hnone t' ω h)
        (hmeas (ℕ → ℝ × ℝ) _ _ (GoodState.const (s, t')) measurable_id)
        (fun e => hmeas (ℝ × (ℕ → ℝ × ℝ)) _ _ ((GoodState.const (s, t')).applySettle x e
          (measurable_const.add measurable_fst)) measurable_snd) hB
    have hg : Measurable fun t' => ((events r s).map fun p => ENNReal.ofReal p.2 *
        popSourceLaw {ω | Φ ((s.apply p.1 t').settle, t') ω ∈ B}).sum :=
      hudson_measurable_list_sum _ _ fun p _ => (hP ℝ _ ((GoodState.const (s, (0 : ℝ))).applySettle
        (Ω := ℝ) x p.1 measurable_id)).const_mul _
    exact lintegral_faster_clock hpos hsΛ top _ hg hfs t
  · have hnone' : ∀ (t' : ℝ) (ω : ℕ → ℝ × ℝ), stepPop r top (ω 0) (s, t') = none := by
      intro t' ω
      simp [stepPop, ← hzero]
    have hconst : ∀ t', popSourceLaw {ω | Φ (s, t') ω ∈ B} = B.indicator 1 φ₀ := by
      intro t'
      have : {ω | Φ (s, t') ω ∈ B} = {_ω | φ₀ ∈ B} := by
        ext ω
        simp [hnone t' ω (hnone' t' ω)]
      rw [this]
      by_cases h : φ₀ ∈ B <;> simp [h]
    have hev : ∀ w, ((events r s).map fun p => ENNReal.ofReal p.2 *
        popSourceLaw {ω | Φ ((s.apply p.1 (t + w)).settle, t + w) ω ∈ B}).sum = 0 := by
      intro w
      refine List.sum_eq_zero fun y hy => ?_
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
      rw [events_eq_zero_of_rate hr hzero.symm p hp, ENNReal.ofReal_zero, zero_mul]
    rw [hconst t]
    rw [lintegral_congr fun w => by
      rw [hconst (t + w), hev w, zero_add, ← hzero, sub_zero, mul_comm,
        ENNReal.mul_div_cancel_right hΛ0 ENNReal.ofReal_ne_top, ite_self]]
    rw [lintegral_const, measure_univ, mul_one]

/-- **The first step of the pair view leaving a population, against a fast clock** `Λ` at least
the total rate. -/
private theorem pairLeaveP_firstStep [Nonempty X] {r : ℕ → ℝ} (hr : ∀ b, 0 ≤ r b) (T : ℝ)
    {s : State X k} (a a' : Fin k) {Λ : ℝ} (hΛ : 0 < Λ) (hsΛ : rate r s ≤ Λ)
    {B : Set (PairView X)} (hB : MeasurableSet B) (t : ℝ) :
    pairLeaveP r T a a' B (s, t) = ∫⁻ w, (if ((t + w : ℝ) : WithTop ℝ) < (T : WithTop ℝ) then
      (((events r s).map fun p => ENNReal.ofReal p.2 *
          pairLeaveP r T a a' B ((s.apply p.1 (t + w)).settle, t + w)).sum +
        ENNReal.ofReal (Λ - rate r s) * pairLeaveP r T a a' B (s, t + w)) / ENNReal.ofReal Λ
      else B.indicator 1 (pairView a a' s)) ∂expMeasure Λ :=
  popSourceLaw_firstStep_unif hr (T : WithTop ℝ) (fun st ω => pairView a a' (outPopD r T st ω))
    (pairView a a' s) (fun t' st' ω h => by simp only [outPopD_of_step h])
    (fun t' ω h => by simp only [outPopD_of_none h])
    (fun Ω _ S W hS hW => hS.measurable_pairView_outPopD r T hW a a') hΛ hsΛ hB t

/-! ### Comparing two genomes with the same pair view -/

/-- **One step of two genomes with the same pair view**: when a function `G₁` of the states of the
first genome is at most a function `G₂` of the states of the second plus `D` of their pair view
whenever their pair views agree, the same holds for their first-step sums against a clock `Λ`, with
the first-step sum of `D`. -/
private theorem sum_events_compare {k₁ k₂ : ℕ} {r₁ r₂ : ℕ → ℝ} (hr₁ : ∀ b, 0 ≤ r₁ b)
    (hr₂ : ∀ b, 0 ≤ r₂ b) {a₁ a₁' : Fin k₁} {a₂ a₂' : Fin k₂} (h₁ : a₁ < a₁') (h₂ : a₂ < a₂')
    (hR : pairRate r₁ a₁ a₁' = pairRate r₂ a₂ a₂') {x₁ : State X k₁} {x₂ : State X k₂}
    (hv₁ : x₁.Valid) (hs₁ : x₁.Settled) (hv₂ : x₂.Valid) (hs₂ : x₂.Settled)
    (he : pairView a₁ a₁' x₁ = pairView a₂ a₂' x₂) (u : ℝ) {Λ : ℝ} (hΛ₁ : rate r₁ x₁ ≤ Λ)
    (hΛ₂ : rate r₂ x₂ ≤ Λ) (G₁ : State X k₁ → ℝ≥0∞) (G₂ : State X k₂ → ℝ≥0∞)
    (hG₁ : ∀ y, G₁ y ≤ 1) (D : PairView X → ℝ≥0∞)
    (hD : ∀ (y₁ : State X k₁) (y₂ : State X k₂), y₁.Valid → y₁.Settled → y₂.Valid →
      y₂.Settled → pairView a₁ a₁' y₁ = pairView a₂ a₂' y₂ →
        G₁ y₁ ≤ G₂ y₂ + D (pairView a₂ a₂' y₂)) :
    ((events r₁ x₁).map fun p => ENNReal.ofReal p.2 * G₁ ((x₁.apply p.1 u).settle)).sum +
        ENNReal.ofReal (Λ - rate r₁ x₁) * G₁ x₁ ≤
      ((events r₂ x₂).map fun p => ENNReal.ofReal p.2 * G₂ ((x₂.apply p.1 u).settle)).sum +
        ENNReal.ofReal (Λ - rate r₂ x₂) * G₂ x₂ +
      (((events r₂ x₂).map fun p => ENNReal.ofReal p.2 *
          D (pairView a₂ a₂' ((x₂.apply p.1 u).settle))).sum +
        ENNReal.ofReal (Λ - rate r₂ x₂) * D (pairView a₂ a₂' x₂)) := by
  set o := pairView a₁ a₁' x₁ with ho
  -- the largest value of `G₁` over the states of the first genome with a given view
  let M : PairView X → ℝ≥0∞ := fun o' =>
    ⨆ (y : State X k₁) (_ : y.Valid ∧ y.Settled ∧ pairView a₁ a₁' y = o'), G₁ y
  have hM1 : ∀ y : State X k₁, y.Valid → y.Settled → G₁ y ≤ M (pairView a₁ a₁' y) :=
    fun y hy hys => le_iSup₂ (f := fun (y' : State X k₁)
      (_ : y'.Valid ∧ y'.Settled ∧ pairView a₁ a₁' y' = pairView a₁ a₁' y) => G₁ y') y
      ⟨hy, hys, rfl⟩
  have hM2 : ∀ y : State X k₂, y.Valid → y.Settled →
      M (pairView a₂ a₂' y) ≤ G₂ y + D (pairView a₂ a₂' y) :=
    fun y hy hys => iSup₂_le fun y₁ h => hD y₁ y h.1 h.2.1 hy hys h.2.2
  have hMle : ∀ o', M o' ≤ 1 := fun o' => iSup₂_le fun y _ => hG₁ y
  have hMne : M o ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hMle o)
  -- the first sums, through the view
  have hid₁ := sum_events_pairView hr₁ hv₁ hs₁ h₁ u M
  have hid₂ := sum_events_pairView hr₂ hv₂ hs₂ h₂ u M
  rw [← he, ← hR] at hid₂
  have hlam₁ : ENNReal.ofReal (rate r₁ x₁) + ENNReal.ofReal (Λ - rate r₁ x₁) =
      ENNReal.ofReal Λ := by
    rw [← ENNReal.ofReal_add (rate_nonneg_of hr₁ x₁) (by linarith)]
    ring_nf
  have hlam₂ : ENNReal.ofReal (rate r₂ x₂) + ENNReal.ofReal (Λ - rate r₂ x₂) =
      ENNReal.ofReal Λ := by
    rw [← ENNReal.ofReal_add (rate_nonneg_of hr₂ x₂) (by linarith)]
    ring_nf
  set A₁ := ((events r₁ x₁).map fun p => ENNReal.ofReal p.2 *
    M (pairView a₁ a₁' ((x₁.apply p.1 u).settle))).sum
  set A₂ := ((events r₂ x₂).map fun p => ENNReal.ofReal p.2 *
    M (pairView a₂ a₂' ((x₂.apply p.1 u).settle))).sum
  set c := ENNReal.ofReal (o.rate (pairRate r₁ a₁ a₁')) * M o
  have hc : c ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hMne
  have hA : A₁ + ENNReal.ofReal (Λ - rate r₁ x₁) * M o =
      A₂ + ENNReal.ofReal (Λ - rate r₂ x₂) * M o := by
    refine (ENNReal.add_left_inj hc).1 ?_
    set Φ := ∑ P ∈ o.objs.powersetCard 2, M (o.coal P u) +
      ENNReal.ofReal (pairRate r₁ a₁ a₁') * ∑ ℓ ∈ o.2.2, M (o.unlink ℓ)
    calc A₁ + ENNReal.ofReal (Λ - rate r₁ x₁) * M o + c
        = (A₁ + c) + ENNReal.ofReal (Λ - rate r₁ x₁) * M o := by ring
      _ = (Φ + ENNReal.ofReal (rate r₁ x₁) * M o) + ENNReal.ofReal (Λ - rate r₁ x₁) * M o := by
          rw [hid₁]
      _ = Φ + ENNReal.ofReal Λ * M o := by rw [← hlam₁, add_mul]; ring
      _ = (Φ + ENNReal.ofReal (rate r₂ x₂) * M o) + ENNReal.ofReal (Λ - rate r₂ x₂) * M o := by
          rw [← hlam₂, add_mul]; ring
      _ = (A₂ + c) + ENNReal.ofReal (Λ - rate r₂ x₂) * M o := by rw [hid₂]
      _ = A₂ + ENNReal.ofReal (Λ - rate r₂ x₂) * M o + c := by ring
  calc _ ≤ A₁ + ENNReal.ofReal (Λ - rate r₁ x₁) * M o := by
        refine add_le_add (List.sum_le_sum fun p hp => ?_) (mul_le_mul' le_rfl ?_)
        · have he' : x₁.IsEvent p.1 := isEvent_of_mem_events (List.mem_map_of_mem hp)
          exact mul_le_mul' le_rfl (hM1 _ (hv₁.apply_settle he' u) (State.settled_settle _))
        · exact hM1 x₁ hv₁ hs₁
    _ = A₂ + ENNReal.ofReal (Λ - rate r₂ x₂) * M o := hA
    _ ≤ ((events r₂ x₂).map fun p => ENNReal.ofReal p.2 * (G₂ ((x₂.apply p.1 u).settle) +
          D (pairView a₂ a₂' ((x₂.apply p.1 u).settle)))).sum +
          ENNReal.ofReal (Λ - rate r₂ x₂) * (G₂ x₂ + D (pairView a₂ a₂' x₂)) := by
        refine add_le_add (List.sum_le_sum fun p hp => ?_) (mul_le_mul' le_rfl ?_)
        · have he' : x₂.IsEvent p.1 := isEvent_of_mem_events (List.mem_map_of_mem hp)
          exact mul_le_mul' le_rfl (hM2 _ (hv₂.apply_settle he' u) (State.settled_settle _))
        · rw [he]
          exact hM2 x₂ hv₂ hs₂
    _ = _ := by
        simp only [mul_add]
        rw [List.sum_map_add]
        ring

/-- `sum_events_compare` with a constant `D`. -/
private theorem sum_events_compare_const {k₁ k₂ : ℕ} {r₁ r₂ : ℕ → ℝ} (hr₁ : ∀ b, 0 ≤ r₁ b)
    (hr₂ : ∀ b, 0 ≤ r₂ b) {a₁ a₁' : Fin k₁} {a₂ a₂' : Fin k₂} (h₁ : a₁ < a₁') (h₂ : a₂ < a₂')
    (hR : pairRate r₁ a₁ a₁' = pairRate r₂ a₂ a₂') {x₁ : State X k₁} {x₂ : State X k₂}
    (hv₁ : x₁.Valid) (hs₁ : x₁.Settled) (hv₂ : x₂.Valid) (hs₂ : x₂.Settled)
    (he : pairView a₁ a₁' x₁ = pairView a₂ a₂' x₂) (u : ℝ) {Λ : ℝ} (hΛ₁ : rate r₁ x₁ ≤ Λ)
    (hΛ₂ : rate r₂ x₂ ≤ Λ) (G₁ : State X k₁ → ℝ≥0∞) (G₂ : State X k₂ → ℝ≥0∞)
    (hG₁ : ∀ y, G₁ y ≤ 1) (D : ℝ≥0∞)
    (hD : ∀ (y₁ : State X k₁) (y₂ : State X k₂), y₁.Valid → y₁.Settled → y₂.Valid →
      y₂.Settled → pairView a₁ a₁' y₁ = pairView a₂ a₂' y₂ → G₁ y₁ ≤ G₂ y₂ + D) :
    ((events r₁ x₁).map fun p => ENNReal.ofReal p.2 * G₁ ((x₁.apply p.1 u).settle)).sum +
        ENNReal.ofReal (Λ - rate r₁ x₁) * G₁ x₁ ≤
      ((events r₂ x₂).map fun p => ENNReal.ofReal p.2 * G₂ ((x₂.apply p.1 u).settle)).sum +
        ENNReal.ofReal (Λ - rate r₂ x₂) * G₂ x₂ + ENNReal.ofReal Λ * D := by
  refine (sum_events_compare hr₁ hr₂ h₁ h₂ hR hv₁ hs₁ hv₂ hs₂ he u hΛ₁ hΛ₂ G₁ G₂ hG₁
    (fun _ => D) hD).trans_eq ?_
  rw [List.sum_map_mul_right, hudson_ofReal_list_sum _ (events_nonneg hr₂),
    show ((events r₂ x₂).map Prod.snd).sum = rate r₂ x₂ from rfl, ← add_mul,
    ← ENNReal.ofReal_add (rate_nonneg_of hr₂ x₂) (by linarith)]
  ring_nf

/-- The probability that an exponential time of rate `Λ` comes before the top, from a height above
`t₀`, is at most `1 - e^{-Λ (T - t₀)}`. -/
theorem expMeasure_lt_top_le {Λ : ℝ} (hΛ : 0 < Λ) {T t₀ t : ℝ} (ht : t₀ ≤ t) :
    expMeasure Λ {w | ((t + w : ℝ) : WithTop ℝ) < (T : WithTop ℝ)} ≤
      ENNReal.ofReal (1 - Real.exp (-(Λ * (T - t₀)))) := by
  have := isProbabilityMeasure_expMeasure hΛ
  have hset : {w : ℝ | ((t + w : ℝ) : WithTop ℝ) < (T : WithTop ℝ)} = Iio (T - t) := by
    ext w
    simp only [Set.mem_ofPred_eq, WithTop.coe_lt_coe, Set.mem_Iio]
    constructor <;> intro h <;> linarith
  rw [hset]
  rcases le_or_gt (T - t) 0 with h | h
  · calc expMeasure Λ (Iio (T - t)) ≤ expMeasure Λ (Iio 0) := measure_mono (Iio_subset_Iio h)
      _ = 0 := expMeasure_Iio_zero Λ
      _ ≤ _ := bot_le
  · rw [← ofReal_measureReal (measure_ne_top _ _), expMeasure_real_Iio hΛ h.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have : Real.exp (-(Λ * (T - t₀))) ≤ Real.exp (-(Λ * (T - t))) :=
      Real.exp_le_exp.2 (by nlinarith)
    linarith

/-- **Two genomes with the same pair view, in a population of finite length**: the probability
that the pair view leaving it is in `B` is at most as large for the first as for the second. -/
private theorem pairLeaveP_le [Nonempty X] {k₁ k₂ : ℕ} {r₁ r₂ : ℕ → ℝ} (hr₁ : ∀ b, 0 ≤ r₁ b)
    (hr₂ : ∀ b, 0 ≤ r₂ b) {a₁ a₁' : Fin k₁} {a₂ a₂' : Fin k₂} (h₁ : a₁ < a₁') (h₂ : a₂ < a₂')
    (hR : pairRate r₁ a₁ a₁' = pairRate r₂ a₂ a₂') (T : ℝ) {B : Set (PairView X)}
    (hB : MeasurableSet B) {s₁ : State X k₁} {s₂ : State X k₂} (hv₁ : s₁.Valid)
    (hs₁ : s₁.Settled) (hv₂ : s₂.Valid) (hs₂ : s₂.Settled)
    (he : pairView a₁ a₁' s₁ = pairView a₂ a₂' s₂) (t : ℝ) :
    pairLeaveP r₁ T a₁ a₁' B (s₁, t) ≤ pairLeaveP r₂ T a₂ a₂' B (s₂, t) := by
  set t₀ := t
  set N := Fintype.card X
  set Λ : ℝ := max (max ((((k₁ * N).choose 2 : ℕ) : ℝ) +
      (k₁ * N : ℕ) * ((List.range k₁).map r₁).sum)
    ((((k₂ * N).choose 2 : ℕ) : ℝ) + (k₂ * N : ℕ) * ((List.range k₂).map r₂).sum)) 1 with hΛdef
  have hΛ : 0 < Λ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hΛ₁ : ∀ x : State X k₁, x.Valid → rate r₁ x ≤ Λ := fun x hx =>
    (rate_le hr₁ hx).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hΛ₂ : ∀ x : State X k₂, x.Valid → rate r₂ x ≤ Λ := fun x hx =>
    (rate_le hr₂ hx).trans ((le_max_right _ _).trans (le_max_left _ _))
  have := isProbabilityMeasure_expMeasure hΛ
  have hΛ0 : ENNReal.ofReal Λ ≠ 0 := by simpa using hΛ
  let C : State X k₁ → State X k₂ → ℝ → Prop := fun x₁ x₂ t' =>
    x₁.Valid ∧ x₁.Settled ∧ x₂.Valid ∧ x₂.Settled ∧ pairView a₁ a₁' x₁ = pairView a₂ a₂' x₂ ∧
      t₀ ≤ t'
  set D := ⨆ (x₁ : State X k₁) (x₂ : State X k₂) (t' : ℝ) (_ : C x₁ x₂ t'),
    (pairLeaveP r₁ T a₁ a₁' B (x₁, t') - pairLeaveP r₂ T a₂ a₂' B (x₂, t')) with hDdef
  have hD : ∀ x₁ x₂ t', C x₁ x₂ t' →
      pairLeaveP r₁ T a₁ a₁' B (x₁, t') ≤ pairLeaveP r₂ T a₂ a₂' B (x₂, t') + D := by
    intro x₁ x₂ t' hc
    rw [add_comm]
    exact tsub_le_iff_right.1 (le_iSup_of_le x₁ (le_iSup_of_le x₂ (le_iSup_of_le t'
      (le_iSup (f := fun (_ : C x₁ x₂ t') => _) hc))))
  set q := ENNReal.ofReal (1 - Real.exp (-(Λ * (T - t₀))))
  have hq : q < 1 := by
    rw [ENNReal.ofReal_lt_one]
    linarith [Real.exp_pos (-(Λ * (T - t₀)))]
  -- one step
  have hstep : ∀ x₁ x₂ t', C x₁ x₂ t' →
      pairLeaveP r₁ T a₁ a₁' B (x₁, t') ≤ pairLeaveP r₂ T a₂ a₂' B (x₂, t') + q * D := by
    intro x₁ x₂ t' hc
    obtain ⟨hx₁, hxs₁, hx₂, hxs₂, hxe, ht'⟩ := hc
    rw [pairLeaveP_firstStep hr₁ T a₁ a₁' hΛ (hΛ₁ x₁ hx₁) hB t',
      pairLeaveP_firstStep hr₂ T a₂ a₂' hΛ (hΛ₂ x₂ hx₂) hB t']
    set I₂ : ℝ → ℝ≥0∞ := fun w => if ((t' + w : ℝ) : WithTop ℝ) < (T : WithTop ℝ) then
      (((events r₂ x₂).map fun p => ENNReal.ofReal p.2 *
          pairLeaveP r₂ T a₂ a₂' B ((x₂.apply p.1 (t' + w)).settle, t' + w)).sum +
        ENNReal.ofReal (Λ - rate r₂ x₂) * pairLeaveP r₂ T a₂ a₂' B (x₂, t' + w)) /
          ENNReal.ofReal Λ
      else B.indicator 1 (pairView a₂ a₂' x₂) with hI₂
    have hpt : ∀ᵐ w ∂expMeasure Λ, (if ((t' + w : ℝ) : WithTop ℝ) < (T : WithTop ℝ) then
        (((events r₁ x₁).map fun p => ENNReal.ofReal p.2 *
            pairLeaveP r₁ T a₁ a₁' B ((x₁.apply p.1 (t' + w)).settle, t' + w)).sum +
          ENNReal.ofReal (Λ - rate r₁ x₁) * pairLeaveP r₁ T a₁ a₁' B (x₁, t' + w)) /
            ENNReal.ofReal Λ
        else B.indicator 1 (pairView a₁ a₁' x₁)) ≤
        I₂ w + {w | ((t' + w : ℝ) : WithTop ℝ) < (T : WithTop ℝ)}.indicator (fun _ => D) w := by
      filter_upwards [ae_nonneg_expMeasure Λ] with w hw
      simp only [hI₂]
      by_cases hlt : ((t' + w : ℝ) : WithTop ℝ) < (T : WithTop ℝ)
      · rw [ite_eq_left hlt, ite_eq_left hlt, indicator_of_mem (show w ∈ {w : ℝ |
          ((t' + w : ℝ) : WithTop ℝ) < (T : WithTop ℝ)} from hlt)]
        have hcmp := sum_events_compare_const hr₁ hr₂ h₁ h₂ hR hx₁ hxs₁ hx₂ hxs₂ hxe (t' + w)
          (hΛ₁ x₁ hx₁) (hΛ₂ x₂ hx₂) (fun y => pairLeaveP r₁ T a₁ a₁' B (y, t' + w))
          (fun y => pairLeaveP r₂ T a₂ a₂' B (y, t' + w)) (fun y => prob_le_one) D
          (fun y₁ y₂ hy₁ hys₁ hy₂ hys₂ hye => hD y₁ y₂ (t' + w)
            ⟨hy₁, hys₁, hy₂, hys₂, hye, by linarith⟩)
        calc _ ≤ (((events r₂ x₂).map fun p => ENNReal.ofReal p.2 *
              pairLeaveP r₂ T a₂ a₂' B ((x₂.apply p.1 (t' + w)).settle, t' + w)).sum +
              ENNReal.ofReal (Λ - rate r₂ x₂) * pairLeaveP r₂ T a₂ a₂' B (x₂, t' + w) +
              ENNReal.ofReal Λ * D) / ENNReal.ofReal Λ := ENNReal.div_le_div_right hcmp _
          _ = _ := by
            rw [ENNReal.add_div, mul_comm (ENNReal.ofReal Λ) D,
              ENNReal.mul_div_cancel_right hΛ0 ENNReal.ofReal_ne_top]
      · rw [ite_eq_right hlt, ite_eq_right hlt, hxe]
        exact le_self_add
    calc _ ≤ ∫⁻ w, (I₂ w + {w | ((t' + w : ℝ) : WithTop ℝ) < (T : WithTop ℝ)}.indicator
          (fun _ => D) w) ∂expMeasure Λ := lintegral_mono_ae hpt
      _ = ∫⁻ w, I₂ w ∂expMeasure Λ + D * expMeasure Λ {w | ((t' + w : ℝ) : WithTop ℝ) <
          (T : WithTop ℝ)} := by
          rw [lintegral_add_right _ (Measurable.indicator measurable_const
            (Measurable.measurableSet_coe_lt (measurable_const_add t') _)),
            lintegral_indicator_const (Measurable.measurableSet_coe_lt (measurable_const_add t') _)]
      _ ≤ _ := by
          rw [mul_comm D]
          exact add_le_add le_rfl (mul_le_mul' (expMeasure_lt_top_le hΛ ht') le_rfl)
  have hDq : D ≤ q * D := iSup₂_le fun x₁ x₂ => iSup₂_le fun t' hc =>
    tsub_le_iff_left.2 (hstep x₁ x₂ t' hc)
  have hDtop : D ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    (iSup₂_le fun _ _ => iSup₂_le fun _ _ => tsub_le_self.trans prob_le_one)
  have h0 := hudson_eq_zero_of_le_mul hDtop hq hDq
  have := hD s₁ s₂ t ⟨hv₁, hs₁, hv₂, hs₂, he, le_rfl⟩
  rwa [h0, add_zero] at this

/-- **The pair view leaving a population of finite length depends only on the pair view entering
it and on `R`**: two valid settled states, of genomes of any numbers of sites, with the same pair
view and the same total rate between the two sites, give the same law of the pair view of the
state leaving the population. -/
theorem pairLeaveP_eq [Nonempty X] {k₁ k₂ : ℕ} {r₁ r₂ : ℕ → ℝ} (hr₁ : ∀ b, 0 ≤ r₁ b)
    (hr₂ : ∀ b, 0 ≤ r₂ b) {a₁ a₁' : Fin k₁} {a₂ a₂' : Fin k₂} (h₁ : a₁ < a₁') (h₂ : a₂ < a₂')
    (hR : pairRate r₁ a₁ a₁' = pairRate r₂ a₂ a₂') (T : ℝ) {B : Set (PairView X)}
    (hB : MeasurableSet B) {s₁ : State X k₁} {s₂ : State X k₂} (hv₁ : s₁.Valid)
    (hs₁ : s₁.Settled) (hv₂ : s₂.Valid) (hs₂ : s₂.Settled)
    (he : pairView a₁ a₁' s₁ = pairView a₂ a₂' s₂) (t : ℝ) :
    pairLeaveP r₁ T a₁ a₁' B (s₁, t) = pairLeaveP r₂ T a₂ a₂' B (s₂, t) :=
  le_antisymm (pairLeaveP_le hr₁ hr₂ h₁ h₂ hR T hB hv₁ hs₁ hv₂ hs₂ he t)
    (pairLeaveP_le hr₂ hr₁ h₂ h₁ hR.symm T hB hv₂ hs₂ hv₁ hs₁ he.symm t)

/-! ### The eventual forests of the two sites -/

/-- The probability that the eventual forests of the two sites are in `B`. -/
def pairEvP (r : ℕ → ℝ) (top : WithTop ℝ) (a a' : Fin k) (B : Set (ForestObs X × ForestObs X))
    (st : State X k × ℝ) : ℝ≥0∞ :=
  popSourceLaw {ω | evPair r top a a' st ω ∈ B}

/-- The first step of the eventual forests of the two sites, against a fast clock. -/
private theorem pairEvP_firstStep [Nonempty X] {r : ℕ → ℝ} (hr : ∀ b, 0 ≤ r b) (top : WithTop ℝ)
    {s : State X k} (hs : s.Valid) (a a' : Fin k) {Λ : ℝ} (hΛ : 0 < Λ) (hsΛ : rate r s ≤ Λ)
    {B : Set (ForestObs X × ForestObs X)} (hB : MeasurableSet B) (t : ℝ) :
    pairEvP r top a a' B (s, t) = ∫⁻ w, (if ((t + w : ℝ) : WithTop ℝ) < top then
      (((events r s).map fun p => ENNReal.ofReal p.2 *
          pairEvP r top a a' B ((s.apply p.1 (t + w)).settle, t + w)).sum +
        ENNReal.ofReal (Λ - rate r s) * pairEvP r top a a' B (s, t + w)) / ENNReal.ofReal Λ
      else B.indicator 1 (pairObs a a' s)) ∂expMeasure Λ :=
  popSourceLaw_firstStep_unif hr top (evPair r top a a') (pairObs a a' s)
    (fun t' st' ω h => evPair_of_stepPop r top a a' (st := (s, t')) hs h)
    (fun t' ω h => by
      simp only [evPair, evObs_of_stepPop_none r top a h, evObs_of_stepPop_none r top a' h]
      rfl)
    (fun Ω _ S W hS hW => hS.measurable_evPair r top a a' hW) hΛ hsΛ hB t

/-- The number of trees of the two sites, read from the pair view. -/
def PairView.count (o : PairView X) : ℕ := o.1.1.1.card + o.2.1.1.1.card

private theorem State.count_pairView {s : State X k} (hs : s.Valid) (a a' : Fin k) :
    (pairView a a' s).count = (s.forest a).length + (s.forest a').length := by
  simp only [PairView.count, pairView, card_forestObs_roots (hs.forest a),
    card_forestObs_roots (hs.forest a')]

/-- **The events that keep the number of trees**: when a site of the pair has two trees or more,
the events that keep the number of trees of the two sites have total rate at most `λ - 1`. -/
private theorem sum_events_count_le {r : ℕ → ℝ} (hr : ∀ b, 0 ≤ r b) {s : State X k} (hs : s.Valid)
    {a a' j : Fin k} (hj : j = a ∨ j = a') (hm : 2 ≤ (s.forest j).length) (t : ℝ) :
    ((events r s).map fun p => ENNReal.ofReal p.2 *
        (if ((s.apply p.1 t).settle.forest a).length + ((s.apply p.1 t).settle.forest a').length =
          (s.forest a).length + (s.forest a').length then 1 else 0)).sum ≤
      ENNReal.ofReal (rate r s - 1) := by
  have hf : s.found j = none := by
    rcases h : s.found j with _ | T
    · rfl
    · have := State.length_forest_of_found hs h
      rw [this] at hm
      simp at hm
  have hc1 : (1 : ℝ) ≤ ((s.forest j).length.choose 2 : ℕ) := by
    exact_mod_cast Nat.choose_pos hm
  have hk := sum_events_keep hr hs hf t
  refine le_trans (List.sum_le_sum fun p hp => mul_le_mul' le_rfl ?_)
    (hk.trans_le (ENNReal.ofReal_le_ofReal (by linarith)))
  have he : s.IsEvent p.1 := isEvent_of_mem_events (List.mem_map_of_mem hp)
  have hsa := State.forest_step hs he t a
  have hsa' := State.forest_step hs he t a'
  have hsj := State.forest_step hs he t j
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exfalso
    rcases hsj with h3 | h3
    · exact h2 h3.2
    · rcases hj with rfl | rfl
      · rcases hsa' with h4 | h4 <;> omega
      · rcases hsa with h4 | h4 <;> omega
  · exact bot_le
  · exact le_rfl

/-- **Two genomes with the same pair view, eventual forests**: the probability that the eventual
forests of the two sites are in `B` is at most as large for the first as for the second. -/
private theorem pairEvP_le [Nonempty X] {k₁ k₂ : ℕ} {r₁ r₂ : ℕ → ℝ} (hr₁ : ∀ b, 0 ≤ r₁ b)
    (hr₂ : ∀ b, 0 ≤ r₂ b) {a₁ a₁' : Fin k₁} {a₂ a₂' : Fin k₂} (h₁ : a₁ < a₁') (h₂ : a₂ < a₂')
    (hR : pairRate r₁ a₁ a₁' = pairRate r₂ a₂ a₂') (top : WithTop ℝ)
    {B : Set (ForestObs X × ForestObs X)} (hB : MeasurableSet B) :
    ∀ (M : ℕ) (s₁ : State X k₁) (s₂ : State X k₂), s₁.Valid → s₁.Settled → s₂.Valid →
      s₂.Settled → pairView a₁ a₁' s₁ = pairView a₂ a₂' s₂ → (pairView a₁ a₁' s₁).count = M →
      ∀ t, pairEvP r₁ top a₁ a₁' B (s₁, t) ≤ pairEvP r₂ top a₂ a₂' B (s₂, t) := by
  set N := Fintype.card X
  set Λ : ℝ := max (max ((((k₁ * N).choose 2 : ℕ) : ℝ) +
      (k₁ * N : ℕ) * ((List.range k₁).map r₁).sum)
    ((((k₂ * N).choose 2 : ℕ) : ℝ) + (k₂ * N : ℕ) * ((List.range k₂).map r₂).sum)) 1 with hΛdef
  have hΛ : 0 < Λ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hΛ1 : 1 ≤ Λ := le_max_right _ _
  have hΛ₁ : ∀ x : State X k₁, x.Valid → rate r₁ x ≤ Λ := fun x hx =>
    (rate_le hr₁ hx).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hΛ₂ : ∀ x : State X k₂, x.Valid → rate r₂ x ≤ Λ := fun x hx =>
    (rate_le hr₂ hx).trans ((le_max_right _ _).trans (le_max_left _ _))
  have := isProbabilityMeasure_expMeasure hΛ
  have hΛ0 : ENNReal.ofReal Λ ≠ 0 := by simpa using hΛ
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ih =>
  intro s₁ s₂ hv₁ hs₁ hv₂ hs₂ he hM
  -- the lengths of the forests agree
  have hlen : ∀ (x₁ : State X k₁) (x₂ : State X k₂), x₁.Valid → x₂.Valid →
      pairView a₁ a₁' x₁ = pairView a₂ a₂' x₂ →
      (x₁.forest a₁).length = (x₂.forest a₂).length ∧
        (x₁.forest a₁').length = (x₂.forest a₂').length := by
    intro x₁ x₂ hx₁ hx₂ hx
    simp only [pairView, Prod.mk.injEq] at hx
    refine ⟨?_, ?_⟩
    · rw [← card_forestObs_roots (hx₁.forest a₁), ← card_forestObs_roots (hx₂.forest a₂), hx.1]
    · rw [← card_forestObs_roots (hx₁.forest a₁'), ← card_forestObs_roots (hx₂.forest a₂'),
        hx.2.1]
  by_cases hbase : (s₁.forest a₁).length ≤ 1 ∧ (s₁.forest a₁').length ≤ 1
  · -- the forests stay fixed
    intro t
    obtain ⟨hl, hl'⟩ := hlen s₁ s₂ hv₁ hv₂ he
    have e₁ : ∀ ω, evPair r₁ top a₁ a₁' (s₁, t) ω = pairObs a₁ a₁' s₁ := fun ω => by
      simp only [evPair, pairObs, evObs_of_length_le_one r₁ top a₁ (st := (s₁, t)) hv₁ hbase.1,
        evObs_of_length_le_one r₁ top a₁' (st := (s₁, t)) hv₁ hbase.2]
    have e₂ : ∀ ω, evPair r₂ top a₂ a₂' (s₂, t) ω = pairObs a₂ a₂' s₂ := fun ω => by
      simp only [evPair, pairObs, evObs_of_length_le_one r₂ top a₂ (st := (s₂, t)) hv₂
          (hl ▸ hbase.1),
        evObs_of_length_le_one r₂ top a₂' (st := (s₂, t)) hv₂ (hl' ▸ hbase.2)]
    have hpo : pairObs a₁ a₁' s₁ = pairObs a₂ a₂' s₂ := by
      simp only [pairView, Prod.mk.injEq] at he
      simp only [pairObs, he.1, he.2.1]
    simp only [pairEvP, e₁, e₂, hpo]
    exact le_rfl
  -- the class `M`
  let C : State X k₁ → State X k₂ → Prop := fun x₁ x₂ =>
    x₁.Valid ∧ x₁.Settled ∧ x₂.Valid ∧ x₂.Settled ∧ pairView a₁ a₁' x₁ = pairView a₂ a₂' x₂ ∧
      (pairView a₁ a₁' x₁).count = M
  set D := ⨆ (x₁ : State X k₁) (x₂ : State X k₂) (t' : ℝ) (_ : C x₁ x₂),
    (pairEvP r₁ top a₁ a₁' B (x₁, t') - pairEvP r₂ top a₂ a₂' B (x₂, t')) with hDdef
  have hD : ∀ x₁ x₂ t', C x₁ x₂ →
      pairEvP r₁ top a₁ a₁' B (x₁, t') ≤ pairEvP r₂ top a₂ a₂' B (x₂, t') + D := by
    intro x₁ x₂ t' hc
    rw [add_comm]
    exact tsub_le_iff_right.1 (le_iSup_of_le x₁ (le_iSup_of_le x₂ (le_iSup_of_le t'
      (le_iSup (f := fun (_ : C x₁ x₂) => _) hc))))
  set q := ENNReal.ofReal (1 - 1 / Λ)
  have hq : q < 1 := by
    rw [ENNReal.ofReal_lt_one]
    have := one_div_pos.2 hΛ
    linarith
  -- the bound on the excess, in the class `M`, away from the base
  have hstep : ∀ x₁ x₂ t', C x₁ x₂ → ¬ ((x₁.forest a₁).length ≤ 1 ∧ (x₁.forest a₁').length ≤ 1) →
      pairEvP r₁ top a₁ a₁' B (x₁, t') ≤ pairEvP r₂ top a₂ a₂' B (x₂, t') + q * D := by
    intro x₁ x₂ t' hc hnb
    obtain ⟨hx₁, hxs₁, hx₂, hxs₂, hxe, hxM⟩ := hc
    obtain ⟨hl, hl'⟩ := hlen x₁ x₂ hx₁ hx₂ hxe
    -- a site of the second genome with two trees or more
    obtain ⟨j, hj, hjm⟩ : ∃ j, (j = a₂ ∨ j = a₂') ∧ 2 ≤ (x₂.forest j).length := by
      rw [not_and_or, not_le, not_le] at hnb
      rcases hnb with h | h
      · exact ⟨a₂, Or.inl rfl, by omega⟩
      · exact ⟨a₂', Or.inr rfl, by omega⟩
    have hlam1 : (1 : ℝ) ≤ rate r₂ x₂ := by
      have hc1 : (1 : ℝ) ≤ ((x₂.forest j).length.choose 2 : ℕ) := by
        exact_mod_cast Nat.choose_pos hjm
      have hf : x₂.found j = none := by
        rcases h : x₂.found j with _ | T
        · rfl
        · have := State.length_forest_of_found hx₂ h
          rw [this] at hjm
          simp at hjm
      have := choose_le_rate hr₂ x₂
      have := Nat.choose_le_choose 2 (State.length_forest_le hf)
      have : (((x₂.forest j).length.choose 2 : ℕ) : ℝ) ≤ ((x₂.lins.length.choose 2 : ℕ) : ℝ) := by
        exact_mod_cast this
      linarith
    let Dfun : PairView X → ℝ≥0∞ := fun o' => if o'.count < M then 0 else if o'.count = M then D
      else 1
    have hDf : ∀ (y₁ : State X k₁) (y₂ : State X k₂) (u : ℝ), y₁.Valid → y₁.Settled →
        y₂.Valid → y₂.Settled → pairView a₁ a₁' y₁ = pairView a₂ a₂' y₂ →
        pairEvP r₁ top a₁ a₁' B (y₁, u) ≤ pairEvP r₂ top a₂ a₂' B (y₂, u) +
          Dfun (pairView a₂ a₂' y₂) := by
      intro y₁ y₂ u hy₁ hys₁ hy₂ hys₂ hye
      simp only [Dfun]
      split_ifs with hlt heq
      · rw [add_zero]
        exact ih _ hlt y₁ y₂ hy₁ hys₁ hy₂ hys₂ hye (by rw [hye]) u
      · exact hD y₁ y₂ u ⟨hy₁, hys₁, hy₂, hys₂, hye, by rw [hye]; exact heq⟩
      · exact prob_le_one.trans le_add_self
    rw [pairEvP_firstStep hr₁ top hx₁ a₁ a₁' hΛ (hΛ₁ x₁ hx₁) hB t',
      pairEvP_firstStep hr₂ top hx₂ a₂ a₂' hΛ (hΛ₂ x₂ hx₂) hB t']
    have hpo : pairObs a₁ a₁' x₁ = pairObs a₂ a₂' x₂ := by
      simp only [pairView, Prod.mk.injEq] at hxe
      simp only [pairObs, hxe.1, hxe.2.1]
    have hcount2 : (pairView a₂ a₂' x₂).count = M := by rw [← hxe]; exact hxM
    -- the excess term of one step
    have hex : ∀ u, ((events r₂ x₂).map fun p => ENNReal.ofReal p.2 *
          Dfun (pairView a₂ a₂' ((x₂.apply p.1 u).settle))).sum +
        ENNReal.ofReal (Λ - rate r₂ x₂) * Dfun (pairView a₂ a₂' x₂) ≤
        ENNReal.ofReal (Λ - 1) * D := by
      intro u
      have hcl := sum_events_count_le hr₂ hx₂ hj hjm u
      have hterm : ∀ p ∈ events r₂ x₂, Dfun (pairView a₂ a₂' ((x₂.apply p.1 u).settle)) ≤
          (if ((x₂.apply p.1 u).settle.forest a₂).length +
              ((x₂.apply p.1 u).settle.forest a₂').length =
            (x₂.forest a₂).length + (x₂.forest a₂').length then 1 else 0) * D := by
        intro p hp
        have he' : x₂.IsEvent p.1 := isEvent_of_mem_events (List.mem_map_of_mem hp)
        have hv' := hx₂.apply_settle he' u
        have hsa := State.forest_step hx₂ he' u a₂
        have hsa' := State.forest_step hx₂ he' u a₂'
        have hc' := State.count_pairView hv' a₂ a₂'
        have hc2 := State.count_pairView hx₂ a₂ a₂'
        have hla : ((x₂.apply p.1 u).settle.forest a₂).length ≤ (x₂.forest a₂).length := by
          rcases hsa with h | h <;> omega
        have hla' : ((x₂.apply p.1 u).settle.forest a₂').length ≤ (x₂.forest a₂').length := by
          rcases hsa' with h | h <;> omega
        simp only [Dfun]
        by_cases h1 : (pairView a₂ a₂' ((x₂.apply p.1 u).settle)).count < M
        · rw [ite_eq_left h1]
          exact bot_le
        · rw [ite_eq_right h1]
          have h2 : (pairView a₂ a₂' ((x₂.apply p.1 u).settle)).count = M := by omega
          have h3 : ((x₂.apply p.1 u).settle.forest a₂).length +
              ((x₂.apply p.1 u).settle.forest a₂').length =
            (x₂.forest a₂).length + (x₂.forest a₂').length := by omega
          rw [ite_eq_left h2, ite_eq_left h3, one_mul]
      calc _ ≤ ((events r₂ x₂).map fun p => ENNReal.ofReal p.2 *
            ((if ((x₂.apply p.1 u).settle.forest a₂).length +
                ((x₂.apply p.1 u).settle.forest a₂').length =
              (x₂.forest a₂).length + (x₂.forest a₂').length then 1 else 0) * D)).sum +
            ENNReal.ofReal (Λ - rate r₂ x₂) * D := by
            refine add_le_add (List.sum_le_sum fun p hp => mul_le_mul' le_rfl (hterm p hp))
              (le_of_eq ?_)
            simp only [Dfun, hcount2, lt_irrefl, ite_false, ite_true]
        _ ≤ ENNReal.ofReal (rate r₂ x₂ - 1) * D + ENNReal.ofReal (Λ - rate r₂ x₂) * D := by
            refine add_le_add ?_ le_rfl
            simp only [← mul_assoc]
            rw [List.sum_map_mul_right]
            exact mul_le_mul' hcl le_rfl
        _ = _ := by
            rw [← add_mul, ← ENNReal.ofReal_add (by linarith) (by linarith [hΛ₂ x₂ hx₂])]
            ring_nf
    have hpt : ∀ w, (if ((t' + w : ℝ) : WithTop ℝ) < top then
        (((events r₁ x₁).map fun p => ENNReal.ofReal p.2 *
            pairEvP r₁ top a₁ a₁' B ((x₁.apply p.1 (t' + w)).settle, t' + w)).sum +
          ENNReal.ofReal (Λ - rate r₁ x₁) * pairEvP r₁ top a₁ a₁' B (x₁, t' + w)) /
            ENNReal.ofReal Λ
        else B.indicator 1 (pairObs a₁ a₁' x₁)) ≤
        (if ((t' + w : ℝ) : WithTop ℝ) < top then
        (((events r₂ x₂).map fun p => ENNReal.ofReal p.2 *
            pairEvP r₂ top a₂ a₂' B ((x₂.apply p.1 (t' + w)).settle, t' + w)).sum +
          ENNReal.ofReal (Λ - rate r₂ x₂) * pairEvP r₂ top a₂ a₂' B (x₂, t' + w)) /
            ENNReal.ofReal Λ
        else B.indicator 1 (pairObs a₂ a₂' x₂)) + q * D := by
      intro w
      by_cases hlt : ((t' + w : ℝ) : WithTop ℝ) < top
      · rw [ite_eq_left hlt, ite_eq_left hlt]
        have hcmp := sum_events_compare hr₁ hr₂ h₁ h₂ hR hx₁ hxs₁ hx₂ hxs₂ hxe (t' + w)
          (hΛ₁ x₁ hx₁) (hΛ₂ x₂ hx₂) (fun y => pairEvP r₁ top a₁ a₁' B (y, t' + w))
          (fun y => pairEvP r₂ top a₂ a₂' B (y, t' + w)) (fun y => prob_le_one) Dfun
          (fun y₁ y₂ hy₁ hys₁ hy₂ hys₂ hye => hDf y₁ y₂ (t' + w) hy₁ hys₁ hy₂ hys₂ hye)
        have hq' : ENNReal.ofReal (Λ - 1) / ENNReal.ofReal Λ = q := by
          rw [← ENNReal.ofReal_div_of_pos hΛ]
          congr 1
          field_simp
        calc _ ≤ (((events r₂ x₂).map fun p => ENNReal.ofReal p.2 *
              pairEvP r₂ top a₂ a₂' B ((x₂.apply p.1 (t' + w)).settle, t' + w)).sum +
              ENNReal.ofReal (Λ - rate r₂ x₂) * pairEvP r₂ top a₂ a₂' B (x₂, t' + w) +
              ENNReal.ofReal (Λ - 1) * D) / ENNReal.ofReal Λ :=
            ENNReal.div_le_div_right (hcmp.trans (add_le_add le_rfl (hex (t' + w)))) _
          _ = _ := by
            rw [ENNReal.add_div, ENNReal.mul_div_right_comm, hq']
      · rw [ite_eq_right hlt, ite_eq_right hlt, hpo]
        exact le_self_add
    calc _ ≤ ∫⁻ w, ((if ((t' + w : ℝ) : WithTop ℝ) < top then
          (((events r₂ x₂).map fun p => ENNReal.ofReal p.2 *
              pairEvP r₂ top a₂ a₂' B ((x₂.apply p.1 (t' + w)).settle, t' + w)).sum +
            ENNReal.ofReal (Λ - rate r₂ x₂) * pairEvP r₂ top a₂ a₂' B (x₂, t' + w)) /
              ENNReal.ofReal Λ
          else B.indicator 1 (pairObs a₂ a₂' x₂)) + q * D) ∂expMeasure Λ := lintegral_mono hpt
      _ = _ := by rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ,
          mul_one]
  have hDq : D ≤ q * D := iSup₂_le fun x₁ x₂ => iSup₂_le fun t' hc => by
    by_cases hnb : (x₁.forest a₁).length ≤ 1 ∧ (x₁.forest a₁').length ≤ 1
    · -- the base: no excess
      obtain ⟨hx₁, hxs₁, hx₂, hxs₂, hxe, hxM⟩ := hc
      obtain ⟨hl, hl'⟩ := hlen x₁ x₂ hx₁ hx₂ hxe
      have e₁ : ∀ ω, evPair r₁ top a₁ a₁' (x₁, t') ω = pairObs a₁ a₁' x₁ := fun ω => by
        simp only [evPair, pairObs, evObs_of_length_le_one r₁ top a₁ (st := (x₁, t')) hx₁ hnb.1,
          evObs_of_length_le_one r₁ top a₁' (st := (x₁, t')) hx₁ hnb.2]
      have e₂ : ∀ ω, evPair r₂ top a₂ a₂' (x₂, t') ω = pairObs a₂ a₂' x₂ := fun ω => by
        simp only [evPair, pairObs, evObs_of_length_le_one r₂ top a₂ (st := (x₂, t')) hx₂
            (hl ▸ hnb.1),
          evObs_of_length_le_one r₂ top a₂' (st := (x₂, t')) hx₂ (hl' ▸ hnb.2)]
      have hpo : pairObs a₁ a₁' x₁ = pairObs a₂ a₂' x₂ := by
        simp only [pairView, Prod.mk.injEq] at hxe
        simp only [pairObs, hxe.1, hxe.2.1]
      simp only [pairEvP, e₁, e₂, hpo, tsub_self]
      exact bot_le
    · exact tsub_le_iff_left.2 (hstep x₁ x₂ t' hc hnb)
  have hDtop : D ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    (iSup₂_le fun _ _ => iSup₂_le fun _ _ => tsub_le_self.trans prob_le_one)
  have h0 := hudson_eq_zero_of_le_mul hDtop hq hDq
  intro t
  have := hD s₁ s₂ t ⟨hv₁, hs₁, hv₂, hs₂, he, hM⟩
  rwa [h0, add_zero] at this

/-- **The eventual forests of the two sites depend only on the pair view and on `R`.** -/
theorem pairEvP_eq [Nonempty X] {k₁ k₂ : ℕ} {r₁ r₂ : ℕ → ℝ} (hr₁ : ∀ b, 0 ≤ r₁ b)
    (hr₂ : ∀ b, 0 ≤ r₂ b) {a₁ a₁' : Fin k₁} {a₂ a₂' : Fin k₂} (h₁ : a₁ < a₁') (h₂ : a₂ < a₂')
    (hR : pairRate r₁ a₁ a₁' = pairRate r₂ a₂ a₂') (top : WithTop ℝ)
    {B : Set (ForestObs X × ForestObs X)} (hB : MeasurableSet B) {s₁ : State X k₁}
    {s₂ : State X k₂} (hv₁ : s₁.Valid) (hs₁ : s₁.Settled) (hv₂ : s₂.Valid) (hs₂ : s₂.Settled)
    (he : pairView a₁ a₁' s₁ = pairView a₂ a₂' s₂) (t : ℝ) :
    pairEvP r₁ top a₁ a₁' B (s₁, t) = pairEvP r₂ top a₂ a₂' B (s₂, t) :=
  le_antisymm (pairEvP_le hr₁ hr₂ h₁ h₂ hR top hB _ s₁ s₂ hv₁ hs₁ hv₂ hs₂ he rfl t)
    (pairEvP_le hr₂ hr₁ h₂ h₁ hR.symm top hB _ s₂ s₁ hv₂ hs₂ hv₁ hs₁ he.symm rfl t)

end Caster.Hudson
