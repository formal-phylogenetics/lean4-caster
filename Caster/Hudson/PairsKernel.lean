module

public import Caster.Hudson.PairsSteps
public import Caster.Hudson.Clocks

/-!
# The laws of a pair of sites follow the moves of its pair view

The laws `leaveKernel` and `evKernel` of the genome of two sites, as functions of the pair view
and the height, evolve by the moves of the view: after an exponential time of the rate of the
moves (`PairView.rate`), a pair of objects coalesces or a link splits, in proportion to their rates
(`isPairKernel_leave`, `isPairKernel_ev`). So the product of the laws of two pairs of sites
has a first-step equation against one clock (`pairKernel_prod_eq_lintegral`), as the product of two
Kingman coalescents (`Caster.Hudson.kLaw_prod_eq_lintegral`).
-/

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

open Finset MeasureTheory ProbabilityTheory Phylogenetics Wastral
open scoped ENNReal

namespace Caster.Hudson

variable {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}

/-! ### The genome of two sites -/

/-- The breakpoints of a lineage of a genome of two sites: the one between the sites if it carries
both, none otherwise. -/
theorem Lineage.breaks_two (l : Lineage X 2) :
    l.breaks = if (0 : Fin 2) ∈ l.sites ∧ (1 : Fin 2) ∈ l.sites then [0] else [] := by
  unfold Lineage.breaks
  have h0 : (decide (∃ i ∈ l.sites, (i : ℕ) ≤ 0) && decide (∃ i ∈ l.sites, 0 < (i : ℕ))) =
      decide ((0 : Fin 2) ∈ l.sites ∧ (1 : Fin 2) ∈ l.sites) := by
    have e1 : (∃ i ∈ l.sites, (i : ℕ) ≤ 0) ↔ (0 : Fin 2) ∈ l.sites := by
      constructor
      · rintro ⟨i, hi, h⟩
        have : i = 0 := Fin.ext (by omega)
        exact this ▸ hi
      · exact fun h => ⟨0, h, le_rfl⟩
    have e2 : (∃ i ∈ l.sites, 0 < (i : ℕ)) ↔ (1 : Fin 2) ∈ l.sites := by
      constructor
      · rintro ⟨i, hi, h⟩
        have : i = 1 := Fin.ext (by have := i.2; omega)
        exact this ▸ hi
      · exact fun h => ⟨1, h, by decide⟩
    simp only [e1, e2, Bool.decide_and]
  have h1 : (decide (∃ i ∈ l.sites, (i : ℕ) ≤ 1) && decide (∃ i ∈ l.sites, 1 < (i : ℕ))) = false :=
      by
    have : ¬ ∃ i ∈ l.sites, 1 < (i : ℕ) := fun ⟨i, _, h⟩ => by have := i.2; omega
    simp [this]
  simp only [show List.range 2 = [0, 1] from rfl, List.filter_cons, h0, h1, List.filter_nil]
  split_ifs <;> simp_all

/-- **The total rate of a genome of two sites** is the rate of the moves of its pair view. -/
private theorem rate_two {x : State X 2} (hx : x.Valid) (hset : x.Settled) (R : ℝ) :
    rate (fun _ => R) x = (pairView 0 1 x).rate R := by
  have hall : ∀ l ∈ x.lins, carriesPair 0 1 l := by
    intro l hl
    obtain ⟨j, hj⟩ := hx.nonempty l hl
    fin_cases j <;> simp_all [carriesPair]
  rw [PairView.rate, State.card_objs_pairView hx hset, List.filter_eq_self.2 hall,
    show (pairView 0 1 x).2.2 = pairLinks 0 1 x from rfl, State.card_pairLinks hx, rate_eq_add]
  congr 1
  have e : ((recombEvents (fun _ => R) x).map Prod.snd).sum =
      (x.lins.zipIdx.map fun la => (la.1.breaks.map fun _ => R).sum).sum := by
    rw [recombEvents, List.map_flatMap, hudson_sum_flatMap]
    congr 1
    refine List.map_congr_left fun la _ => ?_
    rw [List.map_map]
    rfl
  rw [e, show (x.lins.zipIdx.map fun la => (la.1.breaks.map fun _ => R).sum) =
      (x.lins.zipIdx.map Prod.fst).map (fun l => (l.breaks.map fun _ => R).sum) from by
        rw [List.map_map]; rfl, List.zipIdx_map_fst, State.nLinked]
  induction x.lins with
  | nil => simp
  | cons l L ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    rw [ih, Lineage.breaks_two l]
    by_cases h : (0 : Fin 2) ∈ l.sites ∧ (1 : Fin 2) ∈ l.sites
    · simp only [h, and_self, ite_true, isLinked, decide_true, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, List.length_cons]
      push_cast
      ring
    · simp only [h, ite_false, isLinked, decide_false, Bool.false_eq_true, List.map_nil,
        List.sum_nil, zero_add]

/-! ### Kernels that follow the moves of the pair view -/

section Kernel

variable {β : Type*} [MeasurableSpace β]

/-- The moves of a pair view at height `t`, each with its rate: each pair of objects coalescing at
rate `1`, each link splitting at rate `R`, followed by the kernel `G`. -/
def moveSum (G : PairView X → ℝ → Measure β) (R : ℝ) (o : PairView X) (t : ℝ) : Measure β :=
  ∑ P ∈ o.objs.powersetCard 2, G (o.coal P t) t + ENNReal.ofReal R • ∑ ℓ ∈ o.2.2, G (o.unlink ℓ) t

private theorem moveSum_apply (G : PairView X → ℝ → Measure β) (R : ℝ) (o : PairView X) (t : ℝ)
    (B : Set β) : moveSum G R o t B = ∑ P ∈ o.objs.powersetCard 2, G (o.coal P t) t B +
      ENNReal.ofReal R * ∑ ℓ ∈ o.2.2, G (o.unlink ℓ) t B := by
  simp only [moveSum, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, FunLike.coe_sum, Finset.sum_apply]

/-- **A kernel of pair views that follows the moves**: probability laws, measurable in the view
and the height, that evolve by the first move of the view, from a realizable view. -/
structure IsPairKernel (G : PairView X → ℝ → Measure β) (R : ℝ) (top : WithTop ℝ)
    (φ : PairView X → β) : Prop where
  prob : ∀ o t, IsProbabilityMeasure (G o t)
  meas : ∀ B, MeasurableSet B → Measurable fun q : PairView X × ℝ => G q.1 q.2 B
  first : ∀ o, o.Realizable → 0 < o.rate R → ∀ t B, MeasurableSet B →
    G o t B = ∫⁻ w, (if ((t + w : ℝ) : WithTop ℝ) < top then
      moveSum G R o (t + w) B / ENNReal.ofReal (o.rate R) else B.indicator 1 (φ o))
      ∂expMeasure (o.rate R)
  zero : ∀ o, o.Realizable → o.rate R = 0 → ∀ t, G o t = Measure.dirac (φ o)

/-- The coalescence of objects at a height is measurable in the height. -/
private theorem measurable_coal (o : PairView X) (P : Finset (Option (Finset X) × Option
    (Finset X))) :
    Measurable fun t : ℝ => o.coal P t := by
  refine Measurable.prodMk ?_ (Measurable.prodMk ?_ measurable_const)
  · split_ifs
    · exact ForestObs.measurable_merge _ _
    · exact measurable_const
  · split_ifs
    · exact ForestObs.measurable_merge _ _
    · exact measurable_const

theorem isFiniteMeasure_moveSum {G : PairView X → ℝ → Measure β}
    (hG : ∀ o t, IsProbabilityMeasure (G o t)) (R : ℝ) (o : PairView X) (t : ℝ) :
    IsFiniteMeasure (moveSum G R o t) := by
  constructor
  rw [moveSum_apply]
  simp only [measure_univ, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact ENNReal.add_lt_top.2 ⟨by simp, ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp)⟩

/-- Without moves, the sum over the moves is zero. -/
private theorem moveSum_eq_zero (G : PairView X → ℝ → Measure β) {R : ℝ} (hR : 0 ≤ R)
    {o : PairView X}
    (hz : o.rate R = 0) (t : ℝ) : moveSum G R o t = 0 := by
  have h1 : (0 : ℝ) ≤ ((o.objs.card.choose 2 : ℕ) : ℝ) := by positivity
  have h2 : (0 : ℝ) ≤ R * o.2.2.card := by positivity
  have hc : o.objs.card.choose 2 = 0 := by
    have : ((o.objs.card.choose 2 : ℕ) : ℝ) = 0 := by unfold PairView.rate at hz; linarith
    exact_mod_cast this
  have hl : ENNReal.ofReal R * (o.2.2.card : ℝ≥0∞) = 0 := by
    have : R * o.2.2.card = 0 := by unfold PairView.rate at hz; linarith
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hR, this, ENNReal.ofReal_zero]
  have hP : o.objs.powersetCard 2 = ∅ := by
    rw [Finset.powersetCard_eq_empty, ← Nat.choose_eq_zero_iff]
    exact hc
  rcases (mul_eq_zero.1 hl) with h | h
  · simp [moveSum, hP, h]
  · have : o.2.2 = ∅ := by simpa using h
    simp [moveSum, hP, this]

namespace IsPairKernel

variable {G : PairView X → ℝ → Measure β} {R : ℝ} {top : WithTop ℝ} {φ : PairView X → β}

/-- The law after the first move. -/
def step (_h : IsPairKernel G R top φ) (o : PairView X) (s : ℝ) : Measure β :=
  if ((s : ℝ) : WithTop ℝ) < top ∧ 0 < o.rate R then
    (ENNReal.ofReal (o.rate R))⁻¹ • moveSum G R o s
  else Measure.dirac (φ o)

private theorem measurable_time (h : IsPairKernel G R top φ) (o : PairView X) : Measurable (G o) :=
  Measure.measurable_of_measurable_coe _ fun B hB =>
    (h.meas B hB).comp (measurable_const.prodMk measurable_id)

private theorem measurable_moveSum_apply (h : IsPairKernel G R top φ) (o : PairView X) {B : Set β}
    (hB : MeasurableSet B) : Measurable fun s => moveSum G R o s B := by
  simp_rw [moveSum_apply]
  refine Measurable.add (Finset.measurable_sum _ fun P _ => ?_)
    ((Finset.measurable_sum _ fun ℓ _ => ?_).const_mul _)
  · exact (h.meas B hB).comp ((measurable_coal o P).prodMk measurable_id)
  · exact (h.meas B hB).comp (measurable_const.prodMk measurable_id)

private theorem measurable_step (h : IsPairKernel G R top φ) (o : PairView X) : Measurable
    (h.step o) :=
  Measure.measurable_of_measurable_coe _ fun B hB => by
    have e : (fun s => h.step o s B) = fun s => if ((s : ℝ) : WithTop ℝ) < top ∧ 0 < o.rate R
        then (ENNReal.ofReal (o.rate R))⁻¹ * moveSum G R o s B else Measure.dirac (φ o) B := by
      funext s
      simp only [step]
      split_ifs <;> simp
    rw [e]
    exact Measurable.ite ((Measurable.measurableSet_coe_lt measurable_id top).inter
      (MeasurableSet.const _)) ((h.measurable_moveSum_apply o hB).const_mul _) measurable_const

private theorem prob_step (h : IsPairKernel G R top φ) {o : PairView X} (hR : 0 ≤ R) (s : ℝ) :
    IsProbabilityMeasure (h.step o s) := by
  unfold step
  split_ifs with hc
  · obtain ⟨-, hpos⟩ := hc
    constructor
    have := h.prob
    rw [smul_apply, moveSum_apply, smul_eq_mul]
    simp only [measure_univ, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_one]
    have e : ((o.objs.card.choose 2 : ℕ) : ℝ≥0∞) + ENNReal.ofReal R * (o.2.2.card : ℝ≥0∞) =
        ENNReal.ofReal (o.rate R) := by
      rw [PairView.rate, ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_natCast, ENNReal.ofReal_mul hR, ENNReal.ofReal_natCast]
    rw [e, ENNReal.inv_mul_cancel (by simpa using hpos) ENNReal.ofReal_ne_top]
  · infer_instance

/-- **The kernel evolves by a clock** of the rate of the moves. -/
private theorem hasClock (h : IsPairKernel G R top φ) {o : PairView X} (ho : o.Realizable)
    (hR : 0 ≤ R) :
    HasClock (G o) (o.rate R) (h.step o) (φ o) := by
  have hnn : 0 ≤ o.rate R := by unfold PairView.rate; positivity
  rcases hnn.lt_or_eq with hpos | hzero
  · refine Or.inr ⟨hpos, fun s => ?_⟩
    ext B hB
    have hm : Measurable fun w => h.step o (s + w) :=
      (h.measurable_step o).comp (measurable_const_add s)
    rw [Measure.bind_apply hB hm.aemeasurable, h.first o ho hpos s B hB]
    refine lintegral_congr fun w => ?_
    simp only [step, hpos, and_true]
    split_ifs
    · rw [smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
    · rw [Measure.dirac_apply' _ hB]
  · exact Or.inl ⟨hzero.symm, h.zero o ho hzero.symm⟩

/-- At or above the top, the kernel is the point mass at its final value. -/
theorem of_not_lt (h : IsPairKernel G R top φ) {o : PairView X} (ho : o.Realizable)
    (hR : 0 ≤ R) {s : ℝ} (hs : ¬ ((s : WithTop ℝ) < top)) :
    G o s = Measure.dirac (φ o) ∧ h.step o s = Measure.dirac (φ o) := by
  refine ⟨?_, by
    simp only [step, ite_eq_right (fun hc : ((s : ℝ) : WithTop ℝ) < top ∧ 0 < o.rate R =>
      hs hc.1)]⟩
  have hnn : 0 ≤ o.rate R := by unfold PairView.rate; positivity
  rcases hnn.lt_or_eq with hpos | hzero
  · have := isProbabilityMeasure_expMeasure hpos
    ext B hB
    rw [h.first o ho hpos s B hB, Measure.dirac_apply' _ hB]
    have : ∀ᵐ w ∂expMeasure (o.rate R), (if ((s + w : ℝ) : WithTop ℝ) < top then
        moveSum G R o (s + w) B / ENNReal.ofReal (o.rate R) else B.indicator 1 (φ o)) =
        B.indicator 1 (φ o) := by
      filter_upwards [ae_nonneg_expMeasure (o.rate R)] with w hw
      rw [ite_eq_right]
      intro hlt
      exact hs (lt_of_le_of_lt (by exact_mod_cast (by linarith : s ≤ s + w)) hlt)
    rw [lintegral_congr_ae this, lintegral_const, measure_univ, mul_one]
  · exact h.zero o ho hzero.symm s

end IsPairKernel

/-- **Two pair kernels against one clock**: the product of two kernels that follow the moves of
their views evolves, against a clock of rate `Λ` at least the sum of the rates of the moves, by a
move of either view, or by nothing. -/
theorem pairKernel_prod_eq_lintegral {γ : Type*} [MeasurableSpace γ]
    {G₁ : PairView X → ℝ → Measure β} {G₂ : PairView X → ℝ → Measure γ} {R₁ R₂ : ℝ}
    {top : WithTop ℝ} {φ₁ : PairView X → β} {φ₂ : PairView X → γ}
    (h₁ : IsPairKernel G₁ R₁ top φ₁) (h₂ : IsPairKernel G₂ R₂ top φ₂) (hR₁ : 0 ≤ R₁)
    (hR₂ : 0 ≤ R₂) {o₁ o₂ : PairView X} (ho₁ : o₁.Realizable) (ho₂ : o₂.Realizable)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam : o₁.rate R₁ + o₂.rate R₂ ≤ lam) {S : Set (β × γ)}
    (hS : MeasurableSet S) (t : ℝ) :
    ((G₁ o₁ t).prod (G₂ o₂ t)) S = ∫⁻ w, (if ((t + w : ℝ) : WithTop ℝ) < top then
      (((moveSum G₁ R₁ o₁ (t + w)).prod (G₂ o₂ (t + w))) S +
        ((G₁ o₁ (t + w)).prod (moveSum G₂ R₂ o₂ (t + w))) S +
        ENNReal.ofReal (lam - o₁.rate R₁ - o₂.rate R₂) *
          ((G₁ o₁ (t + w)).prod (G₂ o₂ (t + w))) S) / ENNReal.ofReal lam
      else S.indicator 1 (φ₁ o₁, φ₂ o₂)) ∂expMeasure lam := by
  have := h₁.prob
  have := h₂.prob
  have hnn₁ : 0 ≤ o₁.rate R₁ := by unfold PairView.rate; positivity
  have hnn₂ : 0 ≤ o₂.rate R₂ := by unfold PairView.rate; positivity
  have hp₁ : ∀ s, IsProbabilityMeasure (h₁.step o₁ s) := fun s => h₁.prob_step hR₁ s
  have hp₂ : ∀ s, IsProbabilityMeasure (h₂.step o₂ s) := fun s => h₂.prob_step hR₂ s
  have hf₁ : ∀ s, IsFiniteMeasure (moveSum G₁ R₁ o₁ s) := isFiniteMeasure_moveSum h₁.prob R₁ o₁
  have hf₂ : ∀ s, IsFiniteMeasure (moveSum G₂ R₂ o₂ s) := isFiniteMeasure_moveSum h₂.prob R₂ o₂
  rw [hudson_prod_eq_lintegral (h₁.hasClock ho₁ hR₁) (h₂.hasClock ho₂ hR₂) (h₁.measurable_time o₁)
    (h₂.measurable_time o₂) (h₁.measurable_step o₁) (h₂.measurable_step o₂) top
    (fun s hs => h₁.of_not_lt ho₁ hR₁ hs) (fun s hs => h₂.of_not_lt ho₂ hR₂ hs) hlam0 hlam hS t]
  refine lintegral_congr fun w => ?_
  split_ifs with hlt
  · congr 2
    · congr 1
      · -- the moves of the first view
        simp only [IsPairKernel.step, hlt, true_and]
        split_ifs with hpos
        · rw [Measure.prod_smul_left, smul_apply, smul_eq_mul, ← mul_assoc,
            ENNReal.mul_inv_cancel (by simpa using hpos) ENNReal.ofReal_ne_top, one_mul]
        · have hz : o₁.rate R₁ = 0 := le_antisymm (not_lt.1 hpos) hnn₁
          rw [hz, ENNReal.ofReal_zero, zero_mul, moveSum_eq_zero G₁ hR₁ hz, Measure.zero_prod,
            FunLike.coe_zero, Pi.zero_apply]
      · -- the moves of the second view
        simp only [IsPairKernel.step, hlt, true_and]
        split_ifs with hpos
        · rw [Measure.prod_smul_right, smul_apply, smul_eq_mul, ← mul_assoc,
            ENNReal.mul_inv_cancel (by simpa using hpos) ENNReal.ofReal_ne_top, one_mul]
        · have hz : o₂.rate R₂ = 0 := le_antisymm (not_lt.1 hpos) hnn₂
          rw [hz, ENNReal.ofReal_zero, zero_mul, moveSum_eq_zero G₂ hR₂ hz, Measure.prod_zero,
            FunLike.coe_zero, Pi.zero_apply]
  · rfl

end Kernel

/-! ### The kernels of the genome of two sites follow the moves -/

section Two

instance (R T t : ℝ) (o : PairView X) : IsProbabilityMeasure (leaveKernel R T t o) := by
  unfold leaveKernel
  infer_instance

instance (R : ℝ) (top : WithTop ℝ) (t : ℝ) (o : PairView X) :
    IsProbabilityMeasure (evKernel R top t o) := by
  unfold evKernel
  infer_instance

variable [Nonempty X]

/-- The law leaving a population from a valid settled genome of two sites is the kernel of its pair
view. -/
private theorem pairLeaveP_two {R : ℝ} (hR : 0 ≤ R) (T : ℝ) {y : State X 2} (hy : y.Valid)
    (hys : y.Settled) {B : Set (PairView X)} (hB : MeasurableSet B) (u : ℝ) :
    pairLeaveP (fun _ => R) T 0 1 B (y, u) = leaveKernel R T u (pairView 0 1 y) B := by
  have hd := pairDecode_spec (State.realizable_pairView hy hys 0 1)
  have hm : Measurable fun ω => pairView 0 1 (outPopD (fun _ => R) T
      (pairDecode (pairView 0 1 y), u) ω) :=
    (GoodState.const (Ω := ℕ → ℝ × ℝ) _).measurable_pairView_outPopD _ T measurable_id 0 1
  rw [leaveKernel, Measure.map_apply hm hB]
  exact pairLeaveP_eq (fun _ => hR) (fun _ => hR) (by decide) (by decide) rfl T hB hy hys
    hd.2.1 hd.2.2 hd.1.symm u

/-- The eventual forests from a valid settled genome of two sites have the kernel of its pair
view. -/
private theorem pairEvP_two {R : ℝ} (hR : 0 ≤ R) (top : WithTop ℝ) {y : State X 2} (hy : y.Valid)
    (hys : y.Settled) {B : Set (ForestObs X × ForestObs X)} (hB : MeasurableSet B) (u : ℝ) :
    pairEvP (fun _ => R) top 0 1 B (y, u) = evKernel R top u (pairView 0 1 y) B := by
  have hd := pairDecode_spec (State.realizable_pairView hy hys 0 1)
  have hm : Measurable (evPair (fun _ => R) top 0 1 (pairDecode (pairView 0 1 y), u)) :=
    (GoodState.const (Ω := ℕ → ℝ × ℝ) _).measurable_evPair _ top 0 1 measurable_id
  rw [evKernel, Measure.map_apply hm hB]
  exact pairEvP_eq (fun _ => hR) (fun _ => hR) (by decide) (by decide) rfl top hB hy hys
    hd.2.1 hd.2.2 hd.1.symm u

/-- The sum over the events of a genome of two sites, of a function of the pair view after the
event, is the sum over the moves of its view. -/
private theorem sum_events_two {R : ℝ} (hR : 0 ≤ R) {x : State X 2} (hx : x.Valid) (hxs : x.Settled)
    (t : ℝ) (Q : PairView X → ℝ≥0∞) (hQ : ∀ o, Q o ≤ 1) :
    ((events (fun _ => R) x).map fun p => ENNReal.ofReal p.2 *
        Q (pairView 0 1 ((x.apply p.1 t).settle))).sum =
      ∑ P ∈ (pairView 0 1 x).objs.powersetCard 2, Q ((pairView 0 1 x).coal P t) +
        ENNReal.ofReal R * ∑ ℓ ∈ (pairView 0 1 x).2.2, Q ((pairView 0 1 x).unlink ℓ) := by
  have hid := sum_events_pairView (fun _ => hR) hx hxs (show (0 : Fin 2) < 1 by decide) t Q
  rw [pairRate_two, ← rate_two hx hxs] at hid
  refine (ENNReal.add_left_inj (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ne_top_of_le_ne_top ENNReal.one_ne_top (hQ _)))).1 hid

/-- **`leaveKernel` follows the moves of the pair view.** -/
theorem isPairKernel_leave {R : ℝ} (hR : 0 ≤ R) (T : ℝ) :
    IsPairKernel (fun o t => leaveKernel (X := X) R T t o) R (T : WithTop ℝ) id where
  prob o t := by unfold leaveKernel; infer_instance
  meas B hB := by
    have hm : ∀ q : PairView X × ℝ, Measurable fun ω => pairView 0 1 (outPopD (fun _ => R) T
        (pairDecode q.1, q.2) ω) := fun q =>
      (GoodState.const (Ω := ℕ → ℝ × ℝ) _).measurable_pairView_outPopD _ T measurable_id 0 1
    have e : (fun q : PairView X × ℝ => leaveKernel (X := X) R T q.2 q.1 B) =
        fun q => pairLeaveP (fun _ => R) T 0 1 B (pairDecode q.1, q.2) := by
      funext q
      rw [leaveKernel, Measure.map_apply (hm q) hB]
      rfl
    rw [e]
    exact (GoodState.pairDecode measurable_fst measurable_snd).measurable_pairLeaveP _ T 0 1 hB
  first o ho hpos t B hB := by
    obtain ⟨hdv, hdx, hds⟩ := pairDecode_spec ho
    set x := pairDecode o
    have hrate : rate (fun _ => R) x = o.rate R := by rw [rate_two hdx hds, hdv]
    have hm : Measurable fun ω => pairView 0 1 (outPopD (fun _ => R) T (x, t) ω) :=
      (GoodState.const (Ω := ℕ → ℝ × ℝ) _).measurable_pairView_outPopD _ T measurable_id 0 1
    obtain ⟨y₀⟩ := ‹Nonempty X›
    have hfs := popSourceLaw_firstStep (fun _ => hR) (T : WithTop ℝ)
      (fun st ω => pairView 0 1 (outPopD (fun _ => R) T st ω)) (pairView 0 1 x) (st := (x, t))
      (by rw [hrate]; exact hpos) (fun st' ω h => by simp only [outPopD_of_step h])
      (fun ω h => by simp only [outPopD_of_none h]) hm
      (fun e => ((GoodState.const (x, t)).applySettle y₀ e
        (measurable_const.add measurable_fst)).measurable_pairView_outPopD _ T measurable_snd 0 1)
      hB
    simp only at hfs
    rw [leaveKernel, Measure.map_apply hm hB]
    show pairLeaveP (fun _ => R) T 0 1 B (x, t) = _
    unfold pairLeaveP
    rw [hfs, hrate, hdv]
    refine lintegral_congr fun w => ?_
    split_ifs
    · congr 1
      rw [moveSum_apply]
      have hsum := sum_events_two hR hdx hds (t + w)
        (fun o' => leaveKernel R T (t + w) o' B) fun o' => prob_le_one
      rw [hdv] at hsum
      rw [← hsum]
      congr 1
      refine List.map_congr_left fun p hp => ?_
      have he : x.IsEvent p.1 := isEvent_of_mem_events (List.mem_map_of_mem hp)
      congr 1
      exact pairLeaveP_two hR T (hdx.apply_settle he _) (State.settled_settle _) hB _
    · rfl
  zero o ho hz t := by
    obtain ⟨hdv, hdx, hds⟩ := pairDecode_spec ho
    have hrate : rate (fun _ => R) (pairDecode o) = 0 := by rw [rate_two hdx hds, hdv, hz]
    have hnone : ∀ ω : ℕ → ℝ × ℝ, stepPop (fun _ => R) (T : WithTop ℝ) (ω 0)
        (pairDecode o, t) = none := by
      intro ω
      simp [stepPop, hrate]
    have : (fun ω => pairView 0 1 (outPopD (fun _ => R) T (pairDecode o, t) ω)) =
        fun _ => o := by
      funext ω
      rw [outPopD_of_none (hnone ω), hdv]
    rw [leaveKernel, this, Measure.map_const, measure_univ, one_smul]
    rfl

/-- **`evKernel` follows the moves of the pair view.** -/
theorem isPairKernel_ev {R : ℝ} (hR : 0 ≤ R) (top : WithTop ℝ) :
    IsPairKernel (fun o t => evKernel (X := X) R top t o) R top fun o => (o.1, o.2.1) where
  prob o t := by unfold evKernel; infer_instance
  meas B hB := by
    have e : (fun q : PairView X × ℝ => evKernel (X := X) R top q.2 q.1 B) =
        fun q => popSourceLaw (Prod.mk q ⁻¹' {p : (PairView X × ℝ) × (ℕ → ℝ × ℝ) |
          evPair (fun _ => R) top 0 1 (pairDecode p.1.1, p.1.2) p.2 ∈ B}) := by
      funext q
      have hm : Measurable (evPair (fun _ => R) top 0 1 (pairDecode q.1, q.2)) :=
        (GoodState.const (Ω := ℕ → ℝ × ℝ) _).measurable_evPair _ top 0 1 measurable_id
      rw [evKernel, Measure.map_apply hm hB]
      rfl
    rw [e]
    exact measurable_measure_prodMk_left
      (((GoodState.pairDecode (measurable_fst.comp measurable_fst)
        (measurable_snd.comp measurable_fst)).measurable_evPair _ top 0 1 measurable_snd) hB)
  first o ho hpos t B hB := by
    obtain ⟨hdv, hdx, hds⟩ := pairDecode_spec ho
    set x := pairDecode o
    have hrate : rate (fun _ => R) x = o.rate R := by rw [rate_two hdx hds, hdv]
    have hm : Measurable (evPair (fun _ => R) top 0 1 (x, t)) :=
      (GoodState.const (Ω := ℕ → ℝ × ℝ) _).measurable_evPair _ top 0 1 measurable_id
    obtain ⟨y₀⟩ := ‹Nonempty X›
    have hfs := popSourceLaw_firstStep (fun _ => hR) top (evPair (fun _ => R) top 0 1)
      (pairObs 0 1 x) (st := (x, t)) (by rw [hrate]; exact hpos)
      (fun st' ω h => evPair_of_stepPop _ top 0 1 (st := (x, t)) hdx h)
      (fun ω h => by
        simp only [evPair, evObs_of_stepPop_none _ top 0 h, evObs_of_stepPop_none _ top 1 h]
        rfl) hm
      (fun e => ((GoodState.const (x, t)).applySettle y₀ e
        (measurable_const.add measurable_fst)).measurable_evPair _ top 0 1 measurable_snd) hB
    rw [evKernel, Measure.map_apply hm hB]
    show popSourceLaw {ω | evPair (fun _ => R) top 0 1 (x, t) ω ∈ B} = _
    have hpo : pairObs 0 1 x = (o.1, o.2.1) :=
      congrArg (fun v : PairView X => (v.1, v.2.1)) hdv
    rw [hfs, hrate, hpo]
    refine lintegral_congr fun w => ?_
    split_ifs
    · congr 1
      rw [moveSum_apply]
      have hsum := sum_events_two hR hdx hds (t + w)
        (fun o' => evKernel R top (t + w) o' B) fun o' => prob_le_one
      rw [hdv] at hsum
      rw [← hsum]
      congr 1
      refine List.map_congr_left fun p hp => ?_
      have he : x.IsEvent p.1 := isEvent_of_mem_events (List.mem_map_of_mem hp)
      congr 1
      exact pairEvP_two hR top (hdx.apply_settle he _) (State.settled_settle _) hB _
    · rfl
  zero o ho hz t := by
    obtain ⟨hdv, hdx, hds⟩ := pairDecode_spec ho
    have hrate : rate (fun _ => R) (pairDecode o) = 0 := by rw [rate_two hdx hds, hdv, hz]
    have hnone : ∀ ω : ℕ → ℝ × ℝ, stepPop (fun _ => R) top (ω 0) (pairDecode o, t) = none := by
      intro ω
      simp [stepPop, hrate]
    have : evPair (fun _ => R) top 0 1 (pairDecode o, t) = fun _ => (o.1, o.2.1) := by
      funext ω
      simp only [evPair, evObs_of_stepPop_none _ top 0 (hnone ω),
        evObs_of_stepPop_none _ top 1 (hnone ω)]
      exact congrArg (fun v : PairView X => (v.1, v.2.1)) hdv
    rw [evKernel, this, Measure.map_const, measure_univ, one_smul]

end Two

end Caster.Hudson
