module

public import Caster.Hudson.PairsKernel

/-!
# Two pairs of sites leaving a population

In a population, the pair views of two pairs of sites `A = (a, a')` and `B = (b, b')`, with
`a < a' < b < b'`, have a joint law close to the product of the laws `leaveKernel` (in a population
of finite length) or `evKernel` (the eventual forests) of the two pairs taken separately, when the
total rate `R = ∑_{a' ≤ c < b} r c` between the pairs is at least `2 |X|`.
-/

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

open Finset MeasureTheory ProbabilityTheory Phylogenetics Wastral Set
open scoped ENNReal

namespace Caster.Hudson

variable {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}

/-! ### The time remaining -/

/-- **The cost of the time remaining**: for a clock of rate `Λ ≥ 1` and a cost `c ≥ 0` per unit
of time, `V(τ) = 2c (e^τ - 1)` is at least the cost `c / Λ` of the next tick, plus `V` after it,
when the tick comes before the time `τ`. -/
private theorem integral_time_potential {Λ c τ : ℝ} (hΛ : 1 ≤ Λ) (hc : 0 ≤ c) (hτ : 0 ≤ τ) :
    ∫ w, (if w < τ then c / Λ + 2 * c * (Real.exp (τ - w) - 1) else 0) ∂expMeasure Λ ≤
      2 * c * (Real.exp τ - 1) := by
  have hΛ0 : 0 < Λ := by linarith
  have := isProbabilityMeasure_expMeasure hΛ0
  have h1 : ∀ w, (if w < τ then c / Λ + 2 * c * (Real.exp (τ - w) - 1) else 0) =
      (c / Λ - 2 * c) * (if w < τ then (1 : ℝ) else 0) +
        2 * c * Real.exp τ * (if w < τ then Real.exp (-(1 * w)) else 0) := by
    intro w
    split_ifs
    · rw [show τ - w = τ + -(1 * w) by ring, Real.exp_add]
      ring
    · ring
  simp_rw [h1]
  have hi1 : Integrable (fun w : ℝ => if w < τ then (1 : ℝ) else 0) (expMeasure Λ) :=
    Integrable.of_bound (Measurable.ite measurableSet_Iio measurable_const
      measurable_const).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun w => by
        split_ifs <;> simp)
  have hi2 : Integrable (fun w : ℝ => if w < τ then Real.exp (-(1 * w)) else 0)
      (expMeasure Λ) := by
    refine Integrable.of_bound (Measurable.ite measurableSet_Iio (by fun_prop)
      measurable_const).aestronglyMeasurable (Real.exp τ) ?_
    filter_upwards [ae_nonneg_expMeasure Λ] with w hw
    split_ifs
    · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.2 (by linarith)
    · simp [(Real.exp_pos τ).le]
  rw [integral_add (hi1.const_mul _) (hi2.const_mul _), integral_const_mul, integral_const_mul,
    integral_expMeasure_ite_lt_exp hΛ0 zero_le_one hτ]
  have hP : ∫ w, (if w < τ then (1 : ℝ) else 0) ∂expMeasure Λ = 1 - Real.exp (-(Λ * τ)) := by
    have : (fun w : ℝ => if w < τ then (1 : ℝ) else 0) = (Iio τ).indicator 1 := by
      funext w
      simp [Set.indicator, Set.mem_Iio]
    rw [this, integral_indicator_one measurableSet_Iio, expMeasure_real_Iio hΛ0 hτ]
  rw [hP]
  -- the inequality
  set E := Real.exp (-(Λ * τ))
  have hE0 : 0 < E := Real.exp_pos _
  have hE1 : E ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  have heτ : 1 ≤ Real.exp τ := Real.one_le_exp hτ
  have hprod : Real.exp τ * Real.exp (-((Λ + 1) * τ)) = E := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hβ : c / Λ ≤ 2 * c / (Λ + 1) := by
    rw [div_le_div_iff₀ hΛ0 (by linarith)]
    nlinarith
  rw [show 2 * c * Real.exp τ * (Λ / (Λ + 1) * (1 - Real.exp (-((Λ + 1) * τ)))) =
      2 * c * Λ / (Λ + 1) * Real.exp τ - 2 * c * Λ / (Λ + 1) *
        (Real.exp τ * Real.exp (-((Λ + 1) * τ))) by ring, hprod]
  have key : 2 * c * (Real.exp τ - 1) - ((c / Λ - 2 * c) * (1 - E) +
      (2 * c * Λ / (Λ + 1) * Real.exp τ - 2 * c * Λ / (Λ + 1) * E)) =
      2 * c / (Λ + 1) * (Real.exp τ - E) - c / Λ * (1 - E) := by
    field_simp
    ring
  have h2 : 2 * c / (Λ + 1) * (Real.exp τ - E) - c / Λ * (1 - E) ≥ 0 := by
    have h3 : 2 * c / (Λ + 1) * (Real.exp τ - E) ≥ 2 * c / (Λ + 1) * (1 - E) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h4 : 2 * c / (Λ + 1) * (1 - E) ≥ c / Λ * (1 - E) :=
      mul_le_mul_of_nonneg_right hβ (by linarith)
    linarith
  linarith

/-! ### The product of two pair kernels, through the moves -/

private theorem moveSum_prod_apply {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    (G : PairView X → ℝ → Measure β) (R : ℝ) (o : PairView X) (u : ℝ) (ν : Measure γ)
    [SFinite ν] {S : Set (β × γ)} (hS : MeasurableSet S) :
    ((moveSum G R o u).prod ν) S = ∑ P ∈ o.objs.powersetCard 2, ((G (o.coal P u) u).prod ν) S +
      ENNReal.ofReal R * ∑ ℓ ∈ o.2.2, ((G (o.unlink ℓ) u).prod ν) S := by
  have hm := measurable_measure_prodMk_left (ν := ν) hS
  simp only [Measure.prod_apply hS]
  rw [moveSum, lintegral_add_measure, lintegral_finsetSum_measure, lintegral_smul_measure,
    lintegral_finsetSum_measure, smul_eq_mul]

private theorem prod_moveSum_apply {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    (G : PairView X → ℝ → Measure γ) (R : ℝ) (o : PairView X) (u : ℝ) (μ : Measure β)
    [SFinite μ] (hG : ∀ o t, IsProbabilityMeasure (G o t)) {S : Set (β × γ)}
    (hS : MeasurableSet S) :
    (μ.prod (moveSum G R o u)) S = ∑ P ∈ o.objs.powersetCard 2, (μ.prod (G (o.coal P u) u)) S +
      ENNReal.ofReal R * ∑ ℓ ∈ o.2.2, (μ.prod (G (o.unlink ℓ) u)) S := by
  have := isFiniteMeasure_moveSum hG R o u
  simp only [Measure.prod_apply_symm hS]
  rw [moveSum, lintegral_add_measure, lintegral_finsetSum_measure, lintegral_smul_measure,
    lintegral_finsetSum_measure, smul_eq_mul]

/-! ### The rates of the two pairs -/

/-- **The rates of the moves of the two views** are at most the total rate, when `R ≥ 2 |X|`. -/
private theorem rates_le_rate {r : ℕ → ℝ} (hr : ∀ b, 0 ≤ r b) {s : State X k} (hs : s.Valid)
    (hset : s.Settled) {a a' b b' : Fin k} (h₁ : a < a') (h₂ : a' < b) (h₃ : b < b')
    (hRN : 2 * (Fintype.card X : ℝ) ≤ gapRate r a' b) :
    (pairView a a' s).rate (pairRate r a a') + (pairView b b' s).rate (pairRate r b b') ≤
        rate r s := by
  have hrate := rate_ge_views hr s h₁ h₂ h₃
  have hch := choose_views_le s a a' b b'
  have hd := s.nDoubleAB_le a a' b b'
  have hl := s.nAB_le hs a a' b b'
  simp only [PairView.rate, State.card_objs_pairView hs hset,
    show (pairView a a' s).2.2 = pairLinks a a' s from rfl,
    show (pairView b b' s).2.2 = pairLinks b b' s from rfl, State.card_pairLinks hs]
  have hch' : (((s.lins.filter (carriesPair a a')).length.choose 2 : ℕ) : ℝ) +
      ((s.lins.filter (carriesPair b b')).length.choose 2 : ℕ) ≤
      ((s.lins.length.choose 2 : ℕ) : ℝ) + s.nDoubleAB a a' b b' := by exact_mod_cast hch
  have hd' : (s.nDoubleAB a a' b b' : ℝ) ≤ gapRate r a' b * s.nAB a a' b b' := by
    have h1 : (s.nDoubleAB a a' b b' : ℝ) ≤ (s.nAB a a' b b' : ℝ) ^ 2 := by exact_mod_cast hd
    have h2 : (s.nAB a a' b b' : ℝ) ≤ 2 * Fintype.card X := by exact_mod_cast hl
    have h0 : (0 : ℝ) ≤ s.nAB a a' b b' := by positivity
    nlinarith
  linarith

/-! ### One step of the two pairs against the product of their kernels -/

/-- **One step of the two pairs against the product of their kernels**: the first-step sum of the
product of two pair kernels, read along the events of the genome, differs from its first-step sum
along the moves of the two views by at most twice the number of double pairs. -/
private theorem sum_events_kernels {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    {r : ℕ → ℝ} (hr : ∀ b, 0 ≤ r b) {s : State X k} (hs : s.Valid) (hset : s.Settled)
    {a a' b b' : Fin k} (h₁ : a < a') (h₂ : a' < b) (h₃ : b < b')
    {G₁ : PairView X → ℝ → Measure β} {G₂ : PairView X → ℝ → Measure γ} {top : WithTop ℝ}
    {φ₁ : PairView X → β} {φ₂ : PairView X → γ}
    (hG₁ : IsPairKernel G₁ (pairRate r a a') top φ₁)
    (hG₂ : IsPairKernel G₂ (pairRate r b b') top φ₂) {S : Set (β × γ)} (hS : MeasurableSet S)
    (v : ℝ) {Λ : ℝ} (hΛ : rate r s ≤ Λ)
    (hc : (pairView a a' s).rate (pairRate r a a') + (pairView b b' s).rate (pairRate r b b') ≤
      Λ) :
    ((events r s).map fun p => ENNReal.ofReal p.2 *
        ((G₁ (pairView a a' ((s.apply p.1 v).settle)) v).prod
          (G₂ (pairView b b' ((s.apply p.1 v).settle)) v)) S).sum +
        ENNReal.ofReal (Λ - rate r s) *
          ((G₁ (pairView a a' s) v).prod (G₂ (pairView b b' s) v)) S ≤
      ((moveSum G₁ (pairRate r a a') (pairView a a' s) v).prod (G₂ (pairView b b' s) v)) S +
        ((G₁ (pairView a a' s) v).prod (moveSum G₂ (pairRate r b b') (pairView b b' s) v)) S +
        ENNReal.ofReal (Λ - (pairView a a' s).rate (pairRate r a a') -
          (pairView b b' s).rate (pairRate r b b')) *
          ((G₁ (pairView a a' s) v).prod (G₂ (pairView b b' s) v)) S +
        2 * s.nDoubleAB a a' b b' ∧
    ((moveSum G₁ (pairRate r a a') (pairView a a' s) v).prod (G₂ (pairView b b' s) v)) S +
        ((G₁ (pairView a a' s) v).prod (moveSum G₂ (pairRate r b b') (pairView b b' s) v)) S +
        ENNReal.ofReal (Λ - (pairView a a' s).rate (pairRate r a a') -
          (pairView b b' s).rate (pairRate r b b')) *
          ((G₁ (pairView a a' s) v).prod (G₂ (pairView b b' s) v)) S ≤
      ((events r s).map fun p => ENNReal.ofReal p.2 *
        ((G₁ (pairView a a' ((s.apply p.1 v).settle)) v).prod
          (G₂ (pairView b b' ((s.apply p.1 v).settle)) v)) S).sum +
        ENNReal.ofReal (Λ - rate r s) *
          ((G₁ (pairView a a' s) v).prod (G₂ (pairView b b' s) v)) S +
        2 * s.nDoubleAB a a' b b' := by
  have := hG₁.prob
  have := hG₂.prob
  set oA := pairView a a' s
  set oB := pairView b b' s
  set cA := oA.rate (pairRate r a a')
  set cB := oB.rate (pairRate r b b')
  set Q : PairView X × PairView X → ℝ≥0∞ := fun p => ((G₁ p.1 v).prod (G₂ p.2 v)) S
  have hQ : ∀ p, Q p ≤ 1 := fun p => prob_le_one
  have hid := sum_events_views hr hs hset h₁ h₂ h₃ v Q hQ
  have hΦA : ((moveSum G₁ (pairRate r a a') oA v).prod (G₂ oB v)) S =
      ∑ P ∈ oA.objs.powersetCard 2, Q (oA.coal P v, oB) +
        ENNReal.ofReal (pairRate r a a') * ∑ ℓ ∈ oA.2.2, Q (oA.unlink ℓ, oB) :=
    moveSum_prod_apply G₁ _ oA v _ hS
  have hΦB : ((G₁ oA v).prod (moveSum G₂ (pairRate r b b') oB v)) S =
      ∑ P ∈ oB.objs.powersetCard 2, Q (oA, oB.coal P v) +
        ENNReal.ofReal (pairRate r b b') * ∑ ℓ ∈ oB.2.2, Q (oA, oB.unlink ℓ) :=
    prod_moveSum_apply G₂ _ oB v _ hG₂.prob hS
  have hRA : 0 ≤ pairRate r a a' := Finset.sum_nonneg fun c _ => hr c
  have hRB : 0 ≤ pairRate r b b' := Finset.sum_nonneg fun c _ => hr c
  have hcA'' : 0 ≤ cA := by
    simp only [cA, PairView.rate]
    positivity
  have hcB : 0 ≤ cB := by
    simp only [cB, PairView.rate]
    positivity
  have hlam0 := rate_nonneg_of hr s
  have hQo : Q (oA, oB) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hQ _)
  have hsplitΛ : ENNReal.ofReal Λ = ENNReal.ofReal (rate r s) + ENNReal.ofReal (Λ - rate r s) := by
    rw [← ENNReal.ofReal_add hlam0 (by linarith)]
    ring_nf
  have hsplitc : ENNReal.ofReal Λ = (ENNReal.ofReal cA + ENNReal.ofReal cB) +
      ENNReal.ofReal (Λ - cA - cB) := by
    rw [← ENNReal.ofReal_add hcA'' hcB, ← ENNReal.ofReal_add (by linarith) (by linarith)]
    ring_nf
  have hc' : (ENNReal.ofReal cA + ENNReal.ofReal cB) * Q (oA, oB) ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp) hQo
  rw [hΦA, hΦB]
  constructor
  · refine (ENNReal.add_le_add_iff_right hc').1 ?_
    calc _ = (((events r s).map fun p => ENNReal.ofReal p.2 *
            Q (pairView a a' ((s.apply p.1 v).settle), pairView b b'
                ((s.apply p.1 v).settle))).sum +
          (ENNReal.ofReal cA + ENNReal.ofReal cB) * Q (oA, oB)) +
          ENNReal.ofReal (Λ - rate r s) * Q (oA, oB) := by ring
      _ ≤ (((∑ P ∈ oA.objs.powersetCard 2, Q (oA.coal P v, oB) +
            ENNReal.ofReal (pairRate r a a') * ∑ ℓ ∈ oA.2.2, Q (oA.unlink ℓ, oB)) +
          (∑ P ∈ oB.objs.powersetCard 2, Q (oA, oB.coal P v) +
            ENNReal.ofReal (pairRate r b b') * ∑ ℓ ∈ oB.2.2, Q (oA, oB.unlink ℓ)) +
          ENNReal.ofReal (rate r s) * Q (oA, oB) + 2 * s.nDoubleAB a a' b b') +
          ENNReal.ofReal (Λ - rate r s) * Q (oA, oB)) := add_le_add hid.1 le_rfl
      _ = _ := by
          have e1 : ENNReal.ofReal (rate r s) * Q (oA, oB) + ENNReal.ofReal (Λ - rate r s) *
              Q (oA, oB) = ENNReal.ofReal Λ * Q (oA, oB) := by rw [hsplitΛ]; ring
          have e2 : ENNReal.ofReal (Λ - cA - cB) * Q (oA, oB) +
              (ENNReal.ofReal cA + ENNReal.ofReal cB) * Q (oA, oB) =
              ENNReal.ofReal Λ * Q (oA, oB) := by rw [hsplitc]; ring
          set ΦA := ∑ P ∈ oA.objs.powersetCard 2, Q (oA.coal P v, oB) +
            ENNReal.ofReal (pairRate r a a') * ∑ ℓ ∈ oA.2.2, Q (oA.unlink ℓ, oB)
          set ΦB := ∑ P ∈ oB.objs.powersetCard 2, Q (oA, oB.coal P v) +
            ENNReal.ofReal (pairRate r b b') * ∑ ℓ ∈ oB.2.2, Q (oA, oB.unlink ℓ)
          set D := 2 * (s.nDoubleAB a a' b b' : ℝ≥0∞)
          change ΦA + ΦB + ENNReal.ofReal (rate r s) * Q (oA, oB) + D +
              ENNReal.ofReal (Λ - rate r s) * Q (oA, oB) =
            ΦA + ΦB + ENNReal.ofReal (Λ - cA - cB) * Q (oA, oB) + D +
              (ENNReal.ofReal cA + ENNReal.ofReal cB) * Q (oA, oB)
          calc _ = ΦA + ΦB + D + (ENNReal.ofReal (rate r s) * Q (oA, oB) +
                ENNReal.ofReal (Λ - rate r s) * Q (oA, oB)) := by ring
            _ = ΦA + ΦB + D + (ENNReal.ofReal (Λ - cA - cB) * Q (oA, oB) +
                (ENNReal.ofReal cA + ENNReal.ofReal cB) * Q (oA, oB)) := by rw [e1, e2]
            _ = _ := by ring
  · refine (ENNReal.add_le_add_iff_right hc').1 ?_
    calc _ = (∑ P ∈ oA.objs.powersetCard 2, Q (oA.coal P v, oB) +
            ENNReal.ofReal (pairRate r a a') * ∑ ℓ ∈ oA.2.2, Q (oA.unlink ℓ, oB)) +
          (∑ P ∈ oB.objs.powersetCard 2, Q (oA, oB.coal P v) +
            ENNReal.ofReal (pairRate r b b') * ∑ ℓ ∈ oB.2.2, Q (oA, oB.unlink ℓ)) +
          ENNReal.ofReal Λ * Q (oA, oB) := by rw [hsplitc]; ring
      _ = ((∑ P ∈ oA.objs.powersetCard 2, Q (oA.coal P v, oB) +
            ENNReal.ofReal (pairRate r a a') * ∑ ℓ ∈ oA.2.2, Q (oA.unlink ℓ, oB)) +
          (∑ P ∈ oB.objs.powersetCard 2, Q (oA, oB.coal P v) +
            ENNReal.ofReal (pairRate r b b') * ∑ ℓ ∈ oB.2.2, Q (oA, oB.unlink ℓ)) +
          ENNReal.ofReal (rate r s) * Q (oA, oB)) +
          ENNReal.ofReal (Λ - rate r s) * Q (oA, oB) := by rw [hsplitΛ]; ring
      _ ≤ ((((events r s).map fun p => ENNReal.ofReal p.2 *
            Q (pairView a a' ((s.apply p.1 v).settle), pairView b b'
                ((s.apply p.1 v).settle))).sum +
          (ENNReal.ofReal cA + ENNReal.ofReal cB) * Q (oA, oB) +
            2 * s.nDoubleAB a a' b b') +
          ENNReal.ofReal (Λ - rate r s) * Q (oA, oB)) := add_le_add hid.2 le_rfl
      _ = _ := by ring

/-! ### The potential -/

private theorem ofReal_list_sum_map {α : Type*} (l : List α) (f : α → ℝ) (hf : ∀ a ∈ l, 0 ≤ f a) :
    (l.map fun a => ENNReal.ofReal (f a)).sum = ENNReal.ofReal (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih fun b hb => hf b (List.mem_cons_of_mem _ hb),
      List.map_cons, List.sum_cons, ENNReal.ofReal_add (hf a List.mem_cons_self)
        (List.sum_nonneg fun x hx => by
          obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
          exact hf b (List.mem_cons_of_mem _ hb))]

/-- The cost of the time remaining `τ`, per unit of the rate `R`. -/
def timePot (N : ℕ) (τ : ℝ) : ℝ := 32 * (N : ℝ) ^ 3 * (Real.exp (max τ 0) - 1)

theorem timePot_nonneg (N : ℕ) (τ : ℝ) : 0 ≤ timePot N τ := by
  unfold timePot
  have : 1 ≤ Real.exp (max τ 0) := Real.one_le_exp (le_max_right _ _)
  have : (0 : ℝ) ≤ (N : ℝ) ^ 3 := by positivity
  nlinarith

/-- **The potential of the AB lineages and of the time remaining**: `(4 |X| ℓ + V(τ)) / R`. -/
def pairsPot (N : ℕ) (R : ℝ) (ℓ : ℕ) (τ : ℝ) : ℝ := (4 * (N : ℝ) * ℓ + timePot N τ) / R

private theorem pairsPot_nonneg (N : ℕ) {R : ℝ} (hR : 0 ≤ R) (ℓ : ℕ) (τ : ℝ) :
    0 ≤ pairsPot N R ℓ τ :=
  div_nonneg (add_nonneg (by positivity) (timePot_nonneg N τ)) hR

/-- **The potential along the events**: the first-step sum of the potential, plus twice the double
pairs, is at most `Λ` times the potential of the AB lineages, plus the cost `16 |X|³ / R` of a
tick, plus the time remaining. -/
private theorem sum_events_pairsPot {r : ℕ → ℝ} (hr : ∀ b, 0 ≤ r b) {s : State X k} (hs : s.Valid)
    {a a' b b' : Fin k} (h₁ : a < a') (h₂ : a' < b) (h₃ : b < b')
    (hRN : 2 * (Fintype.card X : ℝ) ≤ gapRate r a' b) (hX : 0 < Fintype.card X) (v τ : ℝ)
    {Λ : ℝ} (hΛ : rate r s ≤ Λ) :
    ((events r s).map fun p => ENNReal.ofReal p.2 * ENNReal.ofReal
        (pairsPot (Fintype.card X) (gapRate r a' b)
            (((s.apply p.1 v).settle).nAB a a' b b') τ)).sum +
      ENNReal.ofReal (Λ - rate r s) *
        ENNReal.ofReal (pairsPot (Fintype.card X) (gapRate r a' b) (s.nAB a a' b b') τ) +
      2 * s.nDoubleAB a a' b b' ≤
    ENNReal.ofReal (Λ * (4 * Fintype.card X * s.nAB a a' b b' / gapRate r a' b) +
      16 * (Fintype.card X : ℝ) ^ 3 / gapRate r a' b +
      Λ * (timePot (Fintype.card X) τ / gapRate r a' b)) := by
  set N := Fintype.card X
  set R := gapRate r a' b
  set ℓ := s.nAB a a' b b'
  set V := timePot N τ
  have hN : (0 : ℝ) < N := by exact_mod_cast hX
  have hR : 0 < R := by linarith
  have hV := timePot_nonneg N τ
  have hev := events_nonneg hr (s := s)
  have hlam := rate_nonneg_of hr s
  -- in the reals
  have hsum := sum_events_nAB hr hs h₁ h₂ h₃ v
  have hd := s.nDoubleAB_le a a' b b'
  have hl := s.nAB_le hs a a' b b'
  rw [← ENNReal.ofReal_mul (by linarith)]
  have e1 : ((events r s).map fun p => ENNReal.ofReal p.2 * ENNReal.ofReal
      (pairsPot N R (((s.apply p.1 v).settle).nAB a a' b b') τ)) =
      (events r s).map fun p => ENNReal.ofReal
        (p.2 * pairsPot N R (((s.apply p.1 v).settle).nAB a a' b b') τ) := by
    refine List.map_congr_left fun p hp => ?_
    rw [ENNReal.ofReal_mul (hev p hp)]
  have hnn1 : 0 ≤ ((events r s).map fun p =>
      p.2 * pairsPot N R (((s.apply p.1 v).settle).nAB a a' b b') τ).sum :=
    List.sum_nonneg fun x hx => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      exact mul_nonneg (hev p hp) (pairsPot_nonneg N hR.le _ _)
  have hnn2 : 0 ≤ (Λ - rate r s) * pairsPot N R ℓ τ :=
    mul_nonneg (by linarith) (pairsPot_nonneg N hR.le _ _)
  rw [e1, ofReal_list_sum_map _ _ fun p hp => mul_nonneg (hev p hp) (pairsPot_nonneg N hR.le _ _),
    show (2 : ℝ≥0∞) * (s.nDoubleAB a a' b b' : ℝ≥0∞) =
      ENNReal.ofReal (2 * s.nDoubleAB a a' b b') by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast]; norm_num,
    ← ENNReal.ofReal_add hnn1 hnn2, ← ENNReal.ofReal_add (add_nonneg hnn1 hnn2) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  -- the potential splits into the AB lineages and the time remaining
  have hsplit : ((events r s).map fun p =>
      p.2 * pairsPot N R (((s.apply p.1 v).settle).nAB a a' b b') τ).sum =
      4 * N / R * ((events r s).map fun p =>
        p.2 * ((((s.apply p.1 v).settle).nAB a a' b b' : ℕ) : ℝ)).sum + rate r s * (V / R) := by
    rw [← List.sum_map_mul_left, show rate r s = ((events r s).map Prod.snd).sum from rfl,
      ← List.sum_map_mul_right, ← List.sum_map_add]
    congr 1
    refine List.map_congr_left fun p _ => ?_
    simp only [pairsPot]
    field_simp
    ring
  rw [hsplit]
  have hd' : (s.nDoubleAB a a' b b' : ℝ) ≤ (ℓ : ℝ) * (2 * N) := by
    have h1 : (s.nDoubleAB a a' b b' : ℝ) ≤ (ℓ : ℝ) ^ 2 := by exact_mod_cast hd
    have h2 : (ℓ : ℝ) ≤ 2 * N := by exact_mod_cast hl
    have h0 : (0 : ℝ) ≤ ℓ := by positivity
    nlinarith
  have hp : pairsPot N R ℓ τ = (4 * N * ℓ + V) / R := rfl
  rw [hp]
  have key : 4 * N / R * (((events r s).map fun p =>
      p.2 * ((((s.apply p.1 v).settle).nAB a a' b b' : ℕ) : ℝ)).sum + R * ℓ) ≤
      4 * N / R * (rate r s * ℓ + 4 * (N : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_left hsum (by positivity)
  have hRR : 4 * N / R * (R * ℓ) = 4 * N * ℓ := by field_simp
  have e2 : 4 * N / R * (rate r s * ℓ + 4 * (N : ℝ) ^ 2) =
      rate r s * (4 * N * ℓ / R) + 16 * (N : ℝ) ^ 3 / R := by
    field_simp
    ring
  have e3 : (Λ - rate r s) * ((4 * N * ℓ + V) / R) =
      (Λ - rate r s) * (4 * N * ℓ / R) + (Λ - rate r s) * (V / R) := by ring
  nlinarith [key, hRR, e2, e3]

/-- **The potential over the next tick**: the potential after the next tick of a clock of rate
`Λ ≥ 1`, plus the cost `16 |X|³ / (R Λ)` of the tick, when it comes before the top, is at most the
current potential. -/
private theorem lintegral_pairsPot_le {Λ R A : ℝ} (hΛ : 1 ≤ Λ) (hR : 0 < R) (hA : 0 ≤ A) (N : ℕ)
    (T t : ℝ) :
    ∫⁻ w, (if ((t + w : ℝ) : WithTop ℝ) < (T : WithTop ℝ) then
      ENNReal.ofReal (A + 16 * (N : ℝ) ^ 3 / (R * Λ) + timePot N (T - (t + w)) / R) else 0)
      ∂expMeasure Λ ≤ ENNReal.ofReal (A + timePot N (T - t) / R) := by
  have hΛ0 : 0 < Λ := by linarith
  have := isProbabilityMeasure_expMeasure hΛ0
  set c : ℝ := 16 * (N : ℝ) ^ 3
  have hc : 0 ≤ c := by positivity
  rcases le_or_gt T t with hTt | hTt
  · have h0 : ∀ᵐ w ∂expMeasure Λ, (if ((t + w : ℝ) : WithTop ℝ) < (T : WithTop ℝ) then
        ENNReal.ofReal (A + 16 * (N : ℝ) ^ 3 / (R * Λ) + timePot N (T - (t + w)) / R) else 0) =
            0 := by
      filter_upwards [ae_nonneg_expMeasure Λ] with w hw
      rw [ite_eq_right]
      intro h
      have : t + w < T := by exact_mod_cast h
      linarith
    rw [lintegral_congr_ae h0, lintegral_zero]
    exact bot_le
  set τ := T - t with hτdef
  have hτ : 0 < τ := by linarith
  set f : ℝ → ℝ := fun w => (if w < τ then A else 0) +
    1 / R * (if w < τ then c / Λ + 2 * c * (Real.exp (τ - w) - 1) else 0) with hf
  have hfeq : ∀ w, (if ((t + w : ℝ) : WithTop ℝ) < (T : WithTop ℝ) then
      ENNReal.ofReal (A + 16 * (N : ℝ) ^ 3 / (R * Λ) + timePot N (T - (t + w)) / R) else 0) =
      ENNReal.ofReal (f w) := by
    intro w
    have hiff : ((t + w : ℝ) : WithTop ℝ) < (T : WithTop ℝ) ↔ w < τ := by
      rw [WithTop.coe_lt_coe]
      constructor <;> intro h <;> linarith
    by_cases hw : w < τ
    · rw [ite_eq_left (hiff.2 hw)]
      simp only [f, ite_eq_left hw]
      congr 1
      have hm : max (T - (t + w)) 0 = τ - w := by
        rw [max_eq_left (by linarith)]
        ring
      simp only [timePot, hm]
      field_simp
      ring
    · rw [ite_eq_right (fun h => hw (hiff.1 h))]
      simp [f, hw]
  have hf0 : ∀ w, 0 ≤ f w := by
    intro w
    simp only [f]
    split_ifs with hw
    · have : 1 ≤ Real.exp (τ - w) := Real.one_le_exp (by linarith)
      have : 0 ≤ c / Λ := by positivity
      have : 0 ≤ 1 / R * (c / Λ + 2 * c * (Real.exp (τ - w) - 1)) :=
        mul_nonneg (by positivity) (by nlinarith)
      linarith
    · simp
  have hi1 : Integrable (fun w : ℝ => if w < τ then A else 0) (expMeasure Λ) :=
    Integrable.of_bound (Measurable.ite measurableSet_Iio measurable_const
      measurable_const).aestronglyMeasurable A (Filter.Eventually.of_forall fun w => by
        split_ifs <;> simp [abs_of_nonneg hA, hA])
  have hi2 : Integrable (fun w : ℝ => if w < τ then c / Λ + 2 * c * (Real.exp (τ - w) - 1)
      else 0) (expMeasure Λ) := by
    refine Integrable.of_bound (Measurable.ite measurableSet_Iio (by fun_prop)
      measurable_const).aestronglyMeasurable (c / Λ + 2 * c * Real.exp τ) ?_
    filter_upwards [ae_nonneg_expMeasure Λ] with w hw
    split_ifs with hw'
    · have h1 : 1 ≤ Real.exp (τ - w) := Real.one_le_exp (by linarith)
      have h2 : Real.exp (τ - w) ≤ Real.exp τ := Real.exp_le_exp.2 (by linarith)
      have h3 : 0 ≤ c / Λ := by positivity
      rw [Real.norm_eq_abs, abs_of_nonneg (by nlinarith)]
      nlinarith
    · simp only [norm_zero]
      have : 0 ≤ c / Λ := by positivity
      have : 1 ≤ Real.exp τ := Real.one_le_exp hτ.le
      nlinarith
  have hfi : Integrable f (expMeasure Λ) := hi1.add (hi2.const_mul _)
  rw [lintegral_congr hfeq, ← ofReal_integral_eq_lintegral_ofReal hfi
    (Filter.Eventually.of_forall hf0)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [integral_add hi1 (hi2.const_mul _), integral_const_mul]
  have hP : ∫ w, (if w < τ then A else 0) ∂expMeasure Λ ≤ A := by
    have : (fun w : ℝ => if w < τ then A else 0) = (Set.Iio τ).indicator fun _ => A := by
      funext w
      simp [Set.indicator, Set.mem_Iio]
    rw [this, integral_indicator_const _ measurableSet_Iio, smul_eq_mul]
    have : (expMeasure Λ).real (Set.Iio τ) ≤ 1 := measureReal_le_one
    nlinarith
  have hT := integral_time_potential hΛ hc hτ.le
  have hV : timePot N τ = 2 * c * (Real.exp τ - 1) := by
    simp only [timePot, max_eq_left hτ.le, c]
    ring
  rw [hV]
  have : 1 / R * ∫ w, (if w < τ then c / Λ + 2 * c * (Real.exp (τ - w) - 1) else 0)
      ∂expMeasure Λ ≤ 2 * c * (Real.exp τ - 1) / R := by
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right hT hR.le
  linarith

/-! ### In a population of finite length -/

/-- The probability that the pair views of the two pairs leaving a population are in `S`. -/
def pairsLeaveP (r : ℕ → ℝ) (T : ℝ) (a a' b b' : Fin k) (S : Set (PairView X × PairView X))
    (st : State X k × ℝ) : ℝ≥0∞ :=
  popSourceLaw {ω | (pairView a a' (outPopD r T st ω), pairView b b' (outPopD r T st ω)) ∈ S}

private theorem pairsLeaveP_firstStep [Nonempty X] {r : ℕ → ℝ} (hr : ∀ b, 0 ≤ r b) (T : ℝ)
    {s : State X k} (a a' b b' : Fin k) {Λ : ℝ} (hΛ : 0 < Λ) (hsΛ : rate r s ≤ Λ)
    {S : Set (PairView X × PairView X)} (hS : MeasurableSet S) (t : ℝ) :
    pairsLeaveP r T a a' b b' S (s, t) = ∫⁻ w, (if ((t + w : ℝ) : WithTop ℝ) <
      (T : WithTop ℝ) then (((events r s).map fun p => ENNReal.ofReal p.2 *
          pairsLeaveP r T a a' b b' S ((s.apply p.1 (t + w)).settle, t + w)).sum +
        ENNReal.ofReal (Λ - rate r s) * pairsLeaveP r T a a' b b' S (s, t + w)) /
          ENNReal.ofReal Λ
      else S.indicator 1 (pairView a a' s, pairView b b' s)) ∂expMeasure Λ :=
  popSourceLaw_firstStep_unif hr (T : WithTop ℝ)
    (fun st ω => (pairView a a' (outPopD r T st ω), pairView b b' (outPopD r T st ω)))
    (pairView a a' s, pairView b b' s) (fun t' st' ω h => by simp only [outPopD_of_step h])
    (fun t' ω h => by simp only [outPopD_of_none h])
    (fun Ω _ S W hS hW => (hS.measurable_pairView_outPopD r T hW a a').prodMk
      (hS.measurable_pairView_outPopD r T hW b b')) hΛ hsΛ hS t

/-- **Two pairs of sites leaving a population of finite length**: from a valid settled state at
the height `t`, when `R ≥ 2 |X|`, the probability that their pair views are in `S` is within the
potential `(4 |X| ℓ + V(T -
    t)) / R` of its value for the product of their kernels, with `ℓ` the AB lineages. -/
theorem pairs_leave_close [Nonempty X] {r : ℕ → ℝ} (hr : ∀ b, 0 ≤ r b) {a a' b b' : Fin k}
    (h₁ : a < a') (h₂ : a' < b) (h₃ : b < b')
    (hRN : 2 * (Fintype.card X : ℝ) ≤ gapRate r a' b) (T : ℝ)
    {S : Set (PairView X × PairView X)} (hS : MeasurableSet S) (s : State X k) (t : ℝ)
    (hs : s.Valid) (hset : s.Settled) :
    pairsLeaveP r T a a' b b' S (s, t) ≤
      ((leaveKernel (pairRate r a a') T t (pairView a a' s)).prod
        (leaveKernel (pairRate r b b') T t (pairView b b' s))) S +
      ENNReal.ofReal (pairsPot (Fintype.card X) (gapRate r a' b) (s.nAB a a' b b') (T - t)) ∧
    ((leaveKernel (pairRate r a a') T t (pairView a a' s)).prod
        (leaveKernel (pairRate r b b') T t (pairView b b' s))) S ≤
      pairsLeaveP r T a a' b b' S (s, t) +
      ENNReal.ofReal (pairsPot (Fintype.card X) (gapRate r a' b) (s.nAB a a' b b') (T - t)) := by
  set N := Fintype.card X
  set R := gapRate r a' b
  set RA := pairRate r a a'
  set RB := pairRate r b b'
  have hX : 0 < N := Fintype.card_pos
  have hN : (0 : ℝ) < N := by exact_mod_cast hX
  have hR : 0 < R := by linarith
  have hRA : 0 ≤ RA := Finset.sum_nonneg fun c _ => hr c
  have hRB : 0 ≤ RB := Finset.sum_nonneg fun c _ => hr c
  have hGA := isPairKernel_leave (X := X) hRA T
  have hGB := isPairKernel_leave (X := X) hRB T
  set Λ : ℝ := max ((((k * N).choose 2 : ℕ) : ℝ) + (k * N : ℕ) *
      ((List.range k).map r).sum) 1 with hΛdef
  have hΛ1 : 1 ≤ Λ := le_max_right _ _
  have hΛ0 : 0 < Λ := by linarith
  have hΛr : ∀ x : State X k, x.Valid → rate r x ≤ Λ := fun x hx =>
    (rate_le hr hx).trans (le_max_left _ _)
  have := isProbabilityMeasure_expMeasure hΛ0
  have hΛ0' : ENNReal.ofReal Λ ≠ 0 := by simpa using hΛ0
  set t₀ := t
  set H : State X k → ℝ → ℝ≥0∞ := fun x u => pairsLeaveP r T a a' b b' S (x, u)
  set K : State X k → ℝ → ℝ≥0∞ := fun x u =>
    ((leaveKernel RA T u (pairView a a' x)).prod (leaveKernel RB T u (pairView b b' x))) S
  set U : State X k → ℝ → ℝ≥0∞ := fun x u => ENNReal.ofReal (pairsPot N R (x.nAB a a' b b') (T - u))
  set C : State X k → ℝ → Prop := fun x u => x.Valid ∧ x.Settled ∧ t₀ ≤ u
  set q := ENNReal.ofReal (1 - Real.exp (-(Λ * (T - t₀))))
  have hq : q < 1 := by
    rw [ENNReal.ofReal_lt_one]
    linarith [Real.exp_pos (-(Λ * (T - t₀)))]
  -- the values at or above the top
  have htopH : ∀ x u, ¬ (((u : ℝ) : WithTop ℝ) < (T : WithTop ℝ)) → x.Valid →
      H x u = S.indicator 1 (pairView a a' x, pairView b b' x) := by
    intro x u hu hx
    simp only [H]
    rw [pairsLeaveP_firstStep hr T a a' b b' hΛ0 (hΛr x hx) hS u]
    have : ∀ᵐ w ∂expMeasure Λ, (if ((u + w : ℝ) : WithTop ℝ) < (T : WithTop ℝ) then
        (((events r x).map fun p => ENNReal.ofReal p.2 *
          pairsLeaveP r T a a' b b' S ((x.apply p.1 (u + w)).settle, u + w)).sum +
        ENNReal.ofReal (Λ - rate r x) * pairsLeaveP r T a a' b b' S (x, u + w)) /
          ENNReal.ofReal Λ
        else S.indicator 1 (pairView a a' x, pairView b b' x)) =
        S.indicator 1 (pairView a a' x, pairView b b' x) := by
      filter_upwards [ae_nonneg_expMeasure Λ] with w hw
      rw [ite_eq_right]
      intro h
      exact hu (lt_of_le_of_lt (by exact_mod_cast (by linarith : u ≤ u + w)) h)
    rw [lintegral_congr_ae this, lintegral_const, measure_univ, mul_one]
  have htopK : ∀ x u, ¬ (((u : ℝ) : WithTop ℝ) < (T : WithTop ℝ)) → x.Valid → x.Settled →
      K x u = S.indicator 1 (pairView a a' x, pairView b b' x) := by
    intro x u hu hx hxs
    simp only [K]
    rw [(hGA.of_not_lt (State.realizable_pairView hx hxs a a') hRA hu).1,
      (hGB.of_not_lt (State.realizable_pairView hx hxs b b') hRB hu).1, Measure.dirac_prod_dirac,
      Measure.dirac_apply' _ hS]
    rfl
  -- the one-step bound, in both directions
  have bound : ∀ (F G : State X k → ℝ → ℝ≥0∞), (F = H ∧ G = K) ∨ (F = K ∧ G = H) →
      ∀ Sx : ℝ≥0∞, (∀ x u, C x u → F x u ≤ G x u + U x u + Sx) →
      ∀ x u, C x u → F x u ≤ G x u + U x u + q * Sx := by
    intro F G hFG Sx hSx x u hc
    obtain ⟨hx, hxs, hu⟩ := hc
    by_cases hlt : ((u : ℝ) : WithTop ℝ) < (T : WithTop ℝ)
    swap
    · have e : F x u = G x u := by
        rcases hFG with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [htopH x u hlt hx, htopK x u hlt hx hxs]
        · rw [htopH x u hlt hx, htopK x u hlt hx hxs]
      rw [e, add_assoc]
      exact le_self_add
    have hc := rates_le_rate hr hx hxs h₁ h₂ h₃ hRN
    have hcΛ : (pairView a a' x).rate RA + (pairView b b' x).rate RB ≤ Λ := hc.trans (hΛr x hx)
    -- the two first steps
    have hH := pairsLeaveP_firstStep hr T a a' b b' hΛ0 (hΛr x hx) hS u
    have hK := pairKernel_prod_eq_lintegral hGA hGB hRA hRB (State.realizable_pairView hx hxs a a')
      (State.realizable_pairView hx hxs b b') hΛ0 hcΛ hS u
    have hH' : H x u = _ := hH
    have hK' : K x u = _ := hK
    -- the bound on the integrands
    set J : ℝ → ℝ≥0∞ := fun w => if ((u + w : ℝ) : WithTop ℝ) < (T : WithTop ℝ) then
      ENNReal.ofReal (4 * N * x.nAB a a' b b' / R + 16 * (N : ℝ) ^ 3 / (R * Λ) +
        timePot N (T - (u + w)) / R) else 0 with hJ
    set I : ℝ → ℝ≥0∞ := fun w => if ((u + w : ℝ) : WithTop ℝ) <
        (T : WithTop ℝ) then Sx else 0 with hI
    have hJm : Measurable J :=
      Measurable.ite (Measurable.measurableSet_coe_lt (measurable_const_add u) _)
      (ENNReal.measurable_ofReal.comp (by unfold timePot; fun_prop)) measurable_const
    have hIm : Measurable I :=
      Measurable.ite (Measurable.measurableSet_coe_lt (measurable_const_add u) _)
      measurable_const measurable_const
    -- the integrand of one step
    have hstep : ∀ v : ℝ, t₀ ≤ v →
        ((events r x).map fun p => ENNReal.ofReal p.2 * U ((x.apply p.1 v).settle) v).sum +
          ENNReal.ofReal (Λ - rate r x) * U x v + 2 * x.nDoubleAB a a' b b' ≤
          ENNReal.ofReal Λ * ENNReal.ofReal (4 * N * x.nAB a a' b b' / R +
            16 * (N : ℝ) ^ 3 / (R * Λ) + timePot N (T - v) / R) := by
      intro v _
      refine (sum_events_pairsPot hr hx h₁ h₂ h₃ hRN hX v (T - v) (hΛr x hx)).trans
        (le_of_eq ?_)
      rw [← ENNReal.ofReal_mul hΛ0.le]
      congr 1
      have hR' : gapRate r a' b ≠ 0 := hR.ne'
      have hΛ' : Λ ≠ 0 := hΛ0.ne'
      field_simp
      ring
    have hsplit : ∀ v : ℝ, t₀ ≤ v → ∀ (Φ : State X k → ℝ≥0∞),
        (∀ y, y.Valid → y.Settled → Φ y ≤ G y v + U y v + Sx) →
        ((events r x).map fun p => ENNReal.ofReal p.2 * Φ ((x.apply p.1 v).settle)).sum +
          ENNReal.ofReal (Λ - rate r x) * Φ x ≤
        (((events r x).map fun p => ENNReal.ofReal p.2 * G ((x.apply p.1 v).settle) v).sum +
          ENNReal.ofReal (Λ - rate r x) * G x v) +
        (((events r x).map fun p => ENNReal.ofReal p.2 * U ((x.apply p.1 v).settle) v).sum +
          ENNReal.ofReal (Λ - rate r x) * U x v) + ENNReal.ofReal Λ * Sx := by
      intro v hv Φ hΦ
      have hsum : ((events r x).map fun p => ENNReal.ofReal p.2).sum +
          ENNReal.ofReal (Λ - rate r x) = ENNReal.ofReal Λ := by
        rw [hudson_ofReal_list_sum _ (events_nonneg hr),
          show ((events r x).map Prod.snd).sum = rate r x from rfl,
          ← ENNReal.ofReal_add (rate_nonneg_of hr x) (by linarith [hΛr x hx])]
        ring_nf
      calc _ ≤ ((events r x).map fun p => ENNReal.ofReal p.2 *
            (G ((x.apply p.1 v).settle) v + U ((x.apply p.1 v).settle) v + Sx)).sum +
            ENNReal.ofReal (Λ - rate r x) * (G x v + U x v + Sx) := by
            refine add_le_add (List.sum_le_sum fun p hp => mul_le_mul' le_rfl ?_)
              (mul_le_mul' le_rfl (hΦ x hx hxs))
            have he : x.IsEvent p.1 := isEvent_of_mem_events (List.mem_map_of_mem hp)
            exact hΦ _ (hx.apply_settle he v) (State.settled_settle _)
        _ = _ := by
            simp only [mul_add, List.sum_map_add, List.sum_map_mul_right]
            rw [← hsum]
            ring
    -- integrating one step
    set pot : ℝ → ℝ≥0∞ := fun v => ENNReal.ofReal (4 * N * x.nAB a a' b b' / R +
      16 * (N : ℝ) ^ 3 / (R * Λ) + timePot N (T - v) / R) with hpot
    have hint : ∀ (nF nG : ℝ → ℝ≥0∞),
        (∀ v, t₀ ≤ v → nF v ≤ nG v + ENNReal.ofReal Λ * pot v + ENNReal.ofReal Λ * Sx) →
        ∫⁻ w, (if ((u + w : ℝ) : WithTop ℝ) < (T : WithTop ℝ) then nF (u + w) / ENNReal.ofReal Λ
          else S.indicator 1 (pairView a a' x, pairView b b' x)) ∂expMeasure Λ ≤
        ∫⁻ w, (if ((u + w : ℝ) : WithTop ℝ) < (T : WithTop ℝ) then nG (u + w) / ENNReal.ofReal Λ
          else S.indicator 1 (pairView a a' x, pairView b b' x)) ∂expMeasure Λ +
          U x u + q * Sx := by
      intro nF nG hFG'
      have hpt : ∀ᵐ w ∂expMeasure Λ, (if ((u + w : ℝ) : WithTop ℝ) < (T : WithTop ℝ) then
          nF (u + w) / ENNReal.ofReal Λ
          else S.indicator 1 (pairView a a' x, pairView b b' x)) ≤
          (if ((u + w : ℝ) : WithTop ℝ) < (T : WithTop ℝ) then nG (u + w) / ENNReal.ofReal Λ
          else S.indicator 1 (pairView a a' x, pairView b b' x)) + J w + I w := by
        filter_upwards [ae_nonneg_expMeasure Λ] with w hw
        by_cases hw' : ((u + w : ℝ) : WithTop ℝ) < (T : WithTop ℝ)
        · simp only [ite_eq_left hw', hJ, hI]
          calc nF (u + w) / ENNReal.ofReal Λ
              ≤ (nG (u + w) + ENNReal.ofReal Λ * pot (u + w) + ENNReal.ofReal Λ * Sx) /
                ENNReal.ofReal Λ := ENNReal.div_le_div_right (hFG' _ (by linarith)) _
            _ = _ := by
                rw [ENNReal.add_div, ENNReal.add_div, mul_comm (ENNReal.ofReal Λ),
                  ENNReal.mul_div_cancel_right hΛ0' ENNReal.ofReal_ne_top,
                  mul_comm (ENNReal.ofReal Λ), ENNReal.mul_div_cancel_right hΛ0'
                    ENNReal.ofReal_ne_top]
        · simp only [ite_eq_right hw', hJ, hI, add_zero]
          exact le_rfl
      calc _ ≤ ∫⁻ w, ((if ((u + w : ℝ) : WithTop ℝ) < (T : WithTop ℝ) then
            nG (u + w) / ENNReal.ofReal Λ
            else S.indicator 1 (pairView a a' x, pairView b b' x)) + J w + I w) ∂expMeasure Λ :=
            lintegral_mono_ae hpt
        _ = ∫⁻ w, (if ((u + w : ℝ) : WithTop ℝ) < (T : WithTop ℝ) then
            nG (u + w) / ENNReal.ofReal Λ
            else S.indicator 1 (pairView a a' x, pairView b b' x)) ∂expMeasure Λ +
            ∫⁻ w, J w ∂expMeasure Λ + ∫⁻ w, I w ∂expMeasure Λ := by
            rw [lintegral_add_right _ hIm, lintegral_add_right _ hJm]
        _ ≤ _ := by
            refine add_le_add (add_le_add le_rfl ?_) ?_
            · have := lintegral_pairsPot_le (A := 4 * N * x.nAB a a' b b' / R) hΛ1 hR
                (by positivity) N T u
              simp only [hJ]
              refine this.trans (le_of_eq ?_)
              simp only [U, pairsPot]
              congr 1
              ring
            · have e : I = {w : ℝ | ((u + w : ℝ) : WithTop ℝ) < (T : WithTop ℝ)}.indicator
                  fun _ => Sx := by
                funext w
                simp only [hI, Set.indicator, Set.mem_ofPred_eq]
              rw [e, lintegral_indicator_const (Measurable.measurableSet_coe_lt
                (measurable_const_add u) _), mul_comm]
              exact mul_le_mul' (expMeasure_lt_top_le hΛ0 hu) le_rfl
    -- the two directions
    have hkern := fun v => sum_events_kernels hr hx hxs h₁ h₂ h₃ hGA hGB hS v (hΛr x hx) hcΛ
    rcases hFG with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hH', hK']
      refine hint (fun v => ((events r x).map fun p => ENNReal.ofReal p.2 *
          pairsLeaveP r T a a' b b' S ((x.apply p.1 v).settle, v)).sum +
        ENNReal.ofReal (Λ - rate r x) * pairsLeaveP r T a a' b b' S (x, v))
        (fun v => ((moveSum (fun o t => leaveKernel RA T t o) RA (pairView a a' x) v).prod
            (leaveKernel RB T v (pairView b b' x))) S +
          ((leaveKernel RA T v (pairView a a' x)).prod
            (moveSum (fun o t => leaveKernel RB T t o) RB (pairView b b' x) v)) S +
          ENNReal.ofReal (Λ - (pairView a a' x).rate RA - (pairView b b' x).rate RB) *
            ((leaveKernel RA T v (pairView a a' x)).prod (leaveKernel RB T v
                (pairView b b' x))) S) fun v hv => ?_
      have h1 := hsplit v hv (fun y => H y v) fun y hy hys => hSx y v ⟨hy, hys, hv⟩
      have h2 := (hkern v).1
      have h3 := hstep v hv
      calc _ ≤ _ := h1
        _ ≤ (((moveSum (fun o t => leaveKernel RA T t o) RA (pairView a a' x) v).prod
              (leaveKernel RB T v (pairView b b' x))) S +
            ((leaveKernel RA T v (pairView a a' x)).prod
              (moveSum (fun o t => leaveKernel RB T t o) RB (pairView b b' x) v)) S +
            ENNReal.ofReal (Λ - (pairView a a' x).rate RA - (pairView b b' x).rate RB) *
              ((leaveKernel RA T v (pairView a a' x)).prod
                (leaveKernel RB T v (pairView b b' x))) S +
            2 * x.nDoubleAB a a' b b') +
            (((events r x).map fun p => ENNReal.ofReal p.2 * U ((x.apply p.1 v).settle) v).sum +
              ENNReal.ofReal (Λ - rate r x) * U x v) + ENNReal.ofReal Λ * Sx :=
            add_le_add (add_le_add h2 le_rfl) le_rfl
        _ ≤ _ := by
            have h4 : 2 * (x.nDoubleAB a a' b b' : ℝ≥0∞) +
                (((events r x).map fun p => ENNReal.ofReal p.2 * U ((x.apply p.1 v).settle) v).sum +
                  ENNReal.ofReal (Λ - rate r x) * U x v) ≤ ENNReal.ofReal Λ * pot v := by
              rw [add_comm]
              exact h3
            calc _ = (((moveSum (fun o t => leaveKernel RA T t o) RA (pairView a a' x) v).prod
                    (leaveKernel RB T v (pairView b b' x))) S +
                  ((leaveKernel RA T v (pairView a a' x)).prod
                    (moveSum (fun o t => leaveKernel RB T t o) RB (pairView b b' x) v)) S +
                  ENNReal.ofReal (Λ - (pairView a a' x).rate RA - (pairView b b' x).rate RB) *
                    ((leaveKernel RA T v (pairView a a' x)).prod
                      (leaveKernel RB T v (pairView b b' x))) S) +
                  (2 * (x.nDoubleAB a a' b b' : ℝ≥0∞) +
                  (((events r x).map fun p => ENNReal.ofReal p.2 *
                    U ((x.apply p.1 v).settle) v).sum +
                    ENNReal.ofReal (Λ - rate r x) * U x v)) + ENNReal.ofReal Λ * Sx := by ring
              _ ≤ _ := add_le_add (add_le_add le_rfl h4) le_rfl
    · rw [hK', hH']
      refine hint (fun v => ((moveSum (fun o t => leaveKernel RA T t o) RA (pairView a a' x) v).prod
            (leaveKernel RB T v (pairView b b' x))) S +
          ((leaveKernel RA T v (pairView a a' x)).prod
            (moveSum (fun o t => leaveKernel RB T t o) RB (pairView b b' x) v)) S +
          ENNReal.ofReal (Λ - (pairView a a' x).rate RA - (pairView b b' x).rate RB) *
            ((leaveKernel RA T v (pairView a a' x)).prod (leaveKernel RB T v (pairView b b' x))) S)
        (fun v => ((events r x).map fun p => ENNReal.ofReal p.2 *
          pairsLeaveP r T a a' b b' S ((x.apply p.1 v).settle, v)).sum +
        ENNReal.ofReal (Λ - rate r x) * pairsLeaveP r T a a' b b' S (x, v)) fun v hv => ?_
      have h1 := hsplit v hv (fun y => K y v) fun y hy hys => hSx y v ⟨hy, hys, hv⟩
      have h2 := (hkern v).2
      have h3 := hstep v hv
      calc _ ≤ _ := h2
        _ ≤ ((((events r x).map fun p => ENNReal.ofReal p.2 * H ((x.apply p.1 v).settle) v).sum +
              ENNReal.ofReal (Λ - rate r x) * H x v) +
            (((events r x).map fun p => ENNReal.ofReal p.2 * U ((x.apply p.1 v).settle) v).sum +
              ENNReal.ofReal (Λ - rate r x) * U x v) + ENNReal.ofReal Λ * Sx) +
            2 * x.nDoubleAB a a' b b' := add_le_add h1 le_rfl
        _ ≤ _ := by
            have h4 : 2 * (x.nDoubleAB a a' b b' : ℝ≥0∞) +
                (((events r x).map fun p => ENNReal.ofReal p.2 * U ((x.apply p.1 v).settle) v).sum +
                  ENNReal.ofReal (Λ - rate r x) * U x v) ≤ ENNReal.ofReal Λ * pot v := by
              rw [add_comm]
              exact h3
            calc _ = ((((events r x).map fun p => ENNReal.ofReal p.2 *
                    H ((x.apply p.1 v).settle) v).sum +
                    ENNReal.ofReal (Λ - rate r x) * H x v) +
                  (2 * (x.nDoubleAB a a' b b' : ℝ≥0∞) +
                  (((events r x).map fun p => ENNReal.ofReal p.2 *
                    U ((x.apply p.1 v).settle) v).sum +
                    ENNReal.ofReal (Λ - rate r x) * U x v)) + ENNReal.ofReal Λ * Sx) := by ring
              _ ≤ _ := add_le_add (add_le_add le_rfl h4) le_rfl
  -- the largest excesses vanish
  have hzero : ∀ (F G : State X k → ℝ → ℝ≥0∞), (F = H ∧ G = K) ∨ (F = K ∧ G = H) →
      ∀ x u, C x u → F x u ≤ G x u + U x u := by
    intro F G hFG
    have hF1 : ∀ x u, F x u ≤ 1 := by
      intro x u
      rcases hFG with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact prob_le_one
      · exact prob_le_one
    set Sx := ⨆ (x : State X k) (u : ℝ) (_ : C x u), (F x u - (G x u + U x u)) with hSdef
    have hSx : ∀ x u, C x u → F x u ≤ G x u + U x u + Sx := by
      intro x u h
      rw [add_comm (G x u + U x u)]
      exact tsub_le_iff_right.1 (le_iSup_of_le x (le_iSup_of_le u
        (le_iSup (f := fun (_ : C x u) => F x u - (G x u + U x u)) h)))
    have hSq : Sx ≤ q * Sx := iSup_le fun x => iSup₂_le fun u h =>
      tsub_le_iff_right.2 (by rw [add_comm]; exact bound F G hFG Sx hSx x u h)
    have hStop : Sx ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
      (iSup_le fun x => iSup₂_le fun u _ => tsub_le_self.trans (hF1 x u))
    have h0 := hudson_eq_zero_of_le_mul hStop hq hSq
    intro x u h
    have := hSx x u h
    rwa [h0, add_zero] at this
  exact ⟨hzero H K (Or.inl ⟨rfl, rfl⟩) s t ⟨hs, hset, le_rfl⟩,
    hzero K H (Or.inr ⟨rfl, rfl⟩) s t ⟨hs, hset, le_rfl⟩⟩

/-! ### The eventual forests -/

/-- The number of trees of the four sites. -/
def State.count4 (a a' b b' : Fin k) (s : State X k) : ℕ :=
  (s.forest a).length + (s.forest a').length + (s.forest b).length + (s.forest b').length

/-- The trees of the four sites along the events: their number decreases at rate `C(m, 2)` for
each site with `m` trees. -/
private theorem sum_events_count4 {r : ℕ → ℝ} {s : State X k} (hs : s.Valid) (a a' b b' : Fin k)
    (t : ℝ) :
    ((events r s).map fun p => p.2 * ((((s.apply p.1 t).settle).count4 a a' b b' : ℕ) : ℝ)).sum =
      rate r s * s.count4 a a' b b' - (((s.forest a).length.choose 2 : ℕ) +
        ((s.forest a').length.choose 2 : ℕ) + ((s.forest b).length.choose 2 : ℕ) +
        ((s.forest b').length.choose 2 : ℕ) : ℝ) := by
  have e : ((events r s).map fun p => p.2 *
      ((((s.apply p.1 t).settle).count4 a a' b b' : ℕ) : ℝ)) =
      (events r s).map fun p => p.2 * ((((s.apply p.1 t).settle).forest a).length : ℝ) +
        p.2 * ((((s.apply p.1 t).settle).forest a').length : ℝ) +
        p.2 * ((((s.apply p.1 t).settle).forest b).length : ℝ) +
        p.2 * ((((s.apply p.1 t).settle).forest b').length : ℝ) := by
    refine List.map_congr_left fun p _ => ?_
    simp only [State.count4]
    push_cast
    ring
  rw [e, List.sum_map_add, List.sum_map_add, List.sum_map_add, sum_events_length hs a t,
    sum_events_length hs a' t, sum_events_length hs b t, sum_events_length hs b' t]
  simp only [State.count4]
  push_cast
  ring

/-- **The events that keep the number of trees of the four sites** have total rate at most
`λ - 1` when one of the sites has two trees or more. -/
private theorem sum_events_count4_keep {r : ℕ → ℝ} (hr : ∀ b, 0 ≤ r b) {s : State X k}
    (hs : s.Valid)
    {a a' b b' j : Fin k} (hj : j = a ∨ j = a' ∨ j = b ∨ j = b') (hm : 2 ≤ (s.forest j).length)
        (t : ℝ) :
    ((events r s).map fun p => ENNReal.ofReal p.2 *
        (if ((s.apply p.1 t).settle).count4 a a' b b' = s.count4 a a' b b' then 1 else 0)).sum ≤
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
  have hsb := State.forest_step hs he t b
  have hsb' := State.forest_step hs he t b'
  have hsj := State.forest_step hs he t j
  have la : ((s.apply p.1 t).settle.forest a).length ≤ (s.forest a).length := by
    rcases hsa with h | h <;> omega
  have la' : ((s.apply p.1 t).settle.forest a').length ≤ (s.forest a').length := by
    rcases hsa' with h | h <;> omega
  have lb : ((s.apply p.1 t).settle.forest b).length ≤ (s.forest b).length := by
    rcases hsb with h | h <;> omega
  have lb' : ((s.apply p.1 t).settle.forest b').length ≤ (s.forest b').length := by
    rcases hsb' with h | h <;> omega
  by_cases h1 : ((s.apply p.1 t).settle).count4 a a' b b' = s.count4 a a' b b'
  · rw [ite_eq_left h1]
    by_cases h2 : forestObs (((s.apply p.1 t).settle).forest j) = forestObs (s.forest j)
    · rw [ite_eq_left h2]
    · exfalso
      simp only [State.count4] at h1
      rcases hsj with h3 | h3
      · exact h2 h3.2
      · rcases hj with rfl | rfl | rfl | rfl <;> omega
  · rw [ite_eq_right h1]
    exact bot_le

/-- **The potential in the root population**: `(4 |X| ℓ + 16 |X|³ m) / R`, with `ℓ` the AB lineages
and `m` the trees of the four sites. -/
def rootPot (N : ℕ) (R : ℝ) (ℓ m : ℕ) : ℝ := (4 * (N : ℝ) * ℓ + 16 * (N : ℝ) ^ 3 * m) / R

private theorem rootPot_nonneg (N : ℕ) {R : ℝ} (hR : 0 ≤ R) (ℓ m : ℕ) : 0 ≤ rootPot N R ℓ m :=
  div_nonneg (by positivity) hR

/-- **The potential absorbs the double coalescences**: when one of the four sites has two trees or
more, the first-step sum of the potential, plus twice the double pairs, is at most the total rate
times the potential. -/
private theorem sum_events_rootPot {r : ℕ → ℝ} (hr : ∀ b, 0 ≤ r b) {s : State X k} (hs : s.Valid)
    {a a' b b' : Fin k} (h₁ : a < a') (h₂ : a' < b) (h₃ : b < b')
    (hRN : 2 * (Fintype.card X : ℝ) ≤ gapRate r a' b) (hX : 0 < Fintype.card X)
    {j : Fin k} (hj : j = a ∨ j = a' ∨ j = b ∨ j = b') (hm : 2 ≤ (s.forest j).length) (t : ℝ) :
    ((events r s).map fun p => ENNReal.ofReal p.2 * ENNReal.ofReal
        (rootPot (Fintype.card X) (gapRate r a' b) (((s.apply p.1 t).settle).nAB a a' b b')
          (((s.apply p.1 t).settle).count4 a a' b b'))).sum + 2 * s.nDoubleAB a a' b b' ≤
      ENNReal.ofReal (rate r s) * ENNReal.ofReal
        (rootPot (Fintype.card X) (gapRate r a' b) (s.nAB a a' b b') (s.count4 a a' b b')) := by
  set N := Fintype.card X
  set R := gapRate r a' b
  set ℓ := s.nAB a a' b b'
  set m := s.count4 a a' b b'
  have hN : (0 : ℝ) < N := by exact_mod_cast hX
  have hR : 0 < R := by linarith
  have hev := events_nonneg hr (s := s)
  have hsum := sum_events_nAB hr hs h₁ h₂ h₃ t
  have hcnt := sum_events_count4 (r := r) hs a a' b b' t
  have hd := s.nDoubleAB_le a a' b b'
  have hl := s.nAB_le hs a a' b b'
  have hC : (1 : ℝ) ≤ (((s.forest a).length.choose 2 : ℕ) + ((s.forest a').length.choose 2 : ℕ) +
      ((s.forest b).length.choose 2 : ℕ) + ((s.forest b').length.choose 2 : ℕ) : ℝ) := by
    have h1 : (1 : ℝ) ≤ ((s.forest j).length.choose 2 : ℕ) := by
      exact_mod_cast Nat.choose_pos hm
    have n1 : (0 : ℝ) ≤ ((s.forest a).length.choose 2 : ℕ) := Nat.cast_nonneg _
    have n2 : (0 : ℝ) ≤ ((s.forest a').length.choose 2 : ℕ) := Nat.cast_nonneg _
    have n3 : (0 : ℝ) ≤ ((s.forest b).length.choose 2 : ℕ) := Nat.cast_nonneg _
    have n4 : (0 : ℝ) ≤ ((s.forest b').length.choose 2 : ℕ) := Nat.cast_nonneg _
    rcases hj with rfl | rfl | rfl | rfl <;> linarith
  have e1 : ((events r s).map fun p => ENNReal.ofReal p.2 * ENNReal.ofReal
      (rootPot N R (((s.apply p.1 t).settle).nAB a a' b b')
        (((s.apply p.1 t).settle).count4 a a' b b'))) =
      (events r s).map fun p => ENNReal.ofReal (p.2 * rootPot N R
        (((s.apply p.1 t).settle).nAB a a' b b') (((s.apply p.1 t).settle).count4 a a' b b')) := by
    refine List.map_congr_left fun p hp => ?_
    rw [ENNReal.ofReal_mul (hev p hp)]
  have hnn1 : 0 ≤ ((events r s).map fun p => p.2 * rootPot N R
      (((s.apply p.1 t).settle).nAB a a' b b') (((s.apply p.1 t).settle).count4 a a' b b')).sum :=
    List.sum_nonneg fun x hx => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      exact mul_nonneg (hev p hp) (rootPot_nonneg N hR.le _ _)
  rw [e1, ofReal_list_sum_map _ _ fun p hp => mul_nonneg (hev p hp) (rootPot_nonneg N hR.le _ _),
    show (2 : ℝ≥0∞) * (s.nDoubleAB a a' b b' : ℝ≥0∞) =
      ENNReal.ofReal (2 * s.nDoubleAB a a' b b') by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast]; norm_num,
    ← ENNReal.ofReal_add hnn1 (by positivity), ← ENNReal.ofReal_mul (rate_nonneg_of hr s)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsplit : ((events r s).map fun p => p.2 * rootPot N R
      (((s.apply p.1 t).settle).nAB a a' b b') (((s.apply p.1 t).settle).count4 a a' b b')).sum =
      4 * N / R * ((events r s).map fun p =>
        p.2 * ((((s.apply p.1 t).settle).nAB a a' b b' : ℕ) : ℝ)).sum +
      16 * (N : ℝ) ^ 3 / R * ((events r s).map fun p =>
        p.2 * ((((s.apply p.1 t).settle).count4 a a' b b' : ℕ) : ℝ)).sum := by
    rw [← List.sum_map_mul_left, ← List.sum_map_mul_left, ← List.sum_map_add]
    congr 1
    refine List.map_congr_left fun p _ => ?_
    simp only [rootPot]
    field_simp
  rw [hsplit, hcnt]
  have hd' : (s.nDoubleAB a a' b b' : ℝ) ≤ (ℓ : ℝ) * (2 * N) := by
    have h1 : (s.nDoubleAB a a' b b' : ℝ) ≤ (ℓ : ℝ) ^ 2 := by exact_mod_cast hd
    have h2 : (ℓ : ℝ) ≤ 2 * N := by exact_mod_cast hl
    have h0 : (0 : ℝ) ≤ ℓ := by positivity
    nlinarith
  have key : 4 * N / R * (((events r s).map fun p =>
      p.2 * ((((s.apply p.1 t).settle).nAB a a' b b' : ℕ) : ℝ)).sum + R * ℓ) ≤
      4 * N / R * (rate r s * ℓ + 4 * (N : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_left hsum (by positivity)
  have hRR : 4 * N / R * (R * ℓ) = 4 * N * ℓ := by field_simp
  have e2 : 4 * N / R * (rate r s * ℓ + 4 * (N : ℝ) ^ 2) =
      rate r s * (4 * N * ℓ / R) + 16 * (N : ℝ) ^ 3 / R := by
    field_simp
    ring
  have e3 : rate r s * rootPot N R ℓ m = rate r s * (4 * N * ℓ / R) +
      16 * (N : ℝ) ^ 3 / R * (rate r s * m) := by
    simp only [rootPot]
    field_simp
  have hpos : (0 : ℝ) ≤ 16 * (N : ℝ) ^ 3 / R := by positivity
  rw [e3]
  have e4 : 16 * (N : ℝ) ^ 3 / R * (rate r s * m - (((s.forest a).length.choose 2 : ℕ) +
      ((s.forest a').length.choose 2 : ℕ) + ((s.forest b).length.choose 2 : ℕ) +
      ((s.forest b').length.choose 2 : ℕ) : ℝ)) ≤
      16 * (N : ℝ) ^ 3 / R * (rate r s * m) - 16 * (N : ℝ) ^ 3 / R := by
    nlinarith
  nlinarith [key, hRR, e2, e4]

/-- The probability that the eventual forests of the two pairs are in `S`. -/
def pairsEvP (r : ℕ → ℝ) (top : WithTop ℝ) (a a' b b' : Fin k)
    (S : Set ((ForestObs X × ForestObs X) × (ForestObs X × ForestObs X)))
    (st : State X k × ℝ) : ℝ≥0∞ :=
  popSourceLaw {ω | (evPair r top a a' st ω, evPair r top b b' st ω) ∈ S}

/-- **A finished pair**: when the forests of the two sites of one of the pairs have at most one tree
each, the eventual forests of the two pairs have exactly the law of the product of their kernels. -/
private theorem pairsEvP_eq_of_finished [Nonempty X] {r : ℕ → ℝ} (hr : ∀ b, 0 ≤ r b)
    {a a' b b' : Fin k} (h₁ : a < a') (h₃ : b < b') (top : WithTop ℝ)
    {S : Set ((ForestObs X × ForestObs X) × (ForestObs X × ForestObs X))}
    (hS : MeasurableSet S) {s : State X k} (hs : s.Valid) (hset : s.Settled)
    (hfin : ((s.forest a).length ≤ 1 ∧ (s.forest a').length ≤ 1) ∨
      ((s.forest b).length ≤ 1 ∧ (s.forest b').length ≤ 1)) (t : ℝ) :
    pairsEvP r top a a' b b' S (s, t) =
      ((evKernel (pairRate r a a') top t (pairView a a' s)).prod
        (evKernel (pairRate r b b') top t (pairView b b' s))) S := by
  have hmA : Measurable (evPair r top a a' (s, t)) :=
    (GoodState.const (Ω := ℕ → ℝ × ℝ) (s, t)).measurable_evPair r top a a' measurable_id
  have hmB : Measurable (evPair r top b b' (s, t)) :=
    (GoodState.const (Ω := ℕ → ℝ × ℝ) (s, t)).measurable_evPair r top b b' measurable_id
  rw [← map_evPair hr h₁ top hs hset t, ← map_evPair hr h₃ top hs hset t]
  rcases hfin with hA | hB
  · have e : ∀ ω, evPair r top a a' (s, t) ω = pairObs a a' s := fun ω => by
      simp only [evPair, pairObs, evObs_of_length_le_one r top a (st := (s, t)) hs hA.1,
        evObs_of_length_le_one r top a' (st := (s, t)) hs hA.2]
    have hd : popSourceLaw.map (evPair r top a a' (s, t)) = Measure.dirac (pairObs a a' s) := by
      rw [show evPair r top a a' (s, t) = fun _ => pairObs a a' s from funext e,
        Measure.map_const, measure_univ, one_smul]
    rw [hd, Measure.dirac_prod, Measure.map_apply measurable_prodMk_left hS,
      Measure.map_apply hmB (measurable_prodMk_left hS)]
    simp only [pairsEvP, e]
    rfl
  · have e : ∀ ω, evPair r top b b' (s, t) ω = pairObs b b' s := fun ω => by
      simp only [evPair, pairObs, evObs_of_length_le_one r top b (st := (s, t)) hs hB.1,
        evObs_of_length_le_one r top b' (st := (s, t)) hs hB.2]
    have hd : popSourceLaw.map (evPair r top b b' (s, t)) = Measure.dirac (pairObs b b' s) := by
      rw [show evPair r top b b' (s, t) = fun _ => pairObs b b' s from funext e,
        Measure.map_const, measure_univ, one_smul]
    rw [hd, Measure.prod_dirac, Measure.map_apply measurable_prodMk_right hS,
      Measure.map_apply hmA (measurable_prodMk_right hS)]
    simp only [pairsEvP, e]
    rfl

/-- **Two pairs of sites, eventual forests**: from a valid settled state, when `R ≥ 2 |X|`, the
probability that the eventual forests of the two pairs are in `S` is within the potential
`(4 |X| ℓ + 16 |X|³ m) / R` of its value for the product of their kernels. -/
theorem pairs_ev_close [Nonempty X] {r : ℕ → ℝ} (hr : ∀ b, 0 ≤ r b) {a a' b b' : Fin k}
    (h₁ : a < a') (h₂ : a' < b) (h₃ : b < b')
    (hRN : 2 * (Fintype.card X : ℝ) ≤ gapRate r a' b) (top : WithTop ℝ)
    {S : Set ((ForestObs X × ForestObs X) × (ForestObs X × ForestObs X))}
    (hS : MeasurableSet S) :
    ∀ (M : ℕ) (st : State X k × ℝ), st.1.Valid → st.1.Settled →
      st.1.count4 a a' b b' = M →
      pairsEvP r top a a' b b' S st ≤
        ((evKernel (pairRate r a a') top st.2 (pairView a a' st.1)).prod
          (evKernel (pairRate r b b') top st.2 (pairView b b' st.1))) S +
        ENNReal.ofReal (rootPot (Fintype.card X) (gapRate r a' b) (st.1.nAB a a' b b')
          (st.1.count4 a a' b b')) ∧
      ((evKernel (pairRate r a a') top st.2 (pairView a a' st.1)).prod
          (evKernel (pairRate r b b') top st.2 (pairView b b' st.1))) S ≤
        pairsEvP r top a a' b b' S st +
        ENNReal.ofReal (rootPot (Fintype.card X) (gapRate r a' b) (st.1.nAB a a' b b')
          (st.1.count4 a a' b b')) := by
  obtain ⟨y₀⟩ := ‹Nonempty X›
  set N := Fintype.card X
  set R := gapRate r a' b
  set RA := pairRate r a a'
  set RB := pairRate r b b'
  have hX : 0 < N := Fintype.card_pos
  have hRA : 0 ≤ RA := Finset.sum_nonneg fun c _ => hr c
  have hRB : 0 ≤ RB := Finset.sum_nonneg fun c _ => hr c
  have hGA := isPairKernel_ev (X := X) hRA top
  have hGB := isPairKernel_ev (X := X) hRB top
  set H : State X k × ℝ → ℝ≥0∞ := fun st => pairsEvP r top a a' b b' S st with hH
  set K : State X k × ℝ → ℝ≥0∞ := fun st =>
    ((evKernel RA top st.2 (pairView a a' st.1)).prod (evKernel RB top st.2
        (pairView b b' st.1))) S with hK
  set U : State X k × ℝ → ℝ≥0∞ := fun st => ENNReal.ofReal (rootPot N R (st.1.nAB a a' b b')
    (st.1.count4 a a' b b')) with hU
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ih =>
  intro st hst hsst hM
  by_cases hb : ((st.1.forest a).length ≤ 1 ∧ (st.1.forest a').length ≤ 1) ∨
      ((st.1.forest b).length ≤ 1 ∧ (st.1.forest b').length ≤ 1)
  · have e := pairsEvP_eq_of_finished hr h₁ h₃ top hS hst hsst hb st.2
    exact ⟨e.le.trans le_self_add, e.ge.trans le_self_add⟩
  set Cls : State X k × ℝ → Prop := fun st' =>
    st'.1.Valid ∧ st'.1.Settled ∧ st'.1.count4 a a' b b' = M with hCls
  set Λ : ℝ := max ((((k * N).choose 2 : ℕ) : ℝ) + (k * N : ℕ) *
      ((List.range k).map r).sum) 1 with hΛdef
  have hΛ : 0 < Λ := lt_of_lt_of_le one_pos (le_max_right _ _)
  set q : ℝ≥0∞ := ENNReal.ofReal (1 - 1 / Λ) with hqdef
  have hq : q < 1 := by
    rw [hqdef, ENNReal.ofReal_lt_one]
    have := one_div_pos.2 hΛ
    linarith
  -- the one-step bound, in both directions
  have bound : ∀ (F G : State X k × ℝ → ℝ≥0∞), (F = H ∧ G = K) ∨ (F = K ∧ G = H) →
      ∀ Sx : ℝ≥0∞, (∀ st', Cls st' → F st' ≤ G st' + U st' + Sx) →
      ∀ st', Cls st' → F st' ≤ G st' + U st' + q * Sx := by
    intro F G hFG Sx hSx st' hst'
    obtain ⟨hv, hvs, hlen⟩ := hst'
    by_cases hb' : ((st'.1.forest a).length ≤ 1 ∧ (st'.1.forest a').length ≤ 1) ∨
        ((st'.1.forest b).length ≤ 1 ∧ (st'.1.forest b').length ≤ 1)
    · have e := pairsEvP_eq_of_finished hr h₁ h₃ top hS hv hvs hb' st'.2
      have hFG' : F st' = G st' := by
        rcases hFG with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact e
        · exact e.symm
      rw [hFG', add_assoc]
      exact le_self_add
    -- a site of `A` with two trees or more
    obtain ⟨j, hj, hjm⟩ : ∃ j, (j = a ∨ j = a' ∨ j = b ∨ j = b') ∧ 2 ≤ (st'.1.forest j).length := by
      rw [not_or, not_and_or, not_and_or, not_le, not_le] at hb'
      rcases hb'.1 with h | h
      · exact ⟨a, Or.inl rfl, by omega⟩
      · exact ⟨a', Or.inr (Or.inl rfl), by omega⟩
    have hf : st'.1.found j = none := by
      rcases h : st'.1.found j with _ | T
      · rfl
      · have := State.length_forest_of_found hv h
        rw [this] at hjm
        simp at hjm
    set lam := rate r st'.1 with hlam
    have hl1 : (1 : ℝ) ≤ lam := by
      have h1 : (1 : ℝ) ≤ ((st'.1.forest j).length.choose 2 : ℕ) := by
        exact_mod_cast Nat.choose_pos hjm
      have h2 : (((st'.1.forest j).length.choose 2 : ℕ) : ℝ) ≤
          ((st'.1.lins.length.choose 2 : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_le_choose 2 (State.length_forest_le hf)
      linarith [choose_le_rate hr st'.1]
    have hl0 : 0 < lam := by linarith
    have hlΛ : lam ≤ Λ := (rate_le hr hv).trans (le_max_left _ _)
    have hc := rates_le_rate hr hv hvs h₁ h₂ h₃ hRN
    -- the two first steps
    have HH : H st' = ∫⁻ w, (if ((st'.2 + w : ℝ) : WithTop ℝ) < top then
        ((events r st'.1).map fun p => ENNReal.ofReal p.2 *
          H ((st'.1.apply p.1 (st'.2 + w)).settle, st'.2 + w)).sum / ENNReal.ofReal lam
        else S.indicator 1 (pairObs a a' st'.1, pairObs b b' st'.1)) ∂expMeasure lam := by
      refine popSourceLaw_firstStep hr top
        (fun st ω => (evPair r top a a' st ω, evPair r top b b' st ω))
        (pairObs a a' st'.1, pairObs b b' st'.1) hl0
        (fun st'' ω h => by
          simp only [evPair_of_stepPop r top a a' hv h, evPair_of_stepPop r top b b' hv h])
              (fun ω h => ?_)
        (((GoodState.const st').measurable_evPair r top a a' measurable_id).prodMk
          ((GoodState.const st').measurable_evPair r top b b' measurable_id)) (fun e => ?_) hS
      · simp only [evPair, evObs_of_stepPop_none r top a h, evObs_of_stepPop_none r top a' h,
          evObs_of_stepPop_none r top b h, evObs_of_stepPop_none r top b' h]
        rfl
      · have hG := (GoodState.const (Ω := ℝ × (ℕ → ℝ × ℝ)) st').applySettle y₀ e
          (τ := fun q => st'.2 + q.1) (measurable_const.add measurable_fst)
        exact (hG.measurable_evPair r top a a' measurable_snd).prodMk
          (hG.measurable_evPair r top b b' measurable_snd)
    have KK := pairKernel_prod_eq_lintegral hGA hGB hRA hRB
      (State.realizable_pairView hv hvs a a')
          (State.realizable_pairView hv hvs b b') hl0 hc hS st'.2
    have KK' : K st' = _ := KK
    -- the events, termwise
    set nxt : Event × ℝ → ℝ → State X k × ℝ := fun p w =>
      ((st'.1.apply p.1 (st'.2 + w)).settle, st'.2 + w) with hnxt
    set D : Event × ℝ → ℝ → ℝ≥0∞ := fun p w =>
      if (nxt p w).1.count4 a a' b b' = M then 1 else 0
    have hterm : ∀ p ∈ events r st'.1, ∀ w,
        F (nxt p w) ≤ G (nxt p w) + U (nxt p w) + D p w * Sx := by
      intro p hp w
      have he : st'.1.IsEvent p.1 := isEvent_of_mem_events (List.mem_map_of_mem hp)
      have hv' : (nxt p w).1.Valid := hv.apply_settle he _
      have hvs' : (nxt p w).1.Settled := State.settled_settle _
      by_cases hMeq : (nxt p w).1.count4 a a' b b' = M
      · simp only [D, hMeq, ite_true, one_mul]
        exact hSx _ ⟨hv', hvs', hMeq⟩
      · simp only [D, hMeq, ite_false, zero_mul, add_zero]
        have hsa := State.forest_step hv he (st'.2 + w) a
        have hsa' := State.forest_step hv he (st'.2 + w) a'
        have hsb := State.forest_step hv he (st'.2 + w) b
        have hsb' := State.forest_step hv he (st'.2 + w) b'
        have hlt : (nxt p w).1.count4 a a' b b' < M := by
          simp only [nxt, State.count4] at hMeq hlen ⊢
          rcases hsa with h1 | h1 <;> rcases hsa' with h2 | h2 <;> rcases hsb with h3 | h3 <;>
            rcases hsb' with h4 | h4 <;> omega
        have h := ih _ hlt (nxt p w) hv' hvs' rfl
        rcases hFG with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h.1
        · exact h.2
    have hD : ∀ w, ((events r st'.1).map fun p => ENNReal.ofReal p.2 * D p w).sum ≤
        ENNReal.ofReal (lam - 1) := by
      intro w
      have hk := sum_events_count4_keep hr hv hj hjm (st'.2 + w)
      rw [hlen] at hk
      exact hk
    have hpot := fun w => sum_events_rootPot hr hv h₁ h₂ h₃ hRN hX hj hjm (st'.2 + w)
    have hkern := fun w => sum_events_kernels hr hv hvs h₁ h₂ h₃ hGA hGB hS (st'.2 + w)
        (le_refl lam) hc
    -- the sums of the termwise bounds
    have hsplit : ∀ w, ((events r st'.1).map fun p => ENNReal.ofReal p.2 * F (nxt p w)).sum ≤
        ((events r st'.1).map fun p => ENNReal.ofReal p.2 * G (nxt p w)).sum +
          ((events r st'.1).map fun p => ENNReal.ofReal p.2 * U (nxt p w)).sum +
          ((events r st'.1).map fun p => ENNReal.ofReal p.2 * D p w).sum * Sx := by
      intro w
      rw [← List.sum_map_mul_right, ← List.sum_map_add, ← List.sum_map_add]
      refine List.sum_le_sum fun p hp => ?_
      rw [mul_assoc, ← mul_add, ← mul_add]
      exact mul_le_mul' le_rfl (hterm p hp w)
    have hzero0 : ENNReal.ofReal (lam - lam) = 0 := by simp
    rcases hFG with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [HH, KK']
      refine hudson_step_le hl0 hlΛ top st'.2 _ _ _ _ _ fun w => ?_
      have h1 := hsplit w
      have h2 := (hkern w).1
      have h3 := hpot w
      have h4 := hD w
      rw [hzero0, zero_mul, add_zero] at h2
      calc _ ≤ _ := h1
        _ ≤ _ := add_le_add (add_le_add h2 le_rfl) (mul_le_mul' h4 le_rfl)
        _ = _ := by ring
        _ ≤ _ := add_le_add (add_le_add le_rfl h3) le_rfl
    · rw [HH, KK']
      refine hudson_step_le hl0 hlΛ top st'.2 _ _ _ _ _ fun w => ?_
      have h1 := hsplit w
      have h2 := (hkern w).2
      have h3 := hpot w
      have h4 := hD w
      rw [hzero0, zero_mul, add_zero] at h2
      calc _ ≤ _ := h2
        _ ≤ _ := add_le_add h1 le_rfl
        _ ≤ _ := add_le_add (add_le_add le_rfl (mul_le_mul' h4 le_rfl)) le_rfl
        _ = _ := by ring
        _ ≤ _ := add_le_add (add_le_add le_rfl h3) le_rfl
  -- the largest excesses vanish
  have hzero : ∀ (F G : State X k × ℝ → ℝ≥0∞), (F = H ∧ G = K) ∨ (F = K ∧ G = H) →
      ∀ st', Cls st' → F st' ≤ G st' + U st' := by
    intro F G hFG
    have hF1 : ∀ st', F st' ≤ 1 := by
      intro st'
      rcases hFG with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact prob_le_one
      · exact prob_le_one
    set Sx := ⨆ (st' : State X k × ℝ) (_ : Cls st'), (F st' - (G st' + U st')) with hSdef
    have hSx : ∀ st', Cls st' → F st' ≤ G st' + U st' + Sx := by
      intro st' h
      rw [add_comm (G st' + U st')]
      exact tsub_le_iff_right.1 (le_iSup₂ (f := fun st' (_ : Cls st') =>
        F st' - (G st' + U st')) st' h)
    have hSq : Sx ≤ q * Sx := iSup₂_le fun st' h =>
      tsub_le_iff_right.2 (by rw [add_comm]; exact bound F G hFG Sx hSx st' h)
    have hStop : Sx ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
      (iSup₂_le fun st' _ => tsub_le_self.trans (hF1 st'))
    have h0 := hudson_eq_zero_of_le_mul hStop hq hSq
    intro st' h
    have := hSx st' h
    rwa [h0, add_zero] at this
  exact ⟨hzero H K (Or.inl ⟨rfl, rfl⟩) st ⟨hst, hsst, hM⟩,
    hzero K H (Or.inr ⟨rfl, rfl⟩) st ⟨hst, hsst, hM⟩⟩

end Caster.Hudson
