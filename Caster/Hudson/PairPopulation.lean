module

public import Caster.Hudson.PairSteps
public import Caster.Hudson.Close

/-!
# The forests of two sites leaving a population

In a population of the coalescent with recombination, when `R = ∑_{i ≤ b < j} r b ≥ |X|`, the
eventual forests of two sites `i < j` have a joint law within `U / R` of the product of the laws of
two independent Kingman coalescents on their forests (`pair_close`), where
`U = 2|X| ℓ + 2|X|³ (mᵢ + mⱼ)`, with `ℓ` the number of lineages carrying both sites and `mᵢ`, `mⱼ`
the numbers of trees of the two sites. On a valid state `U ≤ 2|X|² + 4|X|⁴`: the two laws are
within `(2|X|² + 4|X|⁴) / R` on every measurable set (`tvClose_evPair`), and so are the forests of
the two sites in the state leaving a population of finite length (`tvClose_outPair`).

## Proof

Both laws have a first-step equation against the total rate of the state
(`popSourceLaw_firstStep`, `kLaw_prod_eq_lintegral`), and the two first steps differ only on the
coalescences of two lineages carrying both sites (`sum_events_pair`), of total rate at most `ℓ²`.
The potential `U / R` absorbs that difference (`sum_events_potential`): each linked lineage
separates its two sites at rate `R` (`sum_events_linked`), and the coalescences that link two sites
again happen at a rate at most `|X|²` while the trees of the sites coalesce
(`sum_events_length`). Once a site has a single tree, the two forests evolve as independent
coalescents (`pair_eq_of_length_le_one`). The largest excess of one law over the other plus the
potential, over the valid states with given numbers of trees, is then at most `1 - 1 / Λ` times
itself, `Λ` a bound on the total rate (`rate_le`), hence zero.
-/

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

open Finset MeasureTheory ProbabilityTheory Phylogenetics Wastral
open scoped ENNReal

namespace Caster.Hudson

variable {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}

/-! ### The first step of a functional of the run -/

/-- **The first step of a functional of the run**: when a functional `Φ` of the run follows the
first step (`hshift`) and is `φ₀` when the lineages leave at once, its law is an integral against
the first event. -/
theorem popSourceLaw_firstStep {r : ℕ → ℝ} (hr : ∀ b, 0 ≤ r b) (top : WithTop ℝ) {β : Type*}
    [MeasurableSpace β] (Φ : State X k × ℝ → (ℕ → ℝ × ℝ) → β) (φ₀ : β)
    {st : State X k × ℝ} (hpos : 0 < rate r st.1)
    (hshift : ∀ st' ω, stepPop r top (ω 0) st = some st' → Φ st ω = Φ st' fun m => ω (m + 1))
    (hnone : ∀ ω, stepPop r top (ω 0) st = none → Φ st ω = φ₀) (hm : Measurable (Φ st))
    (hmn : ∀ e, Measurable fun q : ℝ × (ℕ → ℝ × ℝ) =>
      Φ ((st.1.apply e (st.2 + q.1)).settle, st.2 + q.1) q.2)
    {B : Set β} (hB : MeasurableSet B) :
    popSourceLaw {ω | Φ st ω ∈ B} = ∫⁻ w, (if ((st.2 + w : ℝ) : WithTop ℝ) < top then
        ((events r st.1).map fun p => ENNReal.ofReal p.2 *
          popSourceLaw {ω | Φ ((st.1.apply p.1 (st.2 + w)).settle, st.2 + w) ω ∈ B}).sum /
          ENNReal.ofReal (rate r st.1)
      else B.indicator 1 φ₀) ∂expMeasure (rate r st.1) := by
  set lam := rate r st.1 with hlam
  set H : State X k × ℝ → ℝ≥0∞ := fun st' => popSourceLaw {ω | Φ st' ω ∈ B}
  have hS : MeasurableSet {ω | Φ st ω ∈ B} := hm hB
  have hnext : ∀ e, Measurable fun w => H ((st.1.apply e (st.2 + w)).settle, st.2 + w) :=
    fun e => measurable_measure_prodMk_left ((hmn e) hB)
  rw [popSourceLaw_eq_lintegral hS]
  let Ψ : Option (State X k × ℝ) → ℝ≥0∞ := fun o => match o with
    | some st' => H st'
    | none => B.indicator 1 φ₀
  have hΨ : ∀ p, popSourceLaw {ω | consSeq p ω ∈ {ω | Φ st ω ∈ B}} =
      Ψ (stepPop r top p st) := by
    intro p
    rcases h : stepPop r top p st with _ | st'
    · have e : ∀ ω, Φ st (consSeq p ω) = φ₀ := fun ω => hnone (consSeq p ω) h
      simp only [Set.mem_ofPred_eq, e, Ψ]
      by_cases hB' : φ₀ ∈ B
      · simp [hB']
      · simp [hB']
    · have e : ∀ ω, Φ st (consSeq p ω) = Φ st' ω := fun ω => hshift st' (consSeq p ω) h
      simp only [Set.mem_ofPred_eq, e, Ψ, H]
  have hmeasΨ : Measurable fun p => Ψ (stepPop r top p st) := by
    have := measurable_measure_prodMk_left (ν := popSourceLaw) (measurable_consSeq hS)
    simp_rw [← hΨ]
    exact this
  simp_rw [hΨ]
  rw [sourceLaw, lintegral_prod _ hmeasΨ.aemeasurable]
  have hevs := events_nonneg hr (s := st.1)
  have hinner : ∀ E : ℝ, ∫⁻ u, Ψ (stepPop r top (E, u) st) ∂uniform01 =
      (fun w => if ((st.2 + w : ℝ) : WithTop ℝ) < top then
        ((events r st.1).map fun p => ENNReal.ofReal p.2 *
          H ((st.1.apply p.1 (st.2 + w)).settle, st.2 + w)).sum / ENNReal.ofReal lam
      else B.indicator 1 φ₀) (E / lam) := by
    intro E
    simp only [stepPop]
    by_cases hc : ((st.2 + E / lam : ℝ) : WithTop ℝ) < top
    · simp only [← hlam, hpos, hc, and_self, ite_true]
      have := lintegral_uniform01_pickEvent (events r st.1) hevs hpos
        (fun o => Ψ (o.map fun e => ((st.1.apply e (st.2 + E / lam)).settle, st.2 + E / lam)))
      rw [show ((events r st.1).map Prod.snd).sum = lam from rfl] at this
      rw [this]
      rfl
    · simp only [← hlam, hc, and_false, ite_false, Ψ]
      rw [lintegral_const, measure_univ, mul_one]
  simp_rw [hinner]
  have hF : Measurable fun w => if ((st.2 + w : ℝ) : WithTop ℝ) < top then
      ((events r st.1).map fun p => ENNReal.ofReal p.2 *
        H ((st.1.apply p.1 (st.2 + w)).settle, st.2 + w)).sum / ENNReal.ofReal lam
      else B.indicator 1 φ₀ := by
    refine Measurable.ite (Measurable.measurableSet_coe_lt (measurable_const_add _) top) ?_
      measurable_const
    refine Measurable.div_const (hudson_measurable_list_sum _ _ fun p _ => ?_) _
    exact (hnext p.1).const_mul _
  have := lintegral_map (μ := expMeasure 1) hF (by fun_prop : Measurable fun E : ℝ => E / lam)
  rw [map_expMeasure_one_div hpos] at this
  exact this.symm

/-! ### The eventual forests of two sites -/

/-- The eventual forests of the sites `i` and `j` in a population. -/
def evPair (r : ℕ → ℝ) (top : WithTop ℝ) (i j : Fin k) (st : State X k × ℝ)
    (ω : ℕ → ℝ × ℝ) : ForestObs X × ForestObs X :=
  (evObs r top i st ω, evObs r top j st ω)

theorem GoodState.measurable_evPair [Nonempty X] {Ω : Type*} [MeasurableSpace Ω]
    {S : Ω → State X k × ℝ} (hS : GoodState S) (r : ℕ → ℝ) (top : WithTop ℝ) (i j : Fin k)
    {W : Ω → ℕ → ℝ × ℝ} (hW : Measurable W) :
    Measurable fun ω => evPair r top i j (S ω) (W ω) :=
  (hS.measurable_evObs r top i hW).prodMk (hS.measurable_evObs r top j hW)

/-- After a first step, the eventual forests are those of the rest of the run. -/
theorem evPair_of_stepPop (r : ℕ → ℝ) (top : WithTop ℝ) (i j : Fin k)
    {st st' : State X k × ℝ}
    (hst : st.1.Valid) {ω : ℕ → ℝ × ℝ} (h : stepPop r top (ω 0) st = some st') :
    evPair r top i j st ω = evPair r top i j st' fun m => ω (m + 1) := by
  simp only [evPair, evObs_of_stepPop r top i hst h, evObs_of_stepPop r top j hst h]

/-- **Once a site has a single tree, the two forests are independent**: the eventual forests have
the law of two independent Kingman coalescents. -/
theorem pair_eq_of_length_le_one [Nonempty X] {r : ℕ → ℝ} (hr : ∀ b, 0 ≤ r b)
    (top : WithTop ℝ) (i j : Fin k) {st : State X k × ℝ} (hst : st.1.Valid)
    (h1 : (st.1.forest i).length ≤ 1 ∨ (st.1.forest j).length ≤ 1)
    {S : Set (ForestObs X × ForestObs X)} (hS : MeasurableSet S) :
    popSourceLaw {ω | evPair r top i j st ω ∈ S} =
      ((kLaw (Fintype.card X) st.2 top (forestObs (st.1.forest i))).prod
        (kLaw (Fintype.card X) st.2 top (forestObs (st.1.forest j)))) S := by
  have hN : ∀ i' : Fin k, (st.1.forest i').length ≤ Fintype.card X + 1 :=
    fun i' => (hst.forest i').length_le.trans (Nat.le_succ _)
  rcases h1 with h1 | h1
  · have e : {ω | evPair r top i j st ω ∈ S} =
        {ω | evObs r top j st ω ∈ Prod.mk (forestObs (st.1.forest i)) ⁻¹' S} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, evPair,
        evObs_of_length_le_one r top i hst h1 ω]
    rw [e, law_evObs hr top j (measurable_prodMk_left hS) _ st hst rfl,
      kLaw_of_length_le_one (hst.forest i) (hN i) h1, Measure.dirac_prod,
      Measure.map_apply measurable_prodMk_left hS]
  · have e : {ω | evPair r top i j st ω ∈ S} =
        {ω | evObs r top i st ω ∈ (fun x => (x, forestObs (st.1.forest j))) ⁻¹' S} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, evPair,
        evObs_of_length_le_one r top j hst h1 ω]
    rw [e, law_evObs hr top i (measurable_prodMk_right hS) _ st hst rfl,
      kLaw_of_length_le_one (hst.forest j) (hN j) h1, Measure.prod_dirac,
      Measure.map_apply measurable_prodMk_right hS]

/-! ### The potential -/

/-- **The potential** `(2|X| ℓ + 2|X|³ (mᵢ + mⱼ)) / R` of a state: `ℓ` its lineages carrying both
sites, `mᵢ` and `mⱼ` the numbers of trees of the two sites, `R` the rate between the sites. -/
def pairPot (r : ℕ → ℝ) (i j : Fin k) (s : State X k) : ℝ :=
  (2 * Fintype.card X * s.nLinked i j +
    2 * (Fintype.card X : ℝ) ^ 3 * ((s.forest i).length + (s.forest j).length)) / pairRate r i j

/-- The potential is at most `(2|X|² + 4|X|⁴) / R` on a valid state. -/
private theorem pairPot_le {r : ℕ → ℝ} (hr : ∀ b, 0 ≤ r b) {s : State X k} (hs : s.Valid)
    (i j : Fin k) :
    pairPot r i j s ≤ (2 * (Fintype.card X : ℝ) ^ 2 + 4 * (Fintype.card X : ℝ) ^ 4) /
      pairRate r i j := by
  refine div_le_div_of_nonneg_right ?_ (Finset.sum_nonneg fun b _ => hr b)
  have hl : (s.nLinked i j : ℝ) ≤ Fintype.card X := by exact_mod_cast s.nLinked_le hs i j
  have hi : ((s.forest i).length : ℝ) ≤ Fintype.card X := by exact_mod_cast (hs.forest i).length_le
  have hj : ((s.forest j).length : ℝ) ≤ Fintype.card X := by exact_mod_cast (hs.forest j).length_le
  have h0 : (0 : ℝ) ≤ Fintype.card X := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ 2 * Fintype.card X),
    mul_le_mul_of_nonneg_left (add_le_add hi hj)
      (by positivity : (0 : ℝ) ≤ 2 * (Fintype.card X : ℝ) ^ 3)]

private theorem hudson_ofReal_sum_map {α : Type*} (l : List α) (g : α → ℝ) (hg : ∀ a ∈ l, 0 ≤ g a) :
    (l.map fun a => ENNReal.ofReal (g a)).sum = ENNReal.ofReal (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h0 := hg a List.mem_cons_self
    have hl : ∀ b ∈ l, 0 ≤ g b := fun b hb => hg b (List.mem_cons_of_mem _ hb)
    rw [List.map_cons, List.sum_cons, ih hl, List.map_cons, List.sum_cons,
      ENNReal.ofReal_add h0 (List.sum_nonneg fun x hx => by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
        exact hl b hb)]

/-- **The potential absorbs the double coalescences**: over the events of a state where the site
`i` has at least two trees, the potential after the event, weighted by the rates, plus twice the
double pairs, is at most the total rate times the potential. -/
theorem sum_events_potential {r : ℕ → ℝ} (hr : ∀ b, 0 ≤ r b) {s : State X k} (hs : s.Valid)
    {i j : Fin k} (hij : i < j) (hmi : 2 ≤ (s.forest i).length)
    (hR : (Fintype.card X : ℝ) ≤ pairRate r i j) (t : ℝ) :
    ((events r s).map fun p => ENNReal.ofReal p.2 *
        ENNReal.ofReal (pairPot r i j ((s.apply p.1 t).settle))).sum + 2 * s.nDouble i j ≤
      ENNReal.ofReal (rate r s) * ENNReal.ofReal (pairPot r i j s) := by
  set R := pairRate r i j
  set c := (Fintype.card X : ℝ)
  have hc1 : (1 : ℝ) ≤ c := by
    have : 2 ≤ Fintype.card X := hmi.trans (hs.forest i).length_le
    show (1 : ℝ) ≤ (Fintype.card X : ℝ)
    exact_mod_cast (by omega : 1 ≤ Fintype.card X)
  have hR0 : 0 < R := lt_of_lt_of_le (by linarith) hR
  set V : State X k → ℝ := fun s' => 2 * c * s'.nLinked i j +
    2 * c ^ 3 * ((s'.forest i).length + (s'.forest j).length)
  have hpot : ∀ s', pairPot r i j s' = V s' / R := fun s' => rfl
  set nxt : Event × ℝ → State X k := fun p => (s.apply p.1 t).settle
  have hevs := events_nonneg hr (s := s)
  -- the sums over the events
  have hl := sum_events_linked hr hs hij t
  have hli := sum_events_length (r := r) hs i t
  have hlj := sum_events_length (r := r) hs j t
  have hsum : ((events r s).map fun p => p.2 * V (nxt p)).sum =
      2 * c * ((events r s).map fun p => p.2 * ((nxt p).nLinked i j : ℝ)).sum +
        2 * c ^ 3 * (((events r s).map fun p => p.2 * (((nxt p).forest i).length : ℝ)).sum +
          ((events r s).map fun p => p.2 * (((nxt p).forest j).length : ℝ)).sum) := by
    rw [← List.sum_map_add, ← List.sum_map_mul_left, ← List.sum_map_mul_left,
      ← List.sum_map_add]
    refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
    simp only [V]
    ring
  have hci : (1 : ℝ) ≤ ((s.forest i).length.choose 2 : ℕ) := by
    exact_mod_cast Nat.choose_pos hmi
  have hcj : (0 : ℝ) ≤ ((s.forest j).length.choose 2 : ℕ) := by positivity
  have hℓ : (s.nLinked i j : ℝ) ≤ c := by
    show (s.nLinked i j : ℝ) ≤ (Fintype.card X : ℝ)
    exact_mod_cast s.nLinked_le hs i j
  have hd : (s.nDouble i j : ℝ) ≤ c * s.nLinked i j := by
    have h1 : (s.nDouble i j : ℝ) ≤ (s.nLinked i j : ℝ) ^ 2 := by exact_mod_cast s.nDouble_le i j
    have h2 : (0 : ℝ) ≤ s.nLinked i j := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hℓ h2]
  have hlin := hl
  simp only [nxt] at hsum
  have hreal : ((events r s).map fun p => p.2 * V (nxt p)).sum + 2 * R * s.nDouble i j ≤
      rate r s * V s := by
    rw [hsum, hli, hlj]
    simp only [V]
    have hc0 : (0 : ℝ) ≤ c := by linarith
    have h1 := mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ 2 * c)
    have h2 := mul_le_mul_of_nonneg_left hd (by linarith : (0 : ℝ) ≤ 2 * R)
    have h3 := mul_le_mul_of_nonneg_left hci (by positivity : (0 : ℝ) ≤ 2 * c ^ 3)
    have h4 := mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * c ^ 3) hcj
    have h5 : (Fintype.card X : ℝ) = c := rfl
    rw [h5] at h1
    nlinarith [h1, h2, h3, h4]
  -- back to `ℝ≥0∞`
  have hV0 : ∀ s', 0 ≤ V s' := fun s' => by simp only [V]; positivity
  have hA0 : 0 ≤ ((events r s).map fun p => p.2 * V (nxt p)).sum :=
    List.sum_nonneg fun x hx => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      exact mul_nonneg (hevs p hp) (hV0 _)
  have hprod : ((events r s).map fun p => ENNReal.ofReal p.2 *
      ENNReal.ofReal (pairPot r i j ((s.apply p.1 t).settle))).sum =
      ENNReal.ofReal (((events r s).map fun p => p.2 * V (nxt p)).sum / R) := by
    have e : ((events r s).map fun p => ENNReal.ofReal p.2 *
        ENNReal.ofReal (pairPot r i j ((s.apply p.1 t).settle))) =
        (events r s).map fun p => ENNReal.ofReal (p.2 * V (nxt p) * R⁻¹) := by
      refine List.map_congr_left fun p hp => ?_
      rw [← ENNReal.ofReal_mul (hevs p hp), hpot, div_eq_mul_inv, mul_assoc]
    rw [e, hudson_ofReal_sum_map _ _ fun p hp => by
      have := hevs p hp
      have := hV0 (nxt p)
      positivity, List.sum_map_mul_right, div_eq_mul_inv]
  rw [hprod, hpot, ← ENNReal.ofReal_mul (by rw [rate_eq_add]; linarith [recomb_sum_nonneg hr s])]
  have h2d : (2 : ℝ≥0∞) * (s.nDouble i j : ℝ≥0∞) = ENNReal.ofReal (2 * s.nDouble i j) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
  rw [h2d, ← ENNReal.ofReal_add (div_nonneg hA0 hR0.le) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_add' _ _ _ hR0.ne', mul_div_assoc', div_le_div_iff_of_pos_right hR0]
  linarith

/-! ### The contraction -/

/-- The first-step integral of a numerator at most another numerator, plus the potential and a
fraction `1 - 1 / λ` of a remainder. -/
theorem hudson_step_le {lam Λ : ℝ} (hlam : 0 < lam) (hΛ : lam ≤ Λ) (top : WithTop ℝ) (t : ℝ)
    (a : ℝ≥0∞) (NF NG : ℝ → ℝ≥0∞) (U S : ℝ≥0∞)
    (h : ∀ w, NF w ≤ NG w + ENNReal.ofReal lam * U + ENNReal.ofReal (lam - 1) * S) :
    ∫⁻ w, (if ((t + w : ℝ) : WithTop ℝ) < top then NF w / ENNReal.ofReal lam else a)
        ∂expMeasure lam ≤
      ∫⁻ w, (if ((t + w : ℝ) : WithTop ℝ) < top then NG w / ENNReal.ofReal lam else a)
        ∂expMeasure lam + U + ENNReal.ofReal (1 - 1 / Λ) * S := by
  have := isProbabilityMeasure_expMeasure hlam
  have hl0 : ENNReal.ofReal lam ≠ 0 := by simpa using hlam
  have hfrac : ENNReal.ofReal (lam - 1) / ENNReal.ofReal lam ≤ ENNReal.ofReal (1 - 1 / Λ) := by
    rw [← ENNReal.ofReal_div_of_pos hlam]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [sub_div, div_self hlam.ne']
    have : 1 / Λ ≤ 1 / lam := one_div_le_one_div_of_le hlam hΛ
    linarith
  calc _ ≤ ∫⁻ w, ((if ((t + w : ℝ) : WithTop ℝ) < top then NG w / ENNReal.ofReal lam else a) +
        (U + ENNReal.ofReal (1 - 1 / Λ) * S)) ∂expMeasure lam := by
        refine lintegral_mono fun w => ?_
        split_ifs
        · calc NF w / ENNReal.ofReal lam
              ≤ (NG w + ENNReal.ofReal lam * U + ENNReal.ofReal (lam - 1) * S) /
                ENNReal.ofReal lam := ENNReal.div_le_div_right (h w) _
            _ = NG w / ENNReal.ofReal lam + U +
                ENNReal.ofReal (lam - 1) / ENNReal.ofReal lam * S := by
              rw [ENNReal.add_div, ENNReal.add_div, mul_comm (ENNReal.ofReal lam),
                ENNReal.mul_div_cancel_right hl0 ENNReal.ofReal_ne_top, ENNReal.mul_div_right_comm]
            _ ≤ _ := by
              rw [add_assoc]
              exact add_le_add le_rfl (add_le_add le_rfl (mul_le_mul' hfrac le_rfl))
        · exact le_self_add
    _ = _ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
          add_assoc]

/-- **The eventual forests of two sites in a population are close to independent**: from a valid
state, their joint law is within the potential `pairPot` of the product of the laws of two
independent Kingman coalescents on the forests of the two sites, on every measurable set, when
`R ≥ |X|`. -/
theorem pair_close [Nonempty X] {r : ℕ → ℝ} (hr : ∀ b, 0 ≤ r b) (top : WithTop ℝ) {i j : Fin k}
    (hij : i < j) (hR : (Fintype.card X : ℝ) ≤ pairRate r i j)
    {S : Set (ForestObs X × ForestObs X)} (hS : MeasurableSet S) :
    ∀ (M : ℕ) (st : State X k × ℝ), st.1.Valid →
      (st.1.forest i).length + (st.1.forest j).length = M →
      popSourceLaw {ω | evPair r top i j st ω ∈ S} ≤
          ((kLaw (Fintype.card X) st.2 top (forestObs (st.1.forest i))).prod
            (kLaw (Fintype.card X) st.2 top (forestObs (st.1.forest j)))) S +
            ENNReal.ofReal (pairPot r i j st.1) ∧
        ((kLaw (Fintype.card X) st.2 top (forestObs (st.1.forest i))).prod
            (kLaw (Fintype.card X) st.2 top (forestObs (st.1.forest j)))) S ≤
          popSourceLaw {ω | evPair r top i j st ω ∈ S} + ENNReal.ofReal (pairPot r i j st.1) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  set N := Fintype.card X with hN
  set H : State X k × ℝ → ℝ≥0∞ := fun st => popSourceLaw {ω | evPair r top i j st ω ∈ S}
    with hH
  set K : State X k × ℝ → ℝ≥0∞ := fun st =>
    ((kLaw N st.2 top (forestObs (st.1.forest i))).prod
      (kLaw N st.2 top (forestObs (st.1.forest j)))) S with hK
  set U : State X k × ℝ → ℝ≥0∞ := fun st => ENNReal.ofReal (pairPot r i j st.1) with hU
  have hlenN : ∀ (st : State X k × ℝ) (i' : Fin k), st.1.Valid →
      (st.1.forest i').length ≤ N + 1 :=
    fun st i' h => (h.forest i').length_le.trans (Nat.le_succ _)
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ih =>
  intro st hst hM
  by_cases hb : (st.1.forest i).length ≤ 1 ∨ (st.1.forest j).length ≤ 1
  · have e := pair_eq_of_length_le_one hr top i j hst hb hS
    exact ⟨e.le.trans le_self_add, e.ge.trans le_self_add⟩
  push Not at hb
  set Cls : State X k × ℝ → Prop := fun st' =>
    st'.1.Valid ∧ (st'.1.forest i).length + (st'.1.forest j).length = M with hCls
  set Λ : ℝ := max ((((k * N).choose 2 : ℕ) : ℝ) + (k * N : ℕ) * ((List.range k).map r).sum) 1
    with hΛdef
  have hΛ : 0 < Λ := lt_of_lt_of_le one_pos (le_max_right _ _)
  set q : ℝ≥0∞ := ENNReal.ofReal (1 - 1 / Λ) with hqdef
  have hq : q < 1 := by
    rw [hqdef, ENNReal.ofReal_lt_one]
    have := one_div_pos.2 hΛ
    linarith
  have hR0 : (0 : ℝ) ≤ pairRate r i j := Finset.sum_nonneg fun b _ => hr b
  -- the one-step bound, in both directions
  have bound : ∀ (F G : State X k × ℝ → ℝ≥0∞), (F = H ∧ G = K) ∨ (F = K ∧ G = H) →
      ∀ Sx : ℝ≥0∞, (∀ st', Cls st' → F st' ≤ G st' + U st' + Sx) →
      ∀ st', Cls st' → F st' ≤ G st' + U st' + q * Sx := by
    intro F G hFG Sx hSx st' hst'
    obtain ⟨hv, hlen⟩ := hst'
    by_cases hb' : (st'.1.forest i).length ≤ 1 ∨ (st'.1.forest j).length ≤ 1
    · have e := pair_eq_of_length_le_one hr top i j hv hb' hS
      have hFG' : F st' = G st' := by
        rcases hFG with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact e
        · exact e.symm
      rw [hFG', add_assoc]
      exact le_self_add
    push Not at hb'
    obtain ⟨hmi, hmj⟩ := hb'
    have hfi : st'.1.found i = none := by
      rcases h : st'.1.found i with _ | T
      · rfl
      · have := State.length_forest_of_found hv h
        rw [this] at hmi
        simp at hmi
    set lam := rate r st'.1 with hlam
    have hcij : (((st'.1.forest i).length.choose 2 : ℕ) : ℝ) +
        ((st'.1.forest j).length.choose 2 : ℕ) ≤ lam := by
      have h1 := choose_add_choose_le hv i j
      have h2 := rate_ge_linked hr st'.1 hij
      have h3 : (st'.1.nDouble i j : ℝ) ≤ pairRate r i j * st'.1.nLinked i j := by
        have hd : (st'.1.nDouble i j : ℝ) ≤ (st'.1.nLinked i j : ℝ) ^ 2 := by
          exact_mod_cast st'.1.nDouble_le i j
        have hl : (st'.1.nLinked i j : ℝ) ≤ N := by exact_mod_cast st'.1.nLinked_le hv i j
        have h0 : (0 : ℝ) ≤ st'.1.nLinked i j := by positivity
        nlinarith [mul_le_mul_of_nonneg_right hl h0, mul_le_mul_of_nonneg_right hR h0]
      have h1' : (((st'.1.forest i).length.choose 2 : ℕ) : ℝ) +
          ((st'.1.forest j).length.choose 2 : ℕ) ≤
          ((st'.1.lins.length.choose 2 : ℕ) : ℝ) + st'.1.nDouble i j := by exact_mod_cast h1
      linarith
    have hci1 : (1 : ℝ) ≤ ((st'.1.forest i).length.choose 2 : ℕ) := by
      exact_mod_cast Nat.choose_pos hmi
    have hl0 : 0 < lam := by
      have : (0 : ℝ) ≤ ((st'.1.forest j).length.choose 2 : ℕ) := by positivity
      linarith
    have hlΛ : lam ≤ Λ := (rate_le hr hv).trans (le_max_left _ _)
    -- the first-step equations
    have HH : H st' = ∫⁻ w, (if ((st'.2 + w : ℝ) : WithTop ℝ) < top then
        ((events r st'.1).map fun p => ENNReal.ofReal p.2 *
          H ((st'.1.apply p.1 (st'.2 + w)).settle, st'.2 + w)).sum / ENNReal.ofReal lam
        else S.indicator 1 (pairObs i j st'.1)) ∂expMeasure lam := by
      refine popSourceLaw_firstStep hr top (evPair r top i j) (pairObs i j st'.1) hl0
        (fun st'' ω h => evPair_of_stepPop r top i j hv h) (fun ω h => ?_)
        ((GoodState.const st').measurable_evPair r top i j measurable_id) (fun e => ?_) hS
      · simp only [evPair, evObs_of_stepPop_none r top i h, evObs_of_stepPop_none r top j h]
        rfl
      · exact ((GoodState.const st').applySettle x e (measurable_const.add measurable_fst)
          |>.measurable_evPair r top i j measurable_snd)
    have KK := kLaw_prod_eq_lintegral (N := N) (hv.forest i) (hv.forest j) (hlenN st' i hv)
      (hlenN st' j hv) top hl0 hcij hS st'.2
    -- the events, termwise
    set nxt : Event × ℝ → ℝ → State X k × ℝ := fun p w =>
      ((st'.1.apply p.1 (st'.2 + w)).settle, st'.2 + w) with hnxt
    set D : Event × ℝ → ℝ → ℝ≥0∞ := fun p w =>
      if ((nxt p w).1.forest i).length + ((nxt p w).1.forest j).length = M then 1 else 0
    have hterm : ∀ p ∈ events r st'.1, ∀ w,
        F (nxt p w) ≤ G (nxt p w) + U (nxt p w) + D p w * Sx := by
      intro p hp w
      have he : st'.1.IsEvent p.1 := isEvent_of_mem_events (List.mem_map_of_mem hp)
      have hv' : (nxt p w).1.Valid := hv.apply_settle he _
      have hsi := State.forest_step hv he (st'.2 + w) i
      have hsj := State.forest_step hv he (st'.2 + w) j
      by_cases hMeq : ((nxt p w).1.forest i).length + ((nxt p w).1.forest j).length = M
      · simp only [D, hMeq, ite_true, one_mul]
        exact hSx _ ⟨hv', hMeq⟩
      · simp only [D, hMeq, ite_false, zero_mul, add_zero]
        have hlt : ((nxt p w).1.forest i).length + ((nxt p w).1.forest j).length < M := by
          simp only [nxt] at hMeq ⊢
          rcases hsi with h1 | h1 <;> rcases hsj with h2 | h2 <;> omega
        have h := ih _ hlt (nxt p w) hv' rfl
        rcases hFG with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h.1
        · exact h.2
    have hD : ∀ w, ((events r st'.1).map fun p => ENNReal.ofReal p.2 * D p w).sum ≤
        ENNReal.ofReal (lam - 1) := by
      intro w
      have hk := sum_events_keep hr hv hfi (st'.2 + w)
      refine le_trans (List.sum_le_sum fun p hp => mul_le_mul' le_rfl ?_) (hk.trans_le
        (ENNReal.ofReal_le_ofReal (by linarith)))
      have he : st'.1.IsEvent p.1 := isEvent_of_mem_events (List.mem_map_of_mem hp)
      have hsi := State.forest_step hv he (st'.2 + w) i
      have hsj := State.forest_step hv he (st'.2 + w) j
      simp only [D]
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exfalso
        simp only [nxt] at h1
        rcases hsi with h3 | h3
        · exact h2 h3.2
        · rcases hsj with h4 | h4 <;> omega
      · exact bot_le
      · exact le_rfl
    have hpot := fun w => sum_events_potential hr hv hij hmi hR (st'.2 + w)
    have hpair := fun w => sum_events_pair hr hv i j (st'.2 + w)
      (fun o => ((kLaw N (st'.2 + w) top o.1).prod (kLaw N (st'.2 + w) top o.2)) S)
      (fun o => prob_le_one) hcij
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
    have KK' : K st' = _ := KK
    rcases hFG with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [HH, KK']
      refine hudson_step_le hl0 hlΛ top st'.2 _ _ _ _ _ fun w => ?_
      have h1 := hsplit w
      have h2 := (hpair w).1
      simp only [pairObs] at h2
      rw [← hlam] at h2
      have h3 : ((events r st'.1).map fun p => ENNReal.ofReal p.2 * U (nxt p w)).sum +
          2 * (st'.1.nDouble i j : ℝ≥0∞) ≤ ENNReal.ofReal lam * U st' := hpot w
      have h4 := hD w
      calc _ ≤ _ := h1
        _ ≤ _ := add_le_add (add_le_add h2 le_rfl) (mul_le_mul' h4 le_rfl)
        _ = _ := by ring
        _ ≤ _ := add_le_add (add_le_add le_rfl h3) le_rfl
    · rw [HH, KK']
      refine hudson_step_le hl0 hlΛ top st'.2 _ _ _ _ _ fun w => ?_
      have h1 := hsplit w
      have h2 := (hpair w).2
      simp only [pairObs] at h2
      rw [← hlam] at h2
      have h3 : ((events r st'.1).map fun p => ENNReal.ofReal p.2 * U (nxt p w)).sum +
          2 * (st'.1.nDouble i j : ℝ≥0∞) ≤ ENNReal.ofReal lam * U st' := hpot w
      have h4 := hD w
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
  exact ⟨hzero H K (Or.inl ⟨rfl, rfl⟩) st ⟨hst, hM⟩, hzero K H (Or.inr ⟨rfl, rfl⟩) st ⟨hst, hM⟩⟩

/-- **The eventual forests of two sites in a population**: from a valid state, when `R ≥ |X|`,
the eventual forests of the sites `i < j` have a joint law within `(2|X|² + 4|X|⁴) / R` of the
product of the laws of two independent Kingman coalescents on their forests. -/
theorem tvClose_evPair [Nonempty X] {r : ℕ → ℝ} (hr : ∀ b, 0 ≤ r b) (top : WithTop ℝ)
    {i j : Fin k} (hij : i < j) (hR : (Fintype.card X : ℝ) ≤ pairRate r i j)
    {st : State X k × ℝ} (hst : st.1.Valid) :
    TVClose (popSourceLaw.map (evPair r top i j st))
      ((kLaw (Fintype.card X) st.2 top (forestObs (st.1.forest i))).prod
        (kLaw (Fintype.card X) st.2 top (forestObs (st.1.forest j))))
      (ENNReal.ofReal ((2 * (Fintype.card X : ℝ) ^ 2 + 4 * (Fintype.card X : ℝ) ^ 4) /
        pairRate r i j)) := by
  intro S hS
  have hm : Measurable (evPair r top i j st) :=
    (GoodState.const (Ω := ℕ → ℝ × ℝ) st).measurable_evPair r top i j measurable_id
  rw [Measure.map_apply hm hS]
  have h := pair_close hr top hij hR hS _ st hst rfl
  have hp := ENNReal.ofReal_le_ofReal (pairPot_le hr hst i j)
  exact ⟨h.1.trans (add_le_add le_rfl hp), h.2.trans (add_le_add le_rfl hp)⟩

/-- The forests of two sites in the state leaving a population of finite length. -/
def outPair (r : ℕ → ℝ) (T : ℝ) (i j : Fin k) (st : State X k × ℝ) (ω : ℕ → ℝ × ℝ) :
    ForestObs X × ForestObs X :=
  (forestObs ((outPop r T st ω).forest i), forestObs ((outPop r T st ω).forest j))

theorem GoodState.measurable_outPair [Nonempty X] {Ω : Type*} [MeasurableSpace Ω]
    {S : Ω → State X k × ℝ} (hS : GoodState S) (r : ℕ → ℝ) (T : ℝ) (i j : Fin k)
    {W : Ω → ℕ → ℝ × ℝ} (hW : Measurable W) :
    Measurable fun ω => outPair r T i j (S ω) (W ω) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have h := hS.outPop x r T hW (measurable_const (a := (0 : ℝ)))
  exact (Phylogenetics.GoodForest.measurable_forestObs (h.forest x i)).prodMk
    (Phylogenetics.GoodForest.measurable_forestObs (h.forest x j))

/-- **The forests of two sites leaving a population of finite length**: the bound of
`tvClose_evPair`, for the forests of the state leaving the population. -/
theorem tvClose_outPair [Nonempty X] {r : ℕ → ℝ} (hr : ∀ b, 0 ≤ r b) (T : ℝ)
    {i j : Fin k} (hij : i < j) (hR : (Fintype.card X : ℝ) ≤ pairRate r i j)
    {st : State X k × ℝ} (hst : st.1.Valid) :
    TVClose (popSourceLaw.map (outPair r T i j st))
      ((kLaw (Fintype.card X) st.2 T (forestObs (st.1.forest i))).prod
        (kLaw (Fintype.card X) st.2 T (forestObs (st.1.forest j))))
      (ENNReal.ofReal ((2 * (Fintype.card X : ℝ) ^ 2 + 4 * (Fintype.card X : ℝ) ^ 4) /
        pairRate r i j)) := by
  have e : popSourceLaw.map (outPair r T i j st) = popSourceLaw.map (evPair r T i j st) := by
    refine Measure.map_congr ?_
    filter_upwards [ae_outPop_forest hr T i hst, ae_outPop_forest hr T j hst] with ω h1 h2
    simp only [outPair, evPair, h1, h2]
  rw [e]
  exact tvClose_evPair hr T hij hR hst

end Caster.Hudson
