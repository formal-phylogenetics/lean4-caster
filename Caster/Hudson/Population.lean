module

public import Caster.Hudson.Steps

/-!
# The forest of one site leaving a population

In a population of the coalescent with recombination, the forest of one site evolves as Kingman's
coalescent on its trees (`law_evObs`): its eventual forest has the law `kLaw` of the forest left by
Kingman's coalescent run on the trees of the site alone. In a population of finite length, the
lineages leave after finitely many events almost surely (`ae_stops`), so the forest of the site in
the state leaving the population has that law (`law_outPop`).

## Proof

The number of events is unbounded (recombinations add lineages), so the proof is not an induction
on the events. Fix the number `m ≥ 2` of trees of the site `j`, and assume the result for fewer
trees. The law `H` of the eventual forest and the law `K` of Kingman's coalescent satisfy the same
first-step equation, against the clock of total rate `λ` of the state (`popSourceLaw_evObs`,
`kLaw_eq_lintegral`): after an exponential time of rate `λ`, the events that coalesce two trees of
`j` have total rate `C(m, 2)`, and lead to forests with `m - 1` trees, where `H = K`; the others
keep the forest of `j`. So the largest difference `S` between `H` and `K` over the valid states
with `m` trees of `j` satisfies `S ≤ (1 - C(m, 2) / λ) S ≤ (1 - 1 / Λ) S`, `Λ` a bound on the
total rate of a valid state (`rate_le`). Hence `S = 0`.
-/

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

open Finset MeasureTheory ProbabilityTheory Phylogenetics Wastral Filter
open scoped ENNReal

namespace Caster.Hudson

variable {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}

/-! ### Measurability -/

private theorem hudson_measurableSet_le_nat {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → ℕ}
    (hf : ∀ n, MeasurableSet {ω | f ω = n}) (hg : ∀ n, MeasurableSet {ω | g ω = n}) :
    MeasurableSet {ω | f ω ≤ g ω} := by
  have hN : ∀ b : ℕ × ℕ, MeasurableSet {ω | (f ω, g ω) = b} := by
    intro b
    simp only [Prod.ext_iff, Set.ofPred_and]
    exact (hf _).inter (hg _)
  have := measurableSet_preimage_of_countable_fibers hN {b | b.1 ≤ b.2}
  simpa using this

private theorem evIdx_eq_iff (r : ℕ → ℝ) (top : WithTop ℝ) (j : Fin k) (st : State X k × ℝ)
    (ω : ℕ → ℝ × ℝ) (n : ℕ) :
    evIdx r top j st ω = n ↔
      (∀ m, ((runPop r top n st ω).1.forest j).length ≤
        ((runPop r top m st ω).1.forest j).length) ∧
      ∀ i < n, ¬ ∀ m, ((runPop r top i st ω).1.forest j).length ≤
        ((runPop r top m st ω).1.forest j).length := by
  classical
  exact Nat.find_eq_iff _

namespace GoodState

variable {Ω : Type*} [MeasurableSpace Ω] {S : Ω → State X k × ℝ}

/-- **The eventual forest of a site is measurable** for a good state and measurable sources. -/
theorem measurable_evObs [Nonempty X] (hS : GoodState S) (r : ℕ → ℝ) (top : WithTop ℝ)
    (j : Fin k) {W : Ω → ℕ → ℝ × ℝ} (hW : Measurable W) :
    Measurable fun ω => evObs r top j (S ω) (W ω) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have hrun := fun n => GoodState.runPop x r top n hS hW
  have hlen : ∀ n l, MeasurableSet {ω |
      ((Caster.Hudson.runPop r top n (S ω) (W ω)).1.forest j).length = l} := fun n l =>
    ((hrun n).forest x j).measurableSet_length l
  have hle : ∀ n m, MeasurableSet {ω |
      ((Caster.Hudson.runPop r top n (S ω) (W ω)).1.forest j).length ≤
        ((Caster.Hudson.runPop r top m (S ω) (W ω)).1.forest j).length} := fun n m =>
    hudson_measurableSet_le_nat (hlen n) (hlen m)
  have hN : ∀ n, MeasurableSet {ω | evIdx r top j (S ω) (W ω) = n} := by
    intro n
    have : {ω | evIdx r top j (S ω) (W ω) = n} = (⋂ m, {ω |
        ((Caster.Hudson.runPop r top n (S ω) (W ω)).1.forest j).length ≤
          ((Caster.Hudson.runPop r top m (S ω) (W ω)).1.forest j).length}) ∩
        ⋂ i ∈ Finset.range n, (⋂ m, {ω | ((Caster.Hudson.runPop r top i (S ω) (W ω)).1.forest
          j).length ≤ ((Caster.Hudson.runPop r top m (S ω) (W ω)).1.forest j).length})ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, evIdx_eq_iff, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_compl_iff, Finset.mem_range]
    rw [this]
    exact (MeasurableSet.iInter fun m => hle n m).inter (MeasurableSet.biInter (Set.to_countable _)
      fun i _ => (MeasurableSet.iInter fun m => hle i m).compl)
  exact measurable_of_countable_fibers hN fun n =>
    GoodForest.measurable_forestObs ((hrun n).forest x j)

end GoodState

/-! ### The first step -/

theorem hudson_measurable_list_sum {α ι : Type*} [MeasurableSpace α] (l : List ι)
    (f : ι → α → ℝ≥0∞) (hf : ∀ i ∈ l, Measurable (f i)) :
    Measurable fun a => (l.map fun i => f i a).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hf i List.mem_cons_self).add (ih fun i' hi' => hf i' (List.mem_cons_of_mem _ hi'))

/-- **The first step of the eventual forest**: after an exponential time `w` of rate `λ`, the
total rate of the state, if it comes before the top, each event happens with probability its rate
over `λ`, and the run goes on from the state after it. -/
theorem popSourceLaw_evObs [Nonempty X] {r : ℕ → ℝ} (hr : ∀ b, 0 ≤ r b) (top : WithTop ℝ)
    (j : Fin k) {st : State X k × ℝ} (hst : st.1.Valid) (hpos : 0 < rate r st.1)
    {B : Set (ForestObs X)} (hB : MeasurableSet B) :
    popSourceLaw {ω | evObs r top j st ω ∈ B} = ∫⁻ w, (if ((st.2 + w : ℝ) : WithTop ℝ) < top then
        ((events r st.1).map fun p => ENNReal.ofReal p.2 *
          popSourceLaw {ω | evObs r top j ((st.1.apply p.1 (st.2 + w)).settle, st.2 + w) ω ∈ B}).sum
          /
          ENNReal.ofReal (rate r st.1)
      else B.indicator 1 (forestObs (st.1.forest j))) ∂expMeasure (rate r st.1) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  set lam := rate r st.1 with hlam
  set H : State X k × ℝ → ℝ≥0∞ := fun st' => popSourceLaw {ω | evObs r top j st' ω ∈ B}
  have hS : MeasurableSet {ω | evObs r top j st ω ∈ B} :=
    (GoodState.const st).measurable_evObs r top j measurable_id hB
  -- the state after the event `e` at height `st.2 + w`, as a measurable function of `w`
  have hnext : ∀ e, Measurable fun w => H ((st.1.apply e (st.2 + w)).settle, st.2 + w) := by
    intro e
    have hG : GoodState fun q : ℝ × (ℕ → ℝ × ℝ) =>
        ((st.1.apply e (st.2 + q.1)).settle, st.2 + q.1) :=
      (GoodState.const st).applySettle x e (measurable_const.add measurable_fst)
    have hm := (hG.measurable_evObs r top j measurable_snd) hB
    exact measurable_measure_prodMk_left hm
  -- the first source
  rw [popSourceLaw_eq_lintegral hS]
  let Φ : Option (State X k × ℝ) → ℝ≥0∞ := fun o => match o with
    | some st' => H st'
    | none => B.indicator 1 (forestObs (st.1.forest j))
  have hΦ : ∀ p, popSourceLaw {ω | consSeq p ω ∈ {ω | evObs r top j st ω ∈ B}} =
      Φ (stepPop r top p st) := by
    intro p
    rcases h : stepPop r top p st with _ | st'
    · have e : ∀ ω, evObs r top j st (consSeq p ω) = forestObs (st.1.forest j) := fun ω =>
        evObs_of_stepPop_none r top j (ω := consSeq p ω) h
      simp only [Set.mem_ofPred_eq, e, Φ]
      by_cases hB' : forestObs (st.1.forest j) ∈ B
      · simp [hB']
      · simp [hB']
    · have e : ∀ ω, evObs r top j st (consSeq p ω) = evObs r top j st' ω := fun ω =>
        evObs_of_stepPop r top j hst (ω := consSeq p ω) h
      simp only [Set.mem_ofPred_eq, e, Φ, H]
  have hmeasΦ : Measurable fun p => Φ (stepPop r top p st) := by
    have := measurable_measure_prodMk_left (ν := popSourceLaw) (measurable_consSeq hS)
    simp_rw [← hΦ]
    exact this
  simp_rw [hΦ]
  rw [sourceLaw, lintegral_prod _ hmeasΦ.aemeasurable]
  -- the uniform choice of the event
  have hevs := events_nonneg hr (s := st.1)
  have hinner : ∀ E : ℝ, ∫⁻ u, Φ (stepPop r top (E, u) st) ∂uniform01 =
      (fun w => if ((st.2 + w : ℝ) : WithTop ℝ) < top then
        ((events r st.1).map fun p => ENNReal.ofReal p.2 *
          H ((st.1.apply p.1 (st.2 + w)).settle, st.2 + w)).sum / ENNReal.ofReal lam
      else B.indicator 1 (forestObs (st.1.forest j))) (E / lam) := by
    intro E
    simp only [stepPop]
    by_cases hc : ((st.2 + E / lam : ℝ) : WithTop ℝ) < top
    · simp only [← hlam, hpos, hc, and_self, ite_true]
      have := lintegral_uniform01_pickEvent (events r st.1) hevs hpos
        (fun o => Φ (o.map fun e => ((st.1.apply e (st.2 + E / lam)).settle, st.2 + E / lam)))
      rw [show ((events r st.1).map Prod.snd).sum = lam from rfl] at this
      rw [this]
      rfl
    · simp only [← hlam, hc, and_false, ite_false, Φ]
      rw [lintegral_const, measure_univ, mul_one]
  simp_rw [hinner]
  have hF : Measurable fun w => if ((st.2 + w : ℝ) : WithTop ℝ) < top then
      ((events r st.1).map fun p => ENNReal.ofReal p.2 *
        H ((st.1.apply p.1 (st.2 + w)).settle, st.2 + w)).sum / ENNReal.ofReal lam
      else B.indicator 1 (forestObs (st.1.forest j)) := by
    refine Measurable.ite (measurableSet_coe_lt_top (measurable_const_add _) top) ?_
      measurable_const
    refine Measurable.div_const (hudson_measurable_list_sum _ _ fun p _ => ?_) _
    exact (hnext p.1).const_mul _
  have := lintegral_map (μ := expMeasure 1) hF (by fun_prop : Measurable fun E : ℝ => E / lam)
  rw [map_expMeasure_one_div hpos] at this
  exact this.symm

/-! ### The rates -/

/-- A sum over a list of lists. -/
theorem hudson_sum_flatMap {α : Type*} (l : List α) (f : α → List ℝ) :
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

/-- **A bound on the total rate of a valid state**: at most `C(k |X|, 2)` for the coalescences and
`k |X|` times the sum of the recombination rates. -/
theorem rate_le {r : ℕ → ℝ} (hr : ∀ b, 0 ≤ r b) {s : State X k} (hs : s.Valid) :
    rate r s ≤ (((k * Fintype.card X).choose 2 : ℕ) : ℝ) +
      (k * Fintype.card X : ℕ) * ((List.range k).map r).sum := by
  rw [rate_eq_add]
  have hn := hs.length_lins_le
  have hR0 : 0 ≤ ((List.range k).map r).sum := List.sum_nonneg fun x hx => by
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
    exact hr b
  refine add_le_add (by exact_mod_cast Nat.choose_le_choose 2 hn) ?_
  have e : ((recombEvents r s).map Prod.snd).sum =
      (s.lins.zipIdx.map fun la => (la.1.breaks.map r).sum).sum := by
    rw [recombEvents, List.map_flatMap, hudson_sum_flatMap]
    congr 1
    refine List.map_congr_left fun la _ => ?_
    rw [List.map_map]
    rfl
  rw [e]
  have hle : ∀ la ∈ s.lins.zipIdx, (la.1.breaks.map r).sum ≤ ((List.range k).map r).sum := by
    intro la _
    refine List.Sublist.sum_le_sum ((List.filter_sublist).map r) fun x hx => ?_
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
    exact hr b
  calc (s.lins.zipIdx.map fun la => (la.1.breaks.map r).sum).sum
      ≤ (s.lins.zipIdx.map fun _ => ((List.range k).map r).sum).sum := List.sum_le_sum hle
    _ = s.lins.length * ((List.range k).map r).sum := by
        rw [List.map_const', List.sum_replicate, List.length_zipIdx, nsmul_eq_mul]
    _ ≤ (k * Fintype.card X : ℕ) * ((List.range k).map r).sum := by
        gcongr

/-! ### The contraction -/

/-- A quantity at most a fraction `q < 1` of itself, and finite, is zero. -/
theorem hudson_eq_zero_of_le_mul {S q : ℝ≥0∞} (hS : S ≠ ⊤) (hq : q < 1) (h : S ≤ q * S) :
    S = 0 := by
  by_contra h0
  have : S * q < S * 1 := ENNReal.mul_lt_mul_right h0 hS hq
  rw [mul_one, mul_comm] at this
  exact absurd h (not_le.2 this)

/-- The first-step bound: if the values `F` after the events are at most the values `G` plus `S`
on the events that keep the forest, of total rate `λ - c`, then the first-step integral of `F` is
at most that of `G` plus `(λ - c) / λ` times `S`. -/
private theorem hudson_lintegral_le {lam c : ℝ} (hlam : 0 < lam) (top : WithTop ℝ)
    (t : ℝ) (a : ℝ≥0∞) (l : List (Event × ℝ)) (F G D : Event × ℝ → ℝ → ℝ≥0∞) (S : ℝ≥0∞)
    (hFG : ∀ p ∈ l, ∀ w, F p w ≤ G p w + D p w * S)
    (hD : ∀ w, (l.map fun p => ENNReal.ofReal p.2 * D p w).sum = ENNReal.ofReal (lam - c)) :
    ∫⁻ w, (if ((t + w : ℝ) : WithTop ℝ) < top then
        (l.map fun p => ENNReal.ofReal p.2 * F p w).sum / ENNReal.ofReal lam else a)
        ∂expMeasure lam ≤
      ∫⁻ w, (if ((t + w : ℝ) : WithTop ℝ) < top then
        (l.map fun p => ENNReal.ofReal p.2 * G p w).sum / ENNReal.ofReal lam else a)
        ∂expMeasure lam + ENNReal.ofReal ((lam - c) / lam) * S := by
  have := isProbabilityMeasure_expMeasure hlam
  calc _ ≤ ∫⁻ w, ((if ((t + w : ℝ) : WithTop ℝ) < top then
        (l.map fun p => ENNReal.ofReal p.2 * G p w).sum / ENNReal.ofReal lam else a) +
        ENNReal.ofReal ((lam - c) / lam) * S) ∂expMeasure lam := by
        refine lintegral_mono fun w => ?_
        split_ifs
        · have h1 : (l.map fun p => ENNReal.ofReal p.2 * F p w).sum ≤
              (l.map fun p => ENNReal.ofReal p.2 * G p w).sum + ENNReal.ofReal (lam - c) * S := by
            rw [← hD w, ← List.sum_map_mul_right, ← List.sum_map_add]
            refine List.sum_le_sum fun p hp => ?_
            rw [mul_assoc, ← mul_add]
            exact mul_le_mul' le_rfl (hFG p hp w)
          calc (l.map fun p => ENNReal.ofReal p.2 * F p w).sum / ENNReal.ofReal lam
              ≤ ((l.map fun p => ENNReal.ofReal p.2 * G p w).sum + ENNReal.ofReal (lam - c) * S) /
                ENNReal.ofReal lam := ENNReal.div_le_div_right h1 _
            _ = _ := by
              rw [ENNReal.add_div, ENNReal.mul_div_right_comm, ← ENNReal.ofReal_div_of_pos hlam]
        · exact le_add_right le_rfl
    _ = _ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]

/-- **The forest of one site in a population is Kingman's coalescent on its trees**: from a valid
state, the eventual forest of the site `j` has the law of the forest left by Kingman's coalescent
run on the trees of `j` alone. -/
theorem law_evObs [Nonempty X] {r : ℕ → ℝ} (hr : ∀ b, 0 ≤ r b) (top : WithTop ℝ) (j : Fin k)
    {B : Set (ForestObs X)} (hB : MeasurableSet B) :
    ∀ (m : ℕ) (st : State X k × ℝ), st.1.Valid → (st.1.forest j).length = m →
      popSourceLaw {ω | evObs r top j st ω ∈ B} =
        kLaw (Fintype.card X) st.2 top (forestObs (st.1.forest j)) B := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro st hst hm
  set N := Fintype.card X with hN
  have hlenN : ∀ st' : State X k × ℝ, st'.1.Valid → (st'.1.forest j).length ≤ N + 1 :=
    fun st' h => (h.forest j).length_le.trans (Nat.le_succ _)
  by_cases hm1 : m ≤ 1
  · -- the forest of `j` does not change
    have e : {ω | evObs r top j st ω ∈ B} = {_ω | forestObs (st.1.forest j) ∈ B} := by
      ext ω
      show evObs r top j st ω ∈ B ↔ forestObs (st.1.forest j) ∈ B
      rw [evObs_of_length_le_one r top j hst (hm ▸ hm1) ω]
    rw [e, kLaw_forestObs (hst.forest j) (hlenN st hst)]
    have e2 : (fun s : PopSources N => forestObs (popRun top st.2 (st.1.forest j) s)) =
        fun _ => forestObs (st.1.forest j) := by
      funext s
      rw [popRun_of_length_le_one top st.2 (hm ▸ hm1)]
    rw [e2, Measure.map_const, measure_univ, one_smul, Measure.dirac_apply' _ hB]
    by_cases hB' : forestObs (st.1.forest j) ∈ B
    · simp [hB']
    · simp [hB']
  -- the contraction
  have hm2 : 2 ≤ m := by omega
  set H : State X k × ℝ → ℝ≥0∞ := fun st' => popSourceLaw {ω | evObs r top j st' ω ∈ B}
    with hH
  set K : State X k × ℝ → ℝ≥0∞ := fun st' => kLaw N st'.2 top (forestObs (st'.1.forest j)) B
    with hK
  set Cls : State X k × ℝ → Prop := fun st' => st'.1.Valid ∧ (st'.1.forest j).length = m
    with hCls
  set Λ : ℝ := max ((((k * N).choose 2 : ℕ) : ℝ) + (k * N : ℕ) * ((List.range k).map r).sum) 1
    with hΛdef
  have hΛ : 0 < Λ := lt_of_lt_of_le one_pos (le_max_right _ _)
  set q : ℝ≥0∞ := ENNReal.ofReal (1 - 1 / Λ) with hqdef
  have hq : q < 1 := by
    rw [hqdef, ENNReal.ofReal_lt_one]
    have := one_div_pos.2 hΛ
    linarith
  -- the one-step bound, in both directions
  have bound : ∀ (F G : State X k × ℝ → ℝ≥0∞), (F = H ∧ G = K) ∨ (F = K ∧ G = H) →
      ∀ S : ℝ≥0∞, (∀ st', Cls st' → F st' ≤ G st' + S) →
      ∀ st', Cls st' → F st' ≤ G st' + q * S := by
    intro F G hFG S hS st' hst'
    obtain ⟨hv, hlen⟩ := hst'
    have hf : st'.1.found j = none := by
      rcases h : st'.1.found j with _ | T
      · rfl
      · have := State.length_forest_of_found hv h
        rw [this] at hlen
        simp at hlen
        omega
    set lam := rate r st'.1 with hlam
    have hc1 : 1 ≤ m.choose 2 := Nat.choose_pos hm2
    have hcl : ((m.choose 2 : ℕ) : ℝ) ≤ lam := by
      refine le_trans ?_ (choose_le_rate hr st'.1)
      exact_mod_cast Nat.choose_le_choose 2 (hlen ▸ State.length_forest_le hf)
    have hl0 : 0 < lam := lt_of_lt_of_le (by exact_mod_cast hc1) hcl
    have hlΛ : lam ≤ Λ := (rate_le hr hv).trans (le_max_left _ _)
    -- the first-step equations
    have HH := popSourceLaw_evObs hr top j hv hl0 hB
    have KK : K st' = ∫⁻ w, (if ((st'.2 + w : ℝ) : WithTop ℝ) < top then
        ((events r st'.1).map fun p => ENNReal.ofReal p.2 *
          K ((st'.1.apply p.1 (st'.2 + w)).settle, st'.2 + w)).sum / ENNReal.ofReal lam
        else B.indicator 1 (forestObs (st'.1.forest j))) ∂expMeasure lam := by
      have h := kLaw_eq_lintegral (N := N) (hv.forest j) (hlenN st' hv) (hlen ▸ hm2) top st'.2 hB
        (lam := lam) (hlen ▸ hcl)
      simp only [hK]
      rw [h]
      refine lintegral_congr fun w => ?_
      split_ifs
      · rw [sum_events_forest hr hv hf (st'.2 + w) (fun o => kLaw N (st'.2 + w) top o B)]
      · rfl
    -- the bound after each event
    have hterm : ∀ p ∈ events r st'.1, ∀ w,
        F ((st'.1.apply p.1 (st'.2 + w)).settle, st'.2 + w) ≤
          G ((st'.1.apply p.1 (st'.2 + w)).settle, st'.2 + w) +
          (if forestObs (((st'.1.apply p.1 (st'.2 + w)).settle).forest j) =
            forestObs (st'.1.forest j) then 1 else 0) * S := by
      intro p hp w
      have he : st'.1.IsEvent p.1 := isEvent_of_mem_events (List.mem_map_of_mem hp)
      have hv' := hv.apply_settle he (st'.2 + w)
      split_ifs with heq
      · refine (hS _ ⟨hv', ?_⟩).trans_eq (by rw [one_mul])
        rw [← card_forestObs_roots (hv'.forest j), heq, card_forestObs_roots (hv.forest j), hlen]
      · rcases State.forest_step hv he (st'.2 + w) j with h | h
        · exact absurd h.2 heq
        · have hlt : (((st'.1.apply p.1 (st'.2 + w)).settle).forest j).length < m := by omega
          have hHK := ih _ hlt ((st'.1.apply p.1 (st'.2 + w)).settle, st'.2 + w) hv' rfl
          rw [zero_mul, add_zero]
          rcases hFG with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact le_of_eq hHK
          · exact le_of_eq hHK.symm
    have hD := fun w => sum_events_keep hr hv hf (st'.2 + w)
    rw [hlen] at hD
    have hfrac : ENNReal.ofReal ((lam - (m.choose 2 : ℕ)) / lam) ≤ q := by
      rw [hqdef]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [sub_div, div_self hl0.ne']
      have h1 : 1 / Λ ≤ 1 / lam := one_div_le_one_div_of_le hl0 hlΛ
      have h2 : 1 / lam ≤ ((m.choose 2 : ℕ) : ℝ) / lam :=
        div_le_div_of_nonneg_right (by exact_mod_cast hc1) hl0.le
      linarith
    have hmain := hudson_lintegral_le (c := ((m.choose 2 : ℕ) : ℝ)) hl0 top st'.2
      (B.indicator 1 (forestObs (st'.1.forest j)))
      (events r st'.1) (fun p w => F ((st'.1.apply p.1 (st'.2 + w)).settle, st'.2 + w))
      (fun p w => G ((st'.1.apply p.1 (st'.2 + w)).settle, st'.2 + w))
      (fun p w => if forestObs (((st'.1.apply p.1 (st'.2 + w)).settle).forest j) =
        forestObs (st'.1.forest j) then 1 else 0) S hterm hD
    have hFst : F st' = ∫⁻ w, (if ((st'.2 + w : ℝ) : WithTop ℝ) < top then
        ((events r st'.1).map fun p => ENNReal.ofReal p.2 *
          F ((st'.1.apply p.1 (st'.2 + w)).settle, st'.2 + w)).sum / ENNReal.ofReal lam
        else B.indicator 1 (forestObs (st'.1.forest j))) ∂expMeasure lam := by
      rcases hFG with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact HH
      · exact KK
    have hGst : G st' = ∫⁻ w, (if ((st'.2 + w : ℝ) : WithTop ℝ) < top then
        ((events r st'.1).map fun p => ENNReal.ofReal p.2 *
          G ((st'.1.apply p.1 (st'.2 + w)).settle, st'.2 + w)).sum / ENNReal.ofReal lam
        else B.indicator 1 (forestObs (st'.1.forest j))) ∂expMeasure lam := by
      rcases hFG with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact KK
      · exact HH
    rw [hFst, hGst]
    exact hmain.trans (add_le_add le_rfl (mul_le_mul' hfrac le_rfl))
  -- the largest differences vanish
  have hzero : ∀ (F G : State X k × ℝ → ℝ≥0∞), (F = H ∧ G = K) ∨ (F = K ∧ G = H) →
      ∀ st', Cls st' → F st' ≤ G st' := by
    intro F G hFG
    have hF1 : ∀ st', F st' ≤ 1 := by
      intro st'
      rcases hFG with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact prob_le_one
      · exact prob_le_one
    set S := ⨆ (st' : State X k × ℝ) (_ : Cls st'), (F st' - G st') with hSdef
    have hS : ∀ st', Cls st' → F st' ≤ G st' + S := by
      intro st' h
      rw [add_comm]
      exact tsub_le_iff_right.1 (le_iSup₂ (f := fun st' (_ : Cls st') => F st' - G st') st' h)
    have hSq : S ≤ q * S := iSup₂_le fun st' h =>
      tsub_le_iff_right.2 (by rw [add_comm]; exact bound F G hFG S hS st' h)
    have hStop : S ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
      (iSup₂_le fun st' _ => tsub_le_self.trans (hF1 st'))
    have h0 := hudson_eq_zero_of_le_mul hStop hq hSq
    intro st' h
    have := hS st' h
    rwa [h0, add_zero] at this
  exact le_antisymm (hzero H K (Or.inl ⟨rfl, rfl⟩) st ⟨hst, hm⟩)
    (hzero K H (Or.inr ⟨rfl, rfl⟩) st ⟨hst, hm⟩)

/-! ### Finitely many events in a population of finite length -/

/-- A step that happens: the total rate is positive, the height grows by the clock over the rate,
and the new height is below the top. -/
private theorem stepPop_eq_some_spec {r : ℕ → ℝ} {top : WithTop ℝ} {p : ℝ × ℝ}
    {st st' : State X k × ℝ} (h : stepPop r top p st = some st') :
    0 < rate r st.1 ∧ st'.2 = st.2 + p.1 / rate r st.1 ∧ ((st'.2 : ℝ) : WithTop ℝ) < top := by
  unfold stepPop at h
  split_ifs at h with hc
  obtain ⟨e, -, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨hc.1, rfl, hc.2⟩

/-- Before the lineages leave, the run after `n + 1` steps is the state after the step `n`. -/
private theorem runPop_succ_of_not_stopped (r : ℕ → ℝ) (top : WithTop ℝ) :
    ∀ (n : ℕ) (st : State X k × ℝ) (ω : ℕ → ℝ × ℝ),
      (∀ m < n, stepPop r top (ω m) (runPop r top m st ω) ≠ none) →
      ∀ st'', stepPop r top (ω n) (runPop r top n st ω) = some st'' →
        runPop r top (n + 1) st ω = st''
  | 0, st, ω, _, st'', h => by
    rw [show runPop r top 0 st ω = st from rfl] at h
    rw [runPop, h]
    rfl
  | n + 1, st, ω, hns, st'', h => by
    obtain ⟨st₁, h₁⟩ := Option.ne_none_iff_exists'.1 (hns 0 (by omega))
    rw [show runPop r top 0 st ω = st from rfl] at h₁
    have hrun : ∀ m, runPop r top (m + 1) st ω = runPop r top m st₁ fun i => ω (i + 1) := by
      intro m
      rw [runPop, h₁]
    rw [hrun]
    refine runPop_succ_of_not_stopped r top n st₁ _ (fun m hm => ?_) st'' ?_
    · rw [← hrun]
      exact hns (m + 1) (by omega)
    · rw [← hrun]
      exact h

/-- After the lineages leave the population, the state stays the same. -/
private theorem runPop_of_stopped (r : ℕ → ℝ) (top : WithTop ℝ) :
    ∀ (N : ℕ) (st : State X k × ℝ) (ω : ℕ → ℝ × ℝ),
      stepPop r top (ω N) (runPop r top N st ω) = none →
      (∀ m < N, stepPop r top (ω m) (runPop r top m st ω) ≠ none) →
      ∀ d, runPop r top (N + d) st ω = runPop r top N st ω
  | 0, st, ω, h, _, d => by
    rw [show runPop r top 0 st ω = st from rfl] at h ⊢
    cases d with
    | zero => rfl
    | succ d => rw [zero_add, runPop, h]
  | N + 1, st, ω, h, hns, d => by
    obtain ⟨st₁, h₁⟩ := Option.ne_none_iff_exists'.1 (hns 0 (by omega))
    rw [show runPop r top 0 st ω = st from rfl] at h₁
    have hrun : ∀ m, runPop r top (m + 1) st ω = runPop r top m st₁ fun i => ω (i + 1) := by
      intro m
      rw [runPop, h₁]
    rw [show N + 1 + d = (N + d) + 1 by omega, hrun, hrun]
    refine runPop_of_stopped r top N st₁ _ ?_ (fun m hm => ?_) d
    · rw [← hrun]
      exact h
    · rw [← hrun]
      exact hns (m + 1) (by omega)

/-- **Finitely many events before the top**: in a population of finite length, the lineages leave
after finitely many steps almost surely. The heights of the events grow by at least the clocks
over a bound on the total rate, and the clocks add up to infinity. -/
theorem ae_stops {r : ℕ → ℝ} (hr : ∀ b, 0 ≤ r b) (T : ℝ) {st : State X k × ℝ}
    (hst : st.1.Valid) :
    ∀ᵐ ω ∂popSourceLaw, ∃ n, stepPop r (T : WithTop ℝ) (ω n) (runPop r T n st ω) = none := by
  filter_upwards [ae_clock_nonneg, ae_unbounded] with ω h0 hu
  by_contra hns
  push Not at hns
  set Λ : ℝ := max ((((k * Fintype.card X).choose 2 : ℕ) : ℝ) +
    (k * Fintype.card X : ℕ) * ((List.range k).map r).sum) 1 with hΛdef
  have hΛ : 0 < Λ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hvalid : ∀ n, (runPop r T n st ω).1.Valid := fun n =>
    runPop_spec r T _ (fun s e t hs he => hs.apply_settle he t) n st ω hst
  have hstep : ∀ n, ∃ st'', stepPop r T (ω n) (runPop r T n st ω) = some st'' ∧
      runPop r T (n + 1) st ω = st'' := by
    intro n
    obtain ⟨st'', h⟩ := Option.ne_none_iff_exists'.1 (hns n)
    exact ⟨st'', h, runPop_succ_of_not_stopped r T n st ω (fun m _ => hns m) st'' h⟩
  have hgrow : ∀ n, st.2 + (∑ i ∈ Finset.range n, (ω i).1) / Λ ≤ (runPop r T n st ω).2 := by
    intro n
    induction n with
    | zero => simp [show runPop r T 0 st ω = st from rfl]
    | succ n ih =>
      obtain ⟨st'', h, hrun⟩ := hstep n
      obtain ⟨hpos, h2, -⟩ := stepPop_eq_some_spec h
      rw [hrun, h2, Finset.sum_range_succ, add_div]
      have hle : (ω n).1 / Λ ≤ (ω n).1 / rate r (runPop r T n st ω).1 :=
        div_le_div_of_nonneg_left (h0 n) hpos ((rate_le hr (hvalid n)).trans (le_max_left _ _))
      linarith
  have htop : ∀ n, (runPop r T (n + 1) st ω).2 < T := by
    intro n
    obtain ⟨st'', h, hrun⟩ := hstep n
    obtain ⟨-, -, h3⟩ := stepPop_eq_some_spec h
    rw [hrun]
    exact_mod_cast h3
  obtain ⟨n, hn⟩ := hu (Λ * (T - st.2) + 1)
  have hmono : ∑ i ∈ Finset.range n, (ω i).1 ≤ ∑ i ∈ Finset.range (n + 1), (ω i).1 := by
    rw [Finset.sum_range_succ]
    linarith [h0 n]
  have h1 := hgrow (n + 1)
  have h2 := htop n
  have h3 : (∑ i ∈ Finset.range (n + 1), (ω i).1) / Λ < T - st.2 := by linarith
  rw [div_lt_iff₀ hΛ] at h3
  nlinarith

/-- In a population of finite length, the forest of a site in the state leaving it is its eventual
forest almost surely. -/
theorem ae_outPop_forest {r : ℕ → ℝ} (hr : ∀ b, 0 ≤ r b) (T : ℝ) (j : Fin k)
    {st : State X k × ℝ} (hst : st.1.Valid) :
    ∀ᵐ ω ∂popSourceLaw, forestObs ((outPop r T st ω).forest j) = evObs r T j st ω := by
  filter_upwards [ae_stops hr T hst] with ω hω
  classical
  rw [outPop, dite_eq_left hω]
  set N := Nat.find hω
  have hN : stepPop r (T : WithTop ℝ) (ω N) (runPop r T N st ω) = none := Nat.find_spec hω
  have hmin : ∀ m < N, stepPop r (T : WithTop ℝ) (ω m) (runPop r T m st ω) ≠ none :=
    fun m hm => Nat.find_min hω hm
  rw [← evObs_eq r T j hst ω (n := N + evIdx r T j st ω) (by omega),
    runPop_of_stopped r T N st ω hN hmin]

/-- **The forest of one site leaving a population of finite length** has the law of the forest
left by Kingman's coalescent run on the trees of the site alone. -/
theorem law_outPop [Nonempty X] {r : ℕ → ℝ} (hr : ∀ b, 0 ≤ r b) (T : ℝ) (j : Fin k)
    {B : Set (ForestObs X)} (hB : MeasurableSet B) {st : State X k × ℝ} (hst : st.1.Valid) :
    popSourceLaw {ω | forestObs ((outPop r T st ω).forest j) ∈ B} =
      kLaw (Fintype.card X) st.2 T (forestObs (st.1.forest j)) B := by
  rw [← law_evObs hr T j hB _ st hst rfl]
  refine measure_congr ((ae_outPop_forest hr T j hst).mono fun ω h => ?_)
  show (ω ∈ {ω | forestObs ((outPop r T st ω).forest j) ∈ B}) ↔ (ω ∈ {ω | evObs r T j st ω ∈ B})
  simp only [Set.mem_ofPred_eq, h]

end Caster.Hudson
