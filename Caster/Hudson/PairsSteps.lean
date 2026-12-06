module

public import Caster.Hudson.PairMarginal

/-!
# Two pairs of sites along the steps of a population

For two pairs of sites `A = (a, a')` and `B = (b, b')` with `a < a' < b < b'`, a lineage is an
*AB lineage* when it carries a site of `A` and a site of `B` (`isAB`). A coalescence of two
lineages changes the pair views of both pairs only when both lineages are AB lineages (a *double
pair*); any other event changes at most one of the two views.

* `sum_events_views`: over the events of a state, weighted by their rates, a function `Q ≤ 1` of
  the two pair views after the event is, up to twice the number of double pairs, the sum over the
  moves of the two views taken separately, as for two independent genomes.
* `sum_events_nAB`: the AB lineages separate at the rate `R = ∑_{a' ≤ c < b} r c`, and new ones
  appear only by the coalescence of a lineage carrying `A` with a lineage carrying `B`.
-/

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

open Finset MeasureTheory ProbabilityTheory Phylogenetics Wastral
open scoped ENNReal

namespace Caster.Hudson

variable {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}

/-- The lineage carries a site of the pair `(a, a')` and a site of the pair `(b, b')`. -/
def isAB (a a' b b' : Fin k) (l : Lineage X k) : Bool := carriesPair a a' l && carriesPair b b' l

/-- The number of AB lineages. -/
def State.nAB (a a' b b' : Fin k) (s : State X k) : ℕ := (s.lins.filter (isAB a a' b b')).length

/-- The number of pairs of AB lineages: the coalescences that change both pair views at once. -/
def State.nDoubleAB (a a' b b' : Fin k) (s : State X k) : ℕ :=
  ((lineagePairs s.lins.length).filter fun p =>
    atPos s.lins (isAB a a' b b') p.1 && atPos s.lins (isAB a a' b b') p.2).length

theorem State.nDoubleAB_le (s : State X k) (a a' b b' : Fin k) :
    s.nDoubleAB a a' b b' ≤ s.nAB a a' b b' ^ 2 := by
  have := hudson_length_filter_pairs (atPos s.lins (isAB a a' b b')) s.lins.length
  rwa [hudson_length_filter_range] at this

/-- In a valid state, there are at most `2 |X|` AB lineages. -/
theorem State.nAB_le {s : State X k} (hs : s.Valid) (a a' b b' : Fin k) :
    s.nAB a a' b b' ≤ 2 * Fintype.card X := by
  refine (hudson_length_filter_mono s.lins fun l _ h => ?_).trans
    ((hudson_length_filter_or (fun l => decide (a ∈ l.sites)) (fun l => decide (a' ∈ l.sites))
      s.lins).trans ?_)
  · simp only [isAB, carriesPair, Bool.and_eq_true, decide_eq_true_eq] at h
    simpa using h.1
  · have h1 := hs.length_carriers_le a
    have h2 := hs.length_carriers_le a'
    omega

/-! ### One event and the two views -/

/-- **An event that is not a double coalescence changes at most one of the two pair views.** -/
private theorem State.views_of_event {s : State X k} (hs : s.Valid) (hset : s.Settled)
    {a a' b b' : Fin k} (h₁ : a < a') (h₂ : a' < b) (h₃ : b < b') {e : Event}
    (he : s.IsEvent e) (t : ℝ)
    (hnd : ∀ p q, e = Sum.inl (p, q) → ¬ (atPos s.lins (isAB a a' b b') p ∧
      atPos s.lins (isAB a a' b b') q)) :
    pairView a a' ((s.apply e t).settle) = pairView a a' s ∨
      pairView b b' ((s.apply e t).settle) = pairView b b' s := by
  rcases e with ⟨p, q⟩ | ⟨p, c⟩
  · obtain ⟨hpq, hq⟩ := he
    have hn := hnd p q rfl
    rw [hudson_atPos_of_lt (by omega), hudson_atPos_of_lt hq] at hn
    simp only [isAB, Bool.and_eq_true, not_and_or] at hn
    show pairView a a' ((s.coalesce p q t).settle) = _ ∨
      pairView b b' ((s.coalesce p q t).settle) = _
    rw [State.pairView_coalesce hs hset hpq hq t, State.pairView_coalesce hs hset hpq hq t]
    by_cases hA : carriesPair a a' s.lins[p] ∧ carriesPair a a' s.lins[q]
    · right
      refine State.coal_of_not_carries hset hpq hq b b' t fun hB => ?_
      rcases hn with (h | h) | (h | h)
      · exact h hA.1
      · exact h hB.1
      · exact h hA.2
      · exact h hB.2
    · exact Or.inl (State.coal_of_not_carries hset hpq hq a a' t hA)
  · have hp : p < s.lins.length := he
    show pairView a a' ((s.recombine p c).settle) = _ ∨
      pairView b b' ((s.recombine p c).settle) = _
    rw [State.pairView_recombine hs hset hp c h₁, State.pairView_recombine hs hset hp c h₃]
    by_cases hc : (a' : ℕ) ≤ c
    · left
      rw [ite_eq_right fun h => absurd h.2.2 (not_lt.2 hc)]
    · right
      have : ¬ ((b : ℕ) ≤ c) := by
        have : (a' : ℕ) < b := h₂
        omega
      rw [ite_eq_right fun h => this h.2.1]

/-- **The two pair views after the events**: over the events of a valid settled state, weighted by
their rates, a function `Q ≤ 1` of the two pair views after the event, plus the rates of the moves
of the two views at the views, is the sum over the moves of each view, the other fixed, plus the
total rate at the views, up to twice the number of double pairs. -/
theorem sum_events_views {r : ℕ → ℝ} (hr : ∀ b, 0 ≤ r b) {s : State X k} (hs : s.Valid)
    (hset : s.Settled) {a a' b b' : Fin k} (h₁ : a < a') (h₂ : a' < b) (h₃ : b < b') (t : ℝ)
    (Q : PairView X × PairView X → ℝ≥0∞) (hQ : ∀ p, Q p ≤ 1) :
    ((events r s).map fun p => ENNReal.ofReal p.2 *
        Q (pairView a a' ((s.apply p.1 t).settle), pairView b b' ((s.apply p.1 t).settle))).sum +
        (ENNReal.ofReal ((pairView a a' s).rate (pairRate r a a')) +
          ENNReal.ofReal ((pairView b b' s).rate (pairRate r b b'))) *
          Q (pairView a a' s, pairView b b' s) ≤
      (∑ P ∈ (pairView a a' s).objs.powersetCard 2,
          Q ((pairView a a' s).coal P t, pairView b b' s) +
        ENNReal.ofReal (pairRate r a a') *
          ∑ ℓ ∈ (pairView a a' s).2.2, Q ((pairView a a' s).unlink ℓ, pairView b b' s)) +
      (∑ P ∈ (pairView b b' s).objs.powersetCard 2,
          Q (pairView a a' s, (pairView b b' s).coal P t) +
        ENNReal.ofReal (pairRate r b b') *
          ∑ ℓ ∈ (pairView b b' s).2.2, Q (pairView a a' s, (pairView b b' s).unlink ℓ)) +
      ENNReal.ofReal (rate r s) * Q (pairView a a' s, pairView b b' s) +
      2 * s.nDoubleAB a a' b b' ∧
    (∑ P ∈ (pairView a a' s).objs.powersetCard 2,
          Q ((pairView a a' s).coal P t, pairView b b' s) +
        ENNReal.ofReal (pairRate r a a') *
          ∑ ℓ ∈ (pairView a a' s).2.2, Q ((pairView a a' s).unlink ℓ, pairView b b' s)) +
      (∑ P ∈ (pairView b b' s).objs.powersetCard 2,
          Q (pairView a a' s, (pairView b b' s).coal P t) +
        ENNReal.ofReal (pairRate r b b') *
          ∑ ℓ ∈ (pairView b b' s).2.2, Q (pairView a a' s, (pairView b b' s).unlink ℓ)) +
      ENNReal.ofReal (rate r s) * Q (pairView a a' s, pairView b b' s) ≤
    ((events r s).map fun p => ENNReal.ofReal p.2 *
        Q (pairView a a' ((s.apply p.1 t).settle), pairView b b' ((s.apply p.1 t).settle))).sum +
        (ENNReal.ofReal ((pairView a a' s).rate (pairRate r a a')) +
          ENNReal.ofReal ((pairView b b' s).rate (pairRate r b b'))) *
          Q (pairView a a' s, pairView b b' s) +
      2 * s.nDoubleAB a a' b b' := by
  set oA := pairView a a' s
  set oB := pairView b b' s
  set g₀ := Q (oA, oB)
  have hg₀ : g₀ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hQ _)
  have hidA := sum_events_pairView hr hs hset h₁ t fun o' => Q (o', oB)
  have hidB := sum_events_pairView hr hs hset h₃ t fun o' => Q (oA, o')
  -- the double pairs, as events
  let dbl : Event × ℝ → ℝ≥0∞ := fun p => match p.1 with
    | Sum.inl (p, q) => if atPos s.lins (isAB a a' b b') p && atPos s.lins
        (isAB a a' b b') q then 1 else 0 | Sum.inr _ => 0
  have hdbl : ((events r s).map fun p => ENNReal.ofReal p.2 * dbl p).sum =
      (s.nDoubleAB a a' b b' : ℝ≥0∞) := by
    rw [events_eq_append, List.map_append, List.sum_append, List.map_map]
    have h2 : ((recombEvents r s).map fun p => ENNReal.ofReal p.2 * dbl p).sum = 0 := by
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      obtain ⟨c, d, rfl, -⟩ := mem_recombEvents hp
      simp [dbl]
    rw [h2, add_zero, State.nDoubleAB, ← hudson_sum_map_ite]
    congr 1
    refine List.map_congr_left fun p _ => ?_
    simp [dbl]
  -- one event
  have hpt : ∀ p ∈ events r s,
      Q (pairView a a' ((s.apply p.1 t).settle), pairView b b' ((s.apply p.1 t).settle)) + g₀ ≤
        Q (pairView a a' ((s.apply p.1 t).settle), oB) +
          Q (oA, pairView b b' ((s.apply p.1 t).settle)) + 2 * dbl p ∧
      Q (pairView a a' ((s.apply p.1 t).settle), oB) +
          Q (oA, pairView b b' ((s.apply p.1 t).settle)) ≤
        Q (pairView a a' ((s.apply p.1 t).settle), pairView b b' ((s.apply p.1 t).settle)) + g₀ +
            2 * dbl p := by
    intro p hp
    have he : s.IsEvent p.1 := isEvent_of_mem_events (List.mem_map_of_mem hp)
    by_cases hd : ∃ c d, p.1 = Sum.inl (c, d) ∧ atPos s.lins (isAB a a' b b') c ∧
        atPos s.lins (isAB a a' b b') d
    · obtain ⟨c, d, hcd, hc, hd'⟩ := hd
      have h1 : dbl p = 1 := by simp [dbl, hcd, hc, hd']
      rw [h1, mul_one]
      constructor
      · calc _ ≤ (1 : ℝ≥0∞) + 1 := add_le_add (hQ _) (hQ _)
          _ ≤ 2 := by norm_num
          _ ≤ _ := le_add_self
      · calc _ ≤ (1 : ℝ≥0∞) + 1 := add_le_add (hQ _) (hQ _)
          _ ≤ 2 := by norm_num
          _ ≤ _ := le_add_self
    · have hnd : ∀ c d, p.1 = Sum.inl (c, d) → ¬ (atPos s.lins (isAB a a' b b') c ∧
          atPos s.lins (isAB a a' b b') d) := fun c d h h' => hd ⟨c, d, h, h'⟩
      rcases State.views_of_event hs hset h₁ h₂ h₃ he t hnd with h | h
      · rw [h]
        exact ⟨(add_comm _ _).trans_le le_self_add, (add_comm _ _).trans_le le_self_add⟩
      · rw [h]
        exact ⟨le_self_add, le_self_add⟩
  -- the sums over the events
  set E := ((events r s).map fun p => ENNReal.ofReal p.2 *
    Q (pairView a a' ((s.apply p.1 t).settle), pairView b b' ((s.apply p.1 t).settle))).sum
  set EA := ((events r s).map fun p => ENNReal.ofReal p.2 *
    Q (pairView a a' ((s.apply p.1 t).settle), oB)).sum
  set EB := ((events r s).map fun p => ENNReal.ofReal p.2 *
    Q (oA, pairView b b' ((s.apply p.1 t).settle))).sum
  have hlamsum : ((events r s).map fun p => ENNReal.ofReal p.2 * g₀).sum =
      ENNReal.ofReal (rate r s) * g₀ := by
    rw [List.sum_map_mul_right, hudson_ofReal_list_sum _ (events_nonneg hr)]
    rfl
  have hsplit : ∀ (F G H : Event × ℝ → ℝ≥0∞),
      ((events r s).map fun p => ENNReal.ofReal p.2 * (F p + G p + 2 * H p)).sum =
        ((events r s).map fun p => ENNReal.ofReal p.2 * F p).sum +
        ((events r s).map fun p => ENNReal.ofReal p.2 * G p).sum +
        2 * ((events r s).map fun p => ENNReal.ofReal p.2 * H p).sum := by
    intro F G H
    rw [← List.sum_map_mul_left, ← List.sum_map_add, ← List.sum_map_add]
    congr 1
    refine List.map_congr_left fun p _ => ?_
    ring
  have hle1 : E + ENNReal.ofReal (rate r s) * g₀ ≤ EA + EB + 2 * s.nDoubleAB a a' b b' := by
    calc E + ENNReal.ofReal (rate r s) * g₀
        = ((events r s).map fun p => ENNReal.ofReal p.2 *
            (Q (pairView a a' ((s.apply p.1 t).settle), pairView b b' ((s.apply p.1 t).settle)) +
              g₀ + 2 * 0)).sum := by
          rw [hsplit, ← hlamsum]
          simp only [mul_zero, List.map_const', List.sum_replicate, nsmul_zero, add_zero]
          rfl
      _ ≤ ((events r s).map fun p => ENNReal.ofReal p.2 *
            (Q (pairView a a' ((s.apply p.1 t).settle), oB) +
              Q (oA, pairView b b' ((s.apply p.1 t).settle)) + 2 * dbl p)).sum := by
          refine List.sum_le_sum fun p hp => mul_le_mul' le_rfl ?_
          simpa using (hpt p hp).1
      _ = EA + EB + 2 * s.nDoubleAB a a' b b' := by rw [hsplit, hdbl]
  have hle2 : EA + EB ≤ E + ENNReal.ofReal (rate r s) * g₀ + 2 * s.nDoubleAB a a' b b' := by
    calc EA + EB = ((events r s).map fun p => ENNReal.ofReal p.2 *
            (Q (pairView a a' ((s.apply p.1 t).settle), oB) +
              Q (oA, pairView b b' ((s.apply p.1 t).settle)) + 2 * 0)).sum := by
          rw [hsplit]
          simp only [mul_zero, List.map_const', List.sum_replicate, nsmul_zero, add_zero]
          rfl
      _ ≤ ((events r s).map fun p => ENNReal.ofReal p.2 *
            (Q (pairView a a' ((s.apply p.1 t).settle), pairView b b' ((s.apply p.1 t).settle)) +
              g₀ + 2 * dbl p)).sum := by
          refine List.sum_le_sum fun p hp => mul_le_mul' le_rfl ?_
          simpa using (hpt p hp).2
      _ = _ := by rw [hsplit, hdbl, hlamsum]
  have hc : ENNReal.ofReal (rate r s) * g₀ ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg₀
  constructor
  · refine (ENNReal.add_le_add_iff_right hc).1 ?_
    calc E + (ENNReal.ofReal (oA.rate (pairRate r a a')) +
          ENNReal.ofReal (oB.rate (pairRate r b b'))) * g₀ + ENNReal.ofReal (rate r s) * g₀
        = (E + ENNReal.ofReal (rate r s) * g₀) +
          ENNReal.ofReal (oA.rate (pairRate r a a')) * g₀ +
          ENNReal.ofReal (oB.rate (pairRate r b b')) * g₀ := by ring
      _ ≤ (EA + EB + 2 * s.nDoubleAB a a' b b') +
          ENNReal.ofReal (oA.rate (pairRate r a a')) * g₀ +
          ENNReal.ofReal (oB.rate (pairRate r b b')) * g₀ := by gcongr
      _ = (EA + ENNReal.ofReal (oA.rate (pairRate r a a')) * g₀) +
          (EB + ENNReal.ofReal (oB.rate (pairRate r b b')) * g₀) +
          2 * s.nDoubleAB a a' b b' := by ring
      _ = _ := by rw [hidA, hidB]; ring
  · refine (ENNReal.add_le_add_iff_right hc).1 ?_
    calc _ = (EA + ENNReal.ofReal (oA.rate (pairRate r a a')) * g₀) +
          (EB + ENNReal.ofReal (oB.rate (pairRate r b b')) * g₀) := by rw [hidA, hidB]; ring
      _ = (EA + EB) + ENNReal.ofReal (oA.rate (pairRate r a a')) * g₀ +
          ENNReal.ofReal (oB.rate (pairRate r b b')) * g₀ := by ring
      _ ≤ (E + ENNReal.ofReal (rate r s) * g₀ + 2 * s.nDoubleAB a a' b b') +
          ENNReal.ofReal (oA.rate (pairRate r a a')) * g₀ +
          ENNReal.ofReal (oB.rate (pairRate r b b')) * g₀ := by gcongr
      _ = _ := by ring

/-! ### The AB lineages along the events -/

/-- The lineages satisfying a test after a coalescence. -/
private theorem State.count_coalesce {s : State X k} {p q : ℕ} (hpq : p < q)
    (hq : q < s.lins.length)
    (t : ℝ) (P : Lineage X k → Bool) :
    ((s.coalesce p q t).lins.filter P).length + (if P s.lins[p] then 1 else 0) +
        (if P s.lins[q] then 1 else 0) =
      (s.lins.filter P).length + (if P (s.lins[p].coalesce s.lins[q] t) then 1 else 0) := by
  have hp := (hudson_perm_eraseIdx_eraseIdx hpq hq).filter P
  have hl := hp.length_eq
  rw [State.coalesce_eq hpq hq]
  simp only [List.filter_append, List.length_append, List.filter_cons, List.filter_nil] at hl ⊢
  rw [hl]
  split_ifs <;> simp

/-- Settling does not add AB lineages. -/
private theorem State.nAB_settle (s : State X k) (a a' b b' : Fin k) :
    s.settle.nAB a a' b b' ≤ s.nAB a a' b b' := by
  simp only [State.nAB, State.settle, List.filter_filter]
  refine (hudson_length_filter_mono _ fun l _ h => ?_).trans
    (hudson_length_map_filter_mono Lineage.settle (p := isAB a a' b b') (q := isAB a a' b b')
      (fun l h => ?_) s.lins)
  · simp only [Bool.and_eq_true] at h
    exact h.1
  · simp only [isAB, carriesPair, Bool.and_eq_true, decide_eq_true_eq, Lineage.settle,
      Finset.mem_filter] at h ⊢
    exact ⟨h.1.imp And.left And.left, h.2.imp And.left And.left⟩

/-- **A recombination between the pairs separates an AB lineage.** -/
private theorem State.nAB_recombine {s : State X k} {p : ℕ} (hp : p < s.lins.length) (c : ℕ)
    {a a' b b' : Fin k} (h₁ : a < a') (h₂ : a' < b) (h₃ : b < b') :
    (s.recombine p c).nAB a a' b b' +
        (if isAB a a' b b' s.lins[p] ∧ (a' : ℕ) ≤ c ∧ c < b then 1 else 0) ≤
      s.nAB a a' b b' := by
  have hperm := ((List.getElem_cons_eraseIdx_perm hp).filter (isAB a a' b b')).length_eq
  have h₁' : (a : ℕ) < a' := h₁
  have h₂' : (a' : ℕ) < b := h₂
  have h₃' : (b : ℕ) < b' := h₃
  -- the two parts of a lineage
  have key : ∀ l : Lineage X k, (if isAB a a' b b' (l.left c) then 1 else 0) +
      (if isAB a a' b b' (l.right c) then 1 else 0) +
      (if isAB a a' b b' l ∧ (a' : ℕ) ≤ c ∧ c < b then 1 else 0) ≤
      (if isAB a a' b b' l then 1 else 0 : ℕ) := by
    intro l
    have hL : isAB a a' b b' (l.left c) → isAB a a' b b' l ∧ (b : ℕ) ≤ c := by
      simp only [isAB, carriesPair, Lineage.left, Finset.mem_filter, Bool.and_eq_true,
        decide_eq_true_eq]
      rintro ⟨hA, hB⟩
      refine ⟨⟨hA.imp And.left And.left, hB.imp And.left And.left⟩, ?_⟩
      rcases hB with h | h <;> omega
    have hR : isAB a a' b b' (l.right c) → isAB a a' b b' l ∧ c < (a' : ℕ) := by
      simp only [isAB, carriesPair, Lineage.right, Finset.mem_filter, Bool.and_eq_true,
        decide_eq_true_eq]
      rintro ⟨hA, hB⟩
      refine ⟨⟨hA.imp And.left And.left, hB.imp And.left And.left⟩, ?_⟩
      rcases hA with h | h <;> omega
    by_cases h1 : isAB a a' b b' (l.left c) <;> by_cases h2 : isAB a a' b b' (l.right c) <;>
      by_cases h3 : isAB a a' b b' l <;> by_cases h4 : (a' : ℕ) ≤ c ∧ c < b <;>
      simp only [h1, h2, h3, h4, ite_true, ite_false, Bool.false_eq_true, and_self, and_true,
        and_false] <;>
      first | omega | (have := hL h1; have := hR h2; omega) | (have := hL h1; omega) |
        (have := hR h2; omega) | (have := hL h1; simp_all) | (have := hR h2; simp_all)
  rw [State.recombine_eq hp]
  simp only [State.nAB, List.filter_append, List.length_append] at hperm ⊢
  rw [← hperm, List.filter_cons, List.filter_cons, List.filter_cons, List.filter_nil]
  have e : ∀ (c' : Bool) (x : Lineage X k) (L : List (Lineage X k)),
      (if c' then x :: L else L).length = L.length + (if c' then 1 else 0) := by
    intro c' x L
    cases c' <;> simp
  rw [e, e, e]
  have := key s.lins[p]
  simp only [List.length_nil, zero_add] at this ⊢
  omega

/-- The rate between the pairs, `R = ∑_{a' ≤ c < b} r c`. -/
def gapRate (r : ℕ → ℝ) (a' b : Fin k) : ℝ := ∑ c ∈ Finset.Ico (a' : ℕ) b, r c

/-- **The breakpoints between the pairs** of an AB lineage add up to `R`. -/
private theorem Lineage.sum_breaks_gap (r : ℕ → ℝ) {l : Lineage X k} {a a' b b' : Fin k}
    (h₁ : a < a') (h₂ : a' < b) (h₃ : b < b') (hl : isAB a a' b b' l) :
    ((l.breaks.filter fun c => decide ((a' : ℕ) ≤ c ∧ c < b)).map r).sum = gapRate r a' b := by
  have hk : (b : ℕ) ≤ k := b.2.le
  have h₁' : (a : ℕ) < a' := h₁
  have h₂' : (a' : ℕ) < b := h₂
  have h₃' : (b : ℕ) < b' := h₃
  simp only [isAB, carriesPair, Bool.and_eq_true, decide_eq_true_eq] at hl
  obtain ⟨hA, hB⟩ := hl
  unfold Lineage.breaks
  have hfilt : ((List.range k).filter fun c =>
      decide (∃ i ∈ l.sites, (i : ℕ) ≤ c) && decide (∃ i ∈ l.sites, c < i)).filter
        (fun c => decide ((a' : ℕ) ≤ c ∧ c < b)) =
      (List.range k).filter fun c => decide ((a' : ℕ) ≤ c ∧ c < b) := by
    rw [List.filter_filter]
    refine List.filter_congr fun c _ => ?_
    by_cases h : (a' : ℕ) ≤ c ∧ c < b
    · have e1 : ∃ i ∈ l.sites, (i : ℕ) ≤ c := by
        rcases hA with h' | h'
        · exact ⟨a, h', by omega⟩
        · exact ⟨a', h', h.1⟩
      have e2 : ∃ i ∈ l.sites, c < i := by
        rcases hB with h' | h'
        · exact ⟨b, h', h.2⟩
        · exact ⟨b', h', by omega⟩
      simp [h, e1, e2]
    · simp [h]
  rw [hfilt, ← List.sum_toFinset _ (List.nodup_range.filter _), List.toFinset_filter,
    List.toFinset_range, gapRate]
  congr 1
  ext c
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, decide_eq_true_eq]
  omega

/-- The recombinations between the pairs of the AB lineages. -/
def gapSplit (r : ℕ → ℝ) (a a' b b' : Fin k) (s : State X k) : ℝ :=
  ((recombEvents r s).map fun p => p.2 * match p.1 with
    | Sum.inr (q, c) =>
      if atPos s.lins (isAB a a' b b') q ∧ (a' : ℕ) ≤ c ∧ c < b then (1 : ℝ) else 0
    | Sum.inl _ => 0).sum

private theorem gapSplit_eq (r : ℕ → ℝ) {a a' b b' : Fin k} (h₁ : a < a') (h₂ : a' < b)
    (h₃ : b < b')
    (s : State X k) : gapSplit r a a' b b' s = gapRate r a' b * s.nAB a a' b b' := by
  have hR : ∀ l : Lineage X k, isAB a a' b b' l →
      (l.breaks.map fun c => r c * if (a' : ℕ) ≤ c ∧ c < b then (1 : ℝ) else 0).sum =
        gapRate r a' b := by
    intro l hl
    rw [← Lineage.sum_breaks_gap r h₁ h₂ h₃ hl, hudson_sum_map_filter_eq]
    congr 1
    refine List.map_congr_left fun c _ => ?_
    by_cases h : (a' : ℕ) ≤ c ∧ c < b <;> simp [h]
  unfold gapSplit recombEvents
  rw [List.map_flatMap, hudson_sum_flatMap]
  have e2 : (s.lins.zipIdx.map fun la => if isAB a a' b b' la.1 then gapRate r a' b else 0) =
      s.lins.map fun l => if isAB a a' b b' l then gapRate r a' b else 0 := by
    rw [← List.zipIdx_map_fst 0 s.lins, List.map_map]
    simp only [Function.comp_def, List.zipIdx_map_fst]
  calc _ = (s.lins.zipIdx.map fun la => if isAB a a' b b' la.1 then gapRate r a' b
        else 0).sum := by
        congr 1
        refine List.map_congr_left fun la hla => ?_
        obtain ⟨hlt, hl⟩ := List.mem_zipIdx' hla
        have hat : atPos s.lins (isAB a a' b b') la.2 = isAB a a' b b' la.1 := by
          rw [hudson_atPos_of_lt hlt, ← hl]
        rw [List.map_map]
        simp only [Function.comp_def, hat]
        split_ifs with h
        · rw [← hR _ h]
          congr 1
          refine List.map_congr_left fun c _ => ?_
          simp [h]
        · refine List.sum_eq_zero fun x hx => ?_
          obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
          simp [h]
    _ = _ := by
        rw [e2, State.nAB]
        clear e2
        induction s.lins with
        | nil => simp
        | cons l L ih =>
          simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
          cases isAB a a' b b' l <;> simp
          ring

/-- A coalescence adds an AB lineage only from a lineage carrying `A` and one carrying `B`. -/
private theorem isAB_coalesce_le {a a' b b' : Fin k} (u v : Lineage X k) (t : ℝ) :
    (if isAB a a' b b' (u.coalesce v t) then 1 else 0 : ℕ) ≤
      (if isAB a a' b b' u then 1 else 0) + (if isAB a a' b b' v then 1 else 0) +
        (if (carriesPair a a' u && carriesPair b b' v) || (carriesPair b b' u && carriesPair a a' v)
          then 1 else 0) := by
  have e : isAB a a' b b' (u.coalesce v t) =
      ((carriesPair a a' u || carriesPair a a' v) && (carriesPair b b' u || carriesPair b b' v)) :=
          by
    simp only [isAB, carriesPair, Lineage.coalesce, Finset.mem_union]
    by_cases x1 : a ∈ u.sites <;> by_cases x2 : a' ∈ u.sites <;>
      by_cases x3 : a ∈ v.sites <;> by_cases x4 : a' ∈ v.sites <;>
      by_cases y1 : b ∈ u.sites <;> by_cases y2 : b' ∈ u.sites <;>
      by_cases y3 : b ∈ v.sites <;> by_cases y4 : b' ∈ v.sites <;>
      simp [x1, x2, x3, x4, y1, y2, y3, y4]
  rw [e]
  simp only [isAB]
  have key : ∀ x₁ x₂ x₃ x₄ : Bool, (if ((x₁ || x₃) && (x₂ || x₄)) = true then 1 else 0 : ℕ) ≤
      (if (x₁ && x₂) = true then 1 else 0) + (if (x₃ && x₄) = true then 1 else 0) +
        (if ((x₁ && x₄) || (x₂ && x₃)) = true then 1 else 0) := by decide
  exact key _ _ _ _

/-- **The AB lineages along the events**: weighted by the rates of the events, the AB lineages
after an event, plus `R` per AB lineage, are at most the total rate times the AB lineages, plus
`4 |X|²` for the coalescences of a lineage carrying `A` with a lineage carrying `B`. -/
theorem sum_events_nAB {r : ℕ → ℝ} (hr : ∀ b, 0 ≤ r b) {s : State X k} (hs : s.Valid)
    {a a' b b' : Fin k} (h₁ : a < a') (h₂ : a' < b) (h₃ : b < b') (t : ℝ) :
    ((events r s).map fun p => p.2 * ((((s.apply p.1 t).settle).nAB a a' b b' : ℕ) : ℝ)).sum +
        gapRate r a' b * s.nAB a a' b b' ≤
      rate r s * s.nAB a a' b b' + 4 * (Fintype.card X : ℝ) ^ 2 := by
  set n := s.lins.length
  set ℓ := s.nAB a a' b b'
  set cross : ℕ × ℕ → Bool := fun p =>
    (atPos s.lins (carriesPair a a') p.1 && atPos s.lins (carriesPair b b') p.2) ||
      (atPos s.lins (carriesPair b b') p.1 && atPos s.lins (carriesPair a a') p.2)
  have hpair : ∀ p ∈ lineagePairs n,
      (((s.coalesce p.1 p.2 t).settle.nAB a a' b b' : ℕ) : ℝ) ≤ ℓ + if cross p then 1 else 0
      := by
    intro p hp
    have h := mem_lineagePairs hp
    have h1 := State.nAB_settle (s.coalesce p.1 p.2 t) a a' b b'
    have h2 := State.count_coalesce h.1 h.2 t (isAB a a' b b')
    have h3 := isAB_coalesce_le (a := a) (a' := a') (b := b) (b' := b') s.lins[p.1] s.lins[p.2] t
    have hcr : cross p = ((carriesPair a a' s.lins[p.1] && carriesPair b b' s.lins[p.2]) ||
        (carriesPair b b' s.lins[p.1] && carriesPair a a' s.lins[p.2])) := by
      simp only [cross, hudson_atPos_of_lt (show p.1 < n by omega), hudson_atPos_of_lt h.2]
    rw [← hcr] at h3
    have hℓ : ℓ = (s.lins.filter (isAB a a' b b')).length := rfl
    simp only [State.nAB] at h1
    have : (s.coalesce p.1 p.2 t).settle.nAB a a' b b' ≤ ℓ + if cross p then 1 else 0 := by
      simp only [State.nAB] at ⊢
      split_ifs at h2 h3 ⊢ <;> omega
    exact_mod_cast this
  have hcross : ((lineagePairs n).map fun p => if cross p then (1 : ℝ) else 0).sum ≤
      4 * (Fintype.card X : ℝ) ^ 2 := by
    have hc := hudson_length_filter_cross (atPos s.lins (carriesPair a a'))
      (atPos s.lins (carriesPair b b')) n
    rw [hudson_length_filter_range, hudson_length_filter_range] at hc
    have hA : (s.lins.filter (carriesPair a a')).length ≤ 2 * Fintype.card X := by
      refine (hudson_length_filter_or (fun l => decide (a ∈ l.sites))
        (fun l => decide (a' ∈ l.sites)) s.lins).trans ?_
      have := hs.length_carriers_le a
      have := hs.length_carriers_le a'
      omega
    have hB : (s.lins.filter (carriesPair b b')).length ≤ 2 * Fintype.card X := by
      refine (hudson_length_filter_or (fun l => decide (b ∈ l.sites))
        (fun l => decide (b' ∈ l.sites)) s.lins).trans ?_
      have := hs.length_carriers_le b
      have := hs.length_carriers_le b'
      omega
    rw [hudson_sum_map_ite]
    have h1 : ((s.lins.filter (carriesPair a a')).length : ℝ) ≤ 2 * Fintype.card X := by
      exact_mod_cast hA
    have h2 : ((s.lins.filter (carriesPair b b')).length : ℝ) ≤ 2 * Fintype.card X := by
      exact_mod_cast hB
    have hc' : (((lineagePairs n).filter cross).length : ℝ) ≤
        ((s.lins.filter (carriesPair a a')).length : ℝ) *
          (s.lins.filter (carriesPair b b')).length := by exact_mod_cast hc
    have h0 : (0 : ℝ) ≤ (s.lins.filter (carriesPair b b')).length := by positivity
    nlinarith
  have hrec : ((recombEvents r s).map fun p =>
      p.2 * ((((s.apply p.1 t).settle).nAB a a' b b' : ℕ) : ℝ)).sum + gapSplit r a a' b b' s ≤
      ((recombEvents r s).map Prod.snd).sum * ℓ := by
    rw [gapSplit, ← List.sum_map_add, ← List.sum_map_mul_right]
    refine List.sum_le_sum fun p hp => ?_
    obtain ⟨q, c, rfl, hq⟩ := mem_recombEvents hp
    have h := State.nAB_recombine hq c h₁ h₂ h₃
    have h1 := State.nAB_settle (s.recombine q c) a a' b b'
    simp only [hudson_atPos_of_lt hq]
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hr c)
    have : (s.recombine q c).settle.nAB a a' b b' +
        (if isAB a a' b b' s.lins[q] ∧ (a' : ℕ) ≤ c ∧ c < b then 1 else 0) ≤ ℓ := by omega
    have hc : ((((s.recombine q c).settle.nAB a a' b b' : ℕ) +
        (if isAB a a' b b' s.lins[q] ∧ (a' : ℕ) ≤ c ∧ c < b then 1 else 0 : ℕ) : ℕ) : ℝ) ≤ ℓ := by
      exact_mod_cast this
    push_cast at hc
    convert hc using 2
    rfl
  rw [events_eq_append, List.map_append, List.sum_append, List.map_map, rate_eq_add,
    ← gapSplit_eq r h₁ h₂ h₃ s]
  have hpairs : ((lineagePairs n).map ((fun p : Event × ℝ => p.2 *
      ((((s.apply p.1 t).settle).nAB a a' b b' : ℕ) : ℝ)) ∘ fun p => (Sum.inl p, 1))).sum ≤
      (n.choose 2 : ℕ) * ℓ + 4 * (Fintype.card X : ℝ) ^ 2 := by
    have e : ((lineagePairs n).map ((fun p : Event × ℝ => p.2 *
        ((((s.apply p.1 t).settle).nAB a a' b b' : ℕ) : ℝ)) ∘ fun p => (Sum.inl p, 1))) =
        (lineagePairs n).map fun p => (((s.coalesce p.1 p.2 t).settle.nAB a a' b b' : ℕ) : ℝ) := by
      refine List.map_congr_left fun p _ => ?_
      simp only [Function.comp_apply, one_mul]
      rfl
    rw [e]
    calc ((lineagePairs n).map fun p =>
          (((s.coalesce p.1 p.2 t).settle.nAB a a' b b' : ℕ) : ℝ)).sum
        ≤ ((lineagePairs n).map fun p => (ℓ : ℝ) + if cross p then 1 else 0).sum :=
          List.sum_le_sum hpair
      _ = (n.choose 2 : ℕ) * ℓ +
          ((lineagePairs n).map fun p => if cross p then (1 : ℝ) else 0).sum := by
          rw [List.sum_map_add, List.map_const', List.sum_replicate, length_lineagePairs,
            nsmul_eq_mul]
      _ ≤ _ := by linarith
  nlinarith [hpairs, hrec]

/-- The total rate is at least the rate of the coalescences, `R_A` per lineage carrying both sites
of `A`, `R_B` per lineage carrying both sites of `B`, and `R` per AB lineage. -/
theorem rate_ge_views {r : ℕ → ℝ} (hr : ∀ b, 0 ≤ r b) (s : State X k) {a a' b b' : Fin k}
    (h₁ : a < a') (h₂ : a' < b) (h₃ : b < b') :
    ((s.lins.length.choose 2 : ℕ) : ℝ) + pairRate r a a' * s.nLinked a a' +
        pairRate r b b' * s.nLinked b b' + gapRate r a' b * s.nAB a a' b b' ≤ rate r s := by
  rw [rate_eq_add, ← splitRate_eq r h₁ s, ← splitRate_eq r h₃ s, ← gapSplit_eq r h₁ h₂ h₃ s,
    splitRate, splitRate, gapSplit, add_assoc, add_assoc]
  refine add_le_add le_rfl ?_
  rw [← List.sum_map_add, ← List.sum_map_add]
  refine List.sum_le_sum fun p hp => ?_
  obtain ⟨q, c, rfl, -⟩ := mem_recombEvents hp
  simp only
  have h₁' : (a : ℕ) < a' := h₁
  have h₂' : (a' : ℕ) < b := h₂
  have h₃' : (b : ℕ) < b' := h₃
  rw [← mul_add, ← mul_add]
  refine mul_le_of_le_one_right (hr c) ?_
  split_ifs with x y z z y z z <;> first |
    (exfalso; obtain ⟨-, x1, x2⟩ := x; obtain ⟨-, y1, y2⟩ := y; omega) |
    (exfalso; obtain ⟨-, x1, x2⟩ := x; obtain ⟨-, z1, z2⟩ := z; omega) |
    (exfalso; obtain ⟨-, y1, y2⟩ := y; obtain ⟨-, z1, z2⟩ := z; omega) | norm_num

/-- The pairs of positions both marked are `C(m, 2)` for `m` marked positions. -/
private theorem hudson_length_filter_pairs_eq (P : ℕ → Bool) :
    ∀ n, ((lineagePairs n).filter fun p => P p.1 && P p.2).length =
      ((List.range n).filter P).length.choose 2
  | 0 => by simp [lineagePairs]
  | n + 1 => by
    have ih := hudson_length_filter_pairs_eq P n
    rw [lineagePairs_succ, List.filter_append, List.length_append, List.range_succ,
      List.filter_append, List.length_append, List.filter_map, ih, List.length_map]
    have h1 : ((List.range n).filter ((fun p : ℕ × ℕ => P p.1 && P p.2) ∘
        fun a => (a, n))).length = if P n then ((List.range n).filter P).length else 0 := by
      cases hn : P n
      · simp [Function.comp_def, hn]
      · simp [Function.comp_def, hn]
    rw [h1]
    cases hn : P n
    · simp [hn]
    · simp only [ite_true, List.filter_cons, hn, List.filter_nil, List.length_singleton]
      rw [Nat.choose_succ_succ', Nat.choose_one_right, add_comm]

/-- **The coalescence rates of two pairs**: the pairs of lineages carrying `A`, and those carrying
`B`, are at most all the pairs, plus the double pairs, counted twice. -/
theorem choose_views_le (s : State X k) (a a' b b' : Fin k) :
    (s.lins.filter (carriesPair a a')).length.choose 2 +
        (s.lins.filter (carriesPair b b')).length.choose 2 ≤
      s.lins.length.choose 2 + s.nDoubleAB a a' b b' := by
  set n := s.lins.length
  have hcnt : ∀ Q : Lineage X k → Bool, (s.lins.filter Q).length.choose 2 =
      ((lineagePairs n).filter fun p => atPos s.lins Q p.1 && atPos s.lins Q p.2).length := by
    intro Q
    rw [hudson_length_filter_pairs_eq, hudson_length_filter_range]
  rw [hcnt, hcnt, State.nDoubleAB]
  have hper : ∀ p ∈ lineagePairs n,
      (if atPos s.lins (carriesPair a a') p.1 && atPos s.lins (carriesPair a a') p.2
        then 1 else 0) +
      (if atPos s.lins (carriesPair b b') p.1 && atPos s.lins (carriesPair b b') p.2
        then 1 else 0) ≤
      1 + if atPos s.lins (isAB a a' b b') p.1 && atPos s.lins (isAB a a' b b') p.2
        then 1 else 0 := by
    intro p hp
    have h := mem_lineagePairs hp
    simp only [hudson_atPos_of_lt (show p.1 < n by omega), hudson_atPos_of_lt h.2, isAB]
    have key : ∀ x₁ x₂ x₃ x₄ : Bool, (if (x₁ && x₃) = true then 1 else 0 : ℕ) +
        (if (x₂ && x₄) = true then 1 else 0) ≤
        1 + (if ((x₁ && x₂) && (x₃ && x₄)) = true then 1 else 0) := by decide
    exact key _ _ _ _
  have hsum := List.sum_le_sum hper
  rw [List.sum_map_add, List.sum_map_add, List.map_const', List.sum_replicate,
    length_lineagePairs, hudson_sum_map_ite, hudson_sum_map_ite, hudson_sum_map_ite,
    smul_eq_mul, mul_one] at hsum
  exact_mod_cast hsum

end Caster.Hudson
