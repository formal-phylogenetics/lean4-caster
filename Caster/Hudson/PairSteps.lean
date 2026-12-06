module

public import Caster.Hudson.Population
public import Caster.Hudson.Clocks

/-!
# The forests of two sites along the steps of a population

The sites `i` and `j` are *linked* in a lineage that carries both. A coalescence of two lineages
changes the forests of both sites only when both lineages carry both sites (a *double pair*);
otherwise it acts on at most one of the two forests, as in two independent coalescents.

* `sum_events_pair`: over the events of a state, weighted by their rates, a bounded function of
  the two forests after the event is the first-step sum of two independent coalescents on the two
  forests, up to twice the number of double pairs.
* `sum_events_linked`, `sum_events_length`: along the events, the number of linked lineages
  decreases at the rate `R = ∑_{i ≤ b < j} r b` at which their two sites separate, up to the
  coalescences of a lineage carrying only `i` with a lineage carrying only `j`; the number of
  trees of a site decreases at the rate `C(m, 2)` of its coalescences.
-/

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

open Finset MeasureTheory ProbabilityTheory Phylogenetics Wastral
open scoped ENNReal

namespace Caster.Hudson

variable {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}

/-! ### Counting over the lineages -/

/-- Whether the lineage at the position `a` satisfies `q` (`false` past the end). -/
def atPos (L : List (Lineage X k)) (q : Lineage X k → Bool) (a : ℕ) : Bool :=
  match L[a]? with
  | some l => q l
  | none => false

/-- The positions satisfying `q` are as many as the lineages satisfying it. -/
private theorem hudson_length_filter_range (q : Lineage X k → Bool) :
    ∀ L : List (Lineage X k),
      ((List.range L.length).filter (atPos L q)).length = (L.filter q).length
  | [] => rfl
  | l :: L => by
    have ih := hudson_length_filter_range q L
    have e : (atPos (l :: L) q ∘ Nat.succ) = atPos L q := by
      funext a
      simp [atPos]
    have h0 : atPos (l :: L) q 0 = q l := by simp [atPos]
    rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map, e, h0,
      List.filter_cons]
    cases q l <;> simp [ih]

private theorem hudson_length_filter_or {α : Type*} (p q : α → Bool) :
    ∀ l : List α, (l.filter fun a => p a || q a).length ≤ (l.filter p).length + (l.filter q).length
  | [] => le_rfl
  | a :: l => by
    have ih := hudson_length_filter_or p q l
    simp only [List.filter_cons]
    cases p a <;> cases q a <;> simp <;> omega

/-- **Pairs of marked positions**: the pairs `a < b < n` of positions both marked are at most the
square of the number of marked positions. -/
private theorem hudson_length_filter_pairs (P : ℕ → Bool) :
    ∀ n, ((lineagePairs n).filter fun p => P p.1 && P p.2).length ≤
      ((List.range n).filter P).length ^ 2
  | 0 => by simp [lineagePairs]
  | n + 1 => by
    have ih := hudson_length_filter_pairs P n
    rw [lineagePairs_succ, List.filter_append, List.length_append, List.range_succ,
      List.filter_append, List.length_append, List.filter_map]
    have h1 : ((List.range n).filter ((fun p : ℕ × ℕ => P p.1 && P p.2) ∘ fun a => (a, n))).length
        ≤ (if P n then ((List.range n).filter P).length else 0) := by
      cases hn : P n
      · simp [Function.comp_def, hn]
      · simp [Function.comp_def, hn]
    simp only [List.length_map]
    have h2 : (([n] : List ℕ).filter P).length = if P n then 1 else 0 := by
      cases h : P n <;> simp [h]
    rw [h2]
    split_ifs at h1 ⊢ <;> nlinarith

/-- **Crossed pairs**: the pairs `a < b < n` with one position marked by `P` and the other by `Q`
are at most the product of the numbers of marked positions. -/
private theorem hudson_length_filter_cross (P Q : ℕ → Bool) :
    ∀ n, ((lineagePairs n).filter fun p => (P p.1 && Q p.2) || (Q p.1 && P p.2)).length ≤
      ((List.range n).filter P).length * ((List.range n).filter Q).length
  | 0 => by simp [lineagePairs]
  | n + 1 => by
    have ih := hudson_length_filter_cross P Q n
    rw [lineagePairs_succ, List.filter_append, List.length_append, List.range_succ,
      List.filter_append, List.length_append, List.filter_append, List.length_append,
      List.filter_map]
    simp only [List.length_map]
    have h1 : ((List.range n).filter ((fun p : ℕ × ℕ => (P p.1 && Q p.2) || (Q p.1 && P p.2)) ∘
        fun a => (a, n))).length ≤
        (if Q n then ((List.range n).filter P).length else 0) +
          (if P n then ((List.range n).filter Q).length else 0) := by
      have e : ((fun p : ℕ × ℕ => (P p.1 && Q p.2) || (Q p.1 && P p.2)) ∘ fun a => (a, n)) =
          fun a => (P a && Q n) || (Q a && P n) := rfl
      rw [e]
      refine (hudson_length_filter_or _ _ _).trans ?_
      cases Q n <;> cases P n <;> simp
    have h2 : ∀ R : ℕ → Bool, (([n] : List ℕ).filter R).length = if R n then 1 else 0 := by
      intro R
      cases h : R n <;> simp [h]
    rw [h2 P, h2 Q]
    split_ifs at h1 ⊢ <;> nlinarith

private theorem hudson_length_filter_mono {α : Type*} {p q : α → Bool} :
    ∀ l : List α, (∀ a ∈ l, q a → p a) → (l.filter q).length ≤ (l.filter p).length
  | [], _ => le_rfl
  | a :: l, h => by
    have ih := hudson_length_filter_mono l fun b hb => h b (List.mem_cons_of_mem _ hb)
    have ha := h a List.mem_cons_self
    simp only [List.filter_cons]
    cases hq : q a <;> cases hp : p a <;> simp_all
    omega

private theorem hudson_length_map_filter_mono {α β : Type*} (f : α → β) {p : α → Bool}
    {q : β → Bool} (h : ∀ a, q (f a) → p a) :
    ∀ l : List α, ((l.map f).filter q).length ≤ (l.filter p).length
  | [] => le_rfl
  | a :: l => by
    have ih := hudson_length_map_filter_mono f h l
    have ha := h a
    simp only [List.map_cons, List.filter_cons]
    cases hq : q (f a) <;> cases hp : p a <;> simp_all
    omega

/-! ### The pair of forests -/

/-- The forests of the sites `i` and `j`. -/
def pairObs (i j : Fin k) (s : State X k) : ForestObs X × ForestObs X :=
  (forestObs (s.forest i), forestObs (s.forest j))

/-- The lineage carries both `i` and `j`. -/
def isLinked (i j : Fin k) (l : Lineage X k) : Bool := decide (i ∈ l.sites ∧ j ∈ l.sites)

/-- The number of lineages carrying both `i` and `j`. -/
def State.nLinked (i j : Fin k) (s : State X k) : ℕ := (s.lins.filter (isLinked i j)).length

/-- The number of pairs of lineages both carrying both `i` and `j`: the coalescences that join
the trees of both sites at once. -/
def State.nDouble (i j : Fin k) (s : State X k) : ℕ :=
  ((lineagePairs s.lins.length).filter fun p =>
    atPos s.lins (isLinked i j) p.1 && atPos s.lins (isLinked i j) p.2).length

theorem State.nLinked_le {s : State X k} (hs : s.Valid) (i j : Fin k) :
    s.nLinked i j ≤ Fintype.card X :=
  (hudson_length_filter_mono s.lins fun l _ h => by
    simp only [isLinked, decide_eq_true_eq] at h
    simpa using h.1).trans (hs.length_carriers_le i)

theorem State.nDouble_le (s : State X k) (i j : Fin k) : s.nDouble i j ≤ s.nLinked i j ^ 2 := by
  have := hudson_length_filter_pairs (atPos s.lins (isLinked i j)) s.lins.length
  rwa [hudson_length_filter_range] at this

/-- The lineage at the position `a < n`. -/
private theorem hudson_atPos_of_lt {L : List (Lineage X k)} {a : ℕ} (ha : a < L.length)
    (q : Lineage X k → Bool) : atPos L q a = q L[a] := by
  simp [atPos, List.getElem?_eq_getElem ha]

/-- **A pair that is not double** changes the forest of at most one of the two sites. -/
private theorem State.pairObs_coalesce_of_not_double {s : State X k} {a b : ℕ} (hab : a < b)
    (hb : b < s.lins.length) (t : ℝ) (i j : Fin k)
    (h : ¬ (isLinked i j s.lins[a] ∧ isLinked i j s.lins[b])) :
    forestObs ((s.coalesce a b t).forest i) = forestObs (s.forest i) ∨
      forestObs ((s.coalesce a b t).forest j) = forestObs (s.forest j) := by
  have hn : ∀ (c : ℕ) (hc : c < s.lins.length) (i' : Fin k), i' ∉ s.lins[c].sites →
      s.lins[c].siteTree i' = none := fun c hc i' h => by
    simp [Lineage.siteTree, h]
  simp only [isLinked, decide_eq_true_eq, not_and_or] at h
  rcases h with (h | h) | (h | h)
  · exact Or.inl (forestObs_perm (perm_forest_coalesce_of_none hab hb t
      (Or.inl (hn a (by omega) i h))))
  · exact Or.inr (forestObs_perm (perm_forest_coalesce_of_none hab hb t
      (Or.inl (hn a (by omega) j h))))
  · exact Or.inl (forestObs_perm (perm_forest_coalesce_of_none hab hb t
      (Or.inr (hn b hb i h))))
  · exact Or.inr (forestObs_perm (perm_forest_coalesce_of_none hab hb t
      (Or.inr (hn b hb j h))))

/-- `hudson_sum_coalesce`, whether or not the site has found its most recent common ancestor. -/
private theorem hudson_sum_coalesce' {s : State X k} (hs : s.Valid) (j : Fin k) (t : ℝ)
    {M : Type*} [AddCommMonoid M] (G : ForestObs X → M) :
    ((lineagePairs s.lins.length).map fun p =>
        G (forestObs ((s.coalesce p.1 p.2 t).forest j))).sum =
      ∑ P ∈ (forestObs (s.forest j)).1.1.powersetCard 2,
          G ((forestObs (s.forest j)).merge P t) +
        (s.lins.length.choose 2 - (s.forest j).length.choose 2) • G (forestObs (s.forest j)) := by
  rcases hf : s.found j with _ | T
  · exact hudson_sum_coalesce hs hf t G
  · have hsing := State.length_forest_of_found hs hf
    have hfm : s.lins.filterMap (fun l => l.siteTree j) = [] := by
      have h2 := congrArg List.length hsing
      rw [State.forest_eq, hf, List.length_append] at h2
      simp only [Option.toList_some, List.length_cons, List.length_nil] at h2
      exact List.length_eq_zero_iff.1 (by omega)
    have hnone : ∀ (c : ℕ) (hc : c < s.lins.length), s.lins[c].siteTree j = none := fun c hc =>
      List.filterMap_eq_nil_iff.1 hfm _ (List.getElem_mem hc)
    have hL : ((lineagePairs s.lins.length).map fun p =>
        G (forestObs ((s.coalesce p.1 p.2 t).forest j))) =
        (lineagePairs s.lins.length).map fun _ => G (forestObs (s.forest j)) := by
      refine List.map_congr_left fun p hp => ?_
      have h := mem_lineagePairs hp
      rw [forestObs_perm (State.perm_forest_coalesce_of_none h.1 h.2 t
        (Or.inl (hnone _ (by omega))))]
    rw [hL, List.map_const', List.sum_replicate, length_lineagePairs, hsing,
      Finset.powersetCard_eq_empty.2 (by simp [forestObs]), Finset.sum_empty, zero_add]
    simp

/-- A count as a sum of indicators. -/
private theorem hudson_sum_map_ite {α M : Type*} [AddCommMonoidWithOne M] (l : List α)
    (p : α → Bool) :
    (l.map fun a => if p a then (1 : M) else 0).sum = ((l.filter p).length : M) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
    cases p a <;> simp [add_comm]

/-- **The pair of forests after the events**: over the events of a state, weighted by their
rates, a function `Q ≤ 1` of the two forests after the event is, up to twice the number of double
pairs, the first-step sum of two independent coalescents on the two forests. -/
theorem sum_events_pair {r : ℕ → ℝ} (hr : ∀ b, 0 ≤ r b) {s : State X k} (hs : s.Valid)
    (i j : Fin k) (t : ℝ) (Q : ForestObs X × ForestObs X → ℝ≥0∞) (hQ : ∀ p, Q p ≤ 1)
    (hlam : (((s.forest i).length.choose 2 : ℕ) : ℝ) + ((s.forest j).length.choose 2 : ℕ) ≤
      rate r s) :
    ((events r s).map fun p => ENNReal.ofReal p.2 *
        Q (pairObs i j ((s.apply p.1 t).settle))).sum ≤
      (∑ P ∈ (pairObs i j s).1.1.1.powersetCard 2,
          Q ((pairObs i j s).1.merge P t, (pairObs i j s).2) +
        ∑ P ∈ (pairObs i j s).2.1.1.powersetCard 2,
          Q ((pairObs i j s).1, (pairObs i j s).2.merge P t) +
        ENNReal.ofReal (rate r s - ((s.forest i).length.choose 2 : ℕ) -
          ((s.forest j).length.choose 2 : ℕ)) * Q (pairObs i j s)) + 2 * s.nDouble i j ∧
    (∑ P ∈ (pairObs i j s).1.1.1.powersetCard 2,
          Q ((pairObs i j s).1.merge P t, (pairObs i j s).2) +
        ∑ P ∈ (pairObs i j s).2.1.1.powersetCard 2,
          Q ((pairObs i j s).1, (pairObs i j s).2.merge P t) +
        ENNReal.ofReal (rate r s - ((s.forest i).length.choose 2 : ℕ) -
          ((s.forest j).length.choose 2 : ℕ)) * Q (pairObs i j s)) ≤
      ((events r s).map fun p => ENNReal.ofReal p.2 *
        Q (pairObs i j ((s.apply p.1 t).settle))).sum + 2 * s.nDouble i j := by
  set n := s.lins.length
  set ci := (s.forest i).length.choose 2
  set cj := (s.forest j).length.choose 2
  set o := pairObs i j s with ho
  set x : ℕ × ℕ → ForestObs X := fun p => forestObs ((s.coalesce p.1 p.2 t).forest i)
  set y : ℕ × ℕ → ForestObs X := fun p => forestObs ((s.coalesce p.1 p.2 t).forest j)
  set dbl : ℕ × ℕ → Bool := fun p =>
    atPos s.lins (isLinked i j) p.1 && atPos s.lins (isLinked i j) p.2
  have hQo : Q o ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hQ o)
  -- the pairs of lineages
  have hpair : ∀ p ∈ lineagePairs n, pairObs i j ((s.apply (Sum.inl p) t).settle) = (x p, y p) := by
    intro p hp
    have he : s.IsEvent (Sum.inl p) := mem_lineagePairs hp
    have hv : ∀ j', ValidForest ((s.apply (Sum.inl p) t).forest j') := fun j' =>
      ((State.lineageTaxa_forest_apply he t j').nodup_iff).2 (hs.forest j')
    simp only [pairObs, State.forest_settle (hv i), State.forest_settle (hv j)]
    rfl
  have hnd : ∀ p ∈ lineagePairs n, dbl p = false → x p = o.1 ∨ y p = o.2 := by
    intro p hp hd
    have h := mem_lineagePairs hp
    refine State.pairObs_coalesce_of_not_double h.1 h.2 t i j fun hl => ?_
    simp only [dbl, hudson_atPos_of_lt (show p.1 < s.lins.length by omega),
      hudson_atPos_of_lt h.2, Bool.and_eq_false_iff] at hd
    rcases hd with hd | hd
    · rw [hd] at hl
      exact Bool.false_ne_true hl.1
    · rw [hd] at hl
      exact Bool.false_ne_true hl.2
  have hA : ∀ p ∈ lineagePairs n, Q (x p, y p) + Q o ≤
      Q (x p, o.2) + Q (o.1, y p) + 2 * (if dbl p then 1 else 0) := by
    intro p hp
    cases hd : dbl p
    · rcases hnd p hp hd with h | h
      · rw [h]
        simp [add_comm]
      · rw [h]
        simp
    · simp only [ite_true, mul_one]
      calc Q (x p, y p) + Q o ≤ 1 + 1 := add_le_add (hQ _) (hQ _)
        _ = 2 := one_add_one_eq_two
        _ ≤ _ := le_add_self
  have hB : ∀ p ∈ lineagePairs n, Q (x p, o.2) + Q (o.1, y p) ≤
      Q (x p, y p) + Q o + 2 * (if dbl p then 1 else 0) := by
    intro p hp
    cases hd : dbl p
    · rcases hnd p hp hd with h | h
      · rw [h]
        simp [add_comm]
      · rw [h]
        simp
    · simp only [ite_true, mul_one]
      calc Q (x p, o.2) + Q (o.1, y p) ≤ 1 + 1 := add_le_add (hQ _) (hQ _)
        _ = 2 := one_add_one_eq_two
        _ ≤ _ := le_add_self
  -- the sums over the pairs
  have hD : ((lineagePairs n).map fun p => 2 * (if dbl p then (1 : ℝ≥0∞) else 0)).sum =
      2 * s.nDouble i j := by
    rw [List.sum_map_mul_left, hudson_sum_map_ite]
    rfl
  have hC : ((lineagePairs n).map fun _ => Q o).sum = (n.choose 2 : ℕ) * Q o := by
    rw [List.map_const', List.sum_replicate, length_lineagePairs, nsmul_eq_mul]
  have hSi : ((lineagePairs n).map fun p => Q (x p, o.2)).sum =
      ∑ P ∈ o.1.1.1.powersetCard 2, Q (o.1.merge P t, o.2) + ((n.choose 2 - ci : ℕ)) * Q o := by
    rw [hudson_sum_coalesce' hs i t (fun o' => Q (o', o.2)), nsmul_eq_mul]
    rfl
  have hSj : ((lineagePairs n).map fun p => Q (o.1, y p)).sum =
      ∑ P ∈ o.2.1.1.powersetCard 2, Q (o.1, o.2.merge P t) + ((n.choose 2 - cj : ℕ)) * Q o := by
    rw [hudson_sum_coalesce' hs j t (fun o' => Q (o.1, o')), nsmul_eq_mul]
    rfl
  have hsumA : ((lineagePairs n).map fun p => Q (x p, y p)).sum + (n.choose 2 : ℕ) * Q o ≤
      ((lineagePairs n).map fun p => Q (x p, o.2)).sum +
        ((lineagePairs n).map fun p => Q (o.1, y p)).sum + 2 * s.nDouble i j := by
    rw [← hC, ← hD, ← List.sum_map_add, ← List.sum_map_add, ← List.sum_map_add]
    exact List.sum_le_sum hA
  have hsumB : ((lineagePairs n).map fun p => Q (x p, o.2)).sum +
        ((lineagePairs n).map fun p => Q (o.1, y p)).sum ≤
      ((lineagePairs n).map fun p => Q (x p, y p)).sum + (n.choose 2 : ℕ) * Q o +
        2 * s.nDouble i j := by
    rw [← hC, ← hD, ← List.sum_map_add, ← List.sum_map_add, ← List.sum_map_add]
    exact List.sum_le_sum hB
  -- the events
  have hev : ((events r s).map fun p => ENNReal.ofReal p.2 *
      Q (pairObs i j ((s.apply p.1 t).settle))).sum =
      ((lineagePairs n).map fun p => Q (x p, y p)).sum +
        ENNReal.ofReal ((recombEvents r s).map Prod.snd).sum * Q o := by
    rw [events_eq_append, List.map_append, List.sum_append, List.map_map]
    congr 1
    · refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
      simp only [Function.comp_apply, ENNReal.ofReal_one, one_mul, hpair p hp]
    · rw [← hudson_ofReal_list_sum _ (recombEvents_nonneg hr), ← List.sum_map_mul_right]
      refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
      obtain ⟨a, b, rfl, ha⟩ := mem_recombEvents hp
      have he : s.IsEvent (Sum.inr (a, b)) := ha
      have hv : ∀ j', ValidForest ((s.apply (Sum.inr (a, b)) t).forest j') := fun j' =>
        ((State.lineageTaxa_forest_apply he t j').nodup_iff).2 (hs.forest j')
      simp only [pairObs, State.forest_settle (hv i), State.forest_settle (hv j)]
      congr 2
      exact Prod.ext (forestObs_perm (State.perm_forest_recombine ha b i))
        (forestObs_perm (State.perm_forest_recombine ha b j))
  -- the rates
  have hci : ci ≤ n.choose 2 := by
    rcases hf : s.found i with _ | T
    · exact Nat.choose_le_choose 2 (State.length_forest_le hf)
    · simp [ci, State.length_forest_of_found hs hf]
  have hcj : cj ≤ n.choose 2 := by
    rcases hf : s.found j with _ | T
    · exact Nat.choose_le_choose 2 (State.length_forest_le hf)
    · simp [cj, State.length_forest_of_found hs hf]
  have hrate := rate_eq_add r s
  have hcoef : ((n.choose 2 - ci : ℕ) : ℝ≥0∞) + ((n.choose 2 - cj : ℕ) : ℝ≥0∞) +
      ENNReal.ofReal ((recombEvents r s).map Prod.snd).sum =
      (n.choose 2 : ℕ) + ENNReal.ofReal (rate r s - ci - cj) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (recomb_sum_nonneg hr s),
      ← ENNReal.ofReal_add (by positivity) (by linarith), Nat.cast_sub hci, Nat.cast_sub hcj]
    congr 1
    rw [hrate]
    ring
  have hCQ : ((n.choose 2 : ℕ) : ℝ≥0∞) * Q o ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hQo
  set A := ((lineagePairs n).map fun p => Q (x p, y p)).sum
  set Bi := ((lineagePairs n).map fun p => Q (x p, o.2)).sum
  set Bj := ((lineagePairs n).map fun p => Q (o.1, y p)).sum
  set Si := ∑ P ∈ o.1.1.1.powersetCard 2, Q (o.1.merge P t, o.2)
  set Sj := ∑ P ∈ o.2.1.1.powersetCard 2, Q (o.1, o.2.merge P t)
  set E := ENNReal.ofReal ((recombEvents r s).map Prod.snd).sum
  set CQ := ((n.choose 2 : ℕ) : ℝ≥0∞) * Q o
  have hcoefQ : ((n.choose 2 - ci : ℕ) : ℝ≥0∞) * Q o + ((n.choose 2 - cj : ℕ) : ℝ≥0∞) * Q o +
      E * Q o = CQ + ENNReal.ofReal (rate r s - ci - cj) * Q o := by
    have := congrArg (· * Q o) hcoef
    simp only [add_mul] at this
    exact this
  have hBB : Bi + Bj + E * Q o = Si + Sj + ENNReal.ofReal (rate r s - ci - cj) * Q o + CQ := by
    rw [hSi, hSj]
    calc Si + ((n.choose 2 - ci : ℕ) : ℝ≥0∞) * Q o + (Sj + ((n.choose 2 - cj : ℕ) : ℝ≥0∞) * Q o) +
          E * Q o =
        Si + Sj + (((n.choose 2 - ci : ℕ) : ℝ≥0∞) * Q o + ((n.choose 2 - cj : ℕ) : ℝ≥0∞) * Q o +
          E * Q o) := by ring
      _ = _ := by rw [hcoefQ]; ring
  constructor
  · rw [← ENNReal.add_le_add_iff_right hCQ, hev]
    calc A + E * Q o + CQ = (A + CQ) + E * Q o := by ring
      _ ≤ (Bi + Bj + 2 * s.nDouble i j) + E * Q o := add_le_add_left hsumA _
      _ = (Bi + Bj + E * Q o) + 2 * s.nDouble i j := by ring
      _ = _ := by rw [hBB]; ring
  · rw [← ENNReal.add_le_add_iff_right hCQ, hev, ← hBB]
    calc Bi + Bj + E * Q o ≤ (A + CQ + 2 * s.nDouble i j) + E * Q o := add_le_add_left hsumB _
      _ = _ := by ring

/-! ### Linked lineages along the events -/

/-- The linked lineages after a coalescence. -/
private theorem State.nLinked_coalesce {s : State X k} {a b : ℕ} (hab : a < b)
    (hb : b < s.lins.length) (t : ℝ) (i j : Fin k) :
    (s.coalesce a b t).nLinked i j + (if isLinked i j s.lins[a] then 1 else 0) +
        (if isLinked i j s.lins[b] then 1 else 0) =
      s.nLinked i j + (if isLinked i j (s.lins[a].coalesce s.lins[b] t) then 1 else 0) := by
  have hp := (hudson_perm_eraseIdx_eraseIdx hab hb).filter (isLinked i j)
  have hl := hp.length_eq
  rw [State.coalesce_eq hab hb]
  simp only [State.nLinked, List.filter_append, List.length_append, List.filter_cons,
    List.filter_nil] at hl ⊢
  rw [hl]
  split_ifs <;> simp

/-- Settling does not add linked lineages. -/
private theorem State.nLinked_settle (s : State X k) (i j : Fin k) :
    s.settle.nLinked i j ≤ s.nLinked i j := by
  simp only [State.nLinked, State.settle, List.filter_filter]
  refine (hudson_length_filter_mono _ fun l _ h => ?_).trans
    (hudson_length_map_filter_mono Lineage.settle (p := isLinked i j) (q := isLinked i j)
      (fun l h => ?_) s.lins)
  · simp only [Bool.and_eq_true] at h
    exact h.1
  · simp only [isLinked, decide_eq_true_eq, Lineage.settle, Finset.mem_filter] at h ⊢
    exact ⟨h.1.1, h.2.1⟩

/-- A recombination between the two sites unlinks them. -/
private theorem State.nLinked_recombine {s : State X k} {a : ℕ} (ha : a < s.lins.length) (b : ℕ)
    {i j : Fin k} (hij : i < j) :
    (s.recombine a b).nLinked i j +
        (if isLinked i j s.lins[a] ∧ (i : ℕ) ≤ b ∧ b < j then 1 else 0) ≤ s.nLinked i j := by
  have hp := ((List.getElem_cons_eraseIdx_perm ha).filter (isLinked i j)).length_eq
  have hij' : (i : ℕ) < j := hij
  have h1 : ∀ l : Lineage X k, (if isLinked i j (l.left b) then 1 else 0) +
      (if isLinked i j (l.right b) then 1 else 0) +
      (if isLinked i j l ∧ (i : ℕ) ≤ b ∧ b < j then 1 else 0) ≤
      (if isLinked i j l then 1 else 0 : ℕ) := by
    intro l
    simp only [isLinked, Lineage.left, Lineage.right, Finset.mem_filter, decide_eq_true_eq,
      ← not_le]
    by_cases hi : i ∈ l.sites <;> by_cases hj : j ∈ l.sites <;>
      by_cases hbi : (i : ℕ) ≤ b <;> by_cases hbj : (j : ℕ) ≤ b <;>
      simp [hi, hj, hbi, hbj]
  rw [State.recombine_eq ha]
  simp only [State.nLinked, List.filter_append, List.length_append] at hp ⊢
  rw [← hp, List.filter_cons, List.filter_cons, List.filter_cons, List.filter_nil]
  have e : ∀ (c : Bool) (x : Lineage X k) (L : List (Lineage X k)),
      (if c then x :: L else L).length = L.length + (if c then 1 else 0) := by
    intro c x L
    cases c <;> simp
  rw [e, e, e]
  have := h1 s.lins[a]
  simp only [List.length_nil, zero_add] at this ⊢
  omega

/-- The rate at which the sites `i` and `j` of a lineage carrying both separate. -/
def pairRate (r : ℕ → ℝ) (i j : Fin k) : ℝ := ∑ b ∈ Finset.Ico (i : ℕ) j, r b

/-- The recombinations between the sites `i` and `j` of the linked lineages. -/
def splitRate (r : ℕ → ℝ) (i j : Fin k) (s : State X k) : ℝ :=
  ((recombEvents r s).map fun p => p.2 * match p.1 with
    | Sum.inr (a, b) =>
      if atPos s.lins (isLinked i j) a ∧ (i : ℕ) ≤ b ∧ b < j then (1 : ℝ) else 0
    | Sum.inl _ => 0).sum

private theorem hudson_sum_filter_map {α : Type*} (l : List α) (p : α → Bool) (g : α → ℝ)
    (h : ∀ a ∈ l, p a = false → g a = 0) : ((l.filter p).map g).sum = (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ih' := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases hp : p a
    · simp [ih', h a List.mem_cons_self hp]
    · simp [ih']

private theorem hudson_list_sum_range (f : ℕ → ℝ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ b ∈ Finset.range n, f b := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
                 simp

/-- **The linked lineages separate their sites at the rate `R`**: summed over the linked lineages,
the rates of the recombinations between `i` and `j` are `R` per linked lineage. -/
private theorem splitRate_eq (r : ℕ → ℝ) {i j : Fin k} (hij : i < j) (s : State X k) :
    splitRate r i j s = pairRate r i j * s.nLinked i j := by
  have hjk : (j : ℕ) ≤ k := j.2.le
  have hij' : (i : ℕ) < j := hij
  have hR : ∀ l : Lineage X k, isLinked i j l →
      (l.breaks.map fun b => r b * if (i : ℕ) ≤ b ∧ b < j then (1 : ℝ) else 0).sum =
        pairRate r i j := by
    intro l hl
    simp only [isLinked, decide_eq_true_eq] at hl
    unfold Lineage.breaks
    rw [hudson_sum_filter_map _ _ _ fun b _ hb => ?_, hudson_list_sum_range]
    · simp only [mul_ite, mul_one, mul_zero]
      rw [pairRate, ← Finset.sum_filter]
      congr 1
      ext b
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    · rw [ite_eq_right_iff.2 fun h => absurd ?_ (Bool.false_ne_true.symm.trans_eq hb.symm |>.symm)]
      · simp
      · simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨i, hl.1, h.1⟩, ⟨j, hl.2, h.2⟩⟩
  unfold splitRate recombEvents
  rw [List.map_flatMap, hudson_sum_flatMap]
  have e2 : (s.lins.zipIdx.map fun la => if isLinked i j la.1 then pairRate r i j else 0) =
      s.lins.map fun l => if isLinked i j l then pairRate r i j else 0 := by
    rw [← List.zipIdx_map_fst 0 s.lins, List.map_map]
    simp only [Function.comp_def, List.zipIdx_map_fst]
  calc _ = (s.lins.zipIdx.map fun la => if isLinked i j la.1 then pairRate r i j else 0).sum := by
        congr 1
        refine List.map_congr_left fun la hla => ?_
        obtain ⟨hlt, hl⟩ := List.mem_zipIdx' hla
        have hat : atPos s.lins (isLinked i j) la.2 = isLinked i j la.1 := by
          rw [hudson_atPos_of_lt hlt, ← hl]
        rw [List.map_map]
        simp only [Function.comp_def, hat]
        split_ifs with h
        · rw [← hR _ h]
          congr 1
          refine List.map_congr_left fun b _ => ?_
          simp [h]
        · refine List.sum_eq_zero fun x hx => ?_
          obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
          simp [h]
    _ = _ := by
        rw [e2, State.nLinked]
        clear e2
        induction s.lins with
        | nil => simp
        | cons l L ih =>
          simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
          cases isLinked i j l <;> simp
          ring

/-- The lineage at `a` carries the site `i`. -/
def carriesSite (i : Fin k) (l : Lineage X k) : Bool := decide (i ∈ l.sites)

/-- **The linked lineages along the events**: weighted by the rates of the events, the linked
lineages after an event, plus `R` per linked lineage, are at most the total rate times the linked
lineages, plus `|X|²` for the coalescences of a lineage carrying only `i` with a lineage carrying
only `j`. -/
theorem sum_events_linked {r : ℕ → ℝ} (hr : ∀ b, 0 ≤ r b) {s : State X k} (hs : s.Valid)
    {i j : Fin k} (hij : i < j) (t : ℝ) :
    ((events r s).map fun p => p.2 * ((((s.apply p.1 t).settle).nLinked i j : ℕ) : ℝ)).sum +
        pairRate r i j * s.nLinked i j ≤
      rate r s * s.nLinked i j + (Fintype.card X : ℝ) ^ 2 := by
  set n := s.lins.length
  set ℓ := s.nLinked i j
  set cross : ℕ × ℕ → Bool := fun p =>
    (atPos s.lins (carriesSite i) p.1 && atPos s.lins (carriesSite j) p.2) ||
      (atPos s.lins (carriesSite j) p.1 && atPos s.lins (carriesSite i) p.2)
  -- a coalescence adds at most a linked lineage, and only from lineages carrying one site each
  have hpair : ∀ p ∈ lineagePairs n,
      (((s.coalesce p.1 p.2 t).settle.nLinked i j : ℕ) : ℝ) ≤ ℓ + if cross p then 1 else 0 := by
    intro p hp
    have h := mem_lineagePairs hp
    have h1 := State.nLinked_settle (s.coalesce p.1 p.2 t) i j
    have h2 := State.nLinked_coalesce h.1 h.2 t i j
    have h3 : (if isLinked i j (s.lins[p.1].coalesce s.lins[p.2] t) then 1 else 0 : ℕ) ≤
        (if isLinked i j s.lins[p.1] then 1 else 0) + (if isLinked i j s.lins[p.2] then 1 else 0) +
          (if cross p then 1 else 0) := by
      simp only [cross, hudson_atPos_of_lt (show p.1 < n by omega), hudson_atPos_of_lt h.2,
        isLinked, carriesSite, Lineage.coalesce, Finset.mem_union, decide_eq_true_eq,
        Bool.or_eq_true, Bool.and_eq_true]
      by_cases a1 : i ∈ s.lins[p.1].sites <;> by_cases a2 : j ∈ s.lins[p.1].sites <;>
        by_cases b1 : i ∈ s.lins[p.2].sites <;> by_cases b2 : j ∈ s.lins[p.2].sites <;>
        simp [a1, a2, b1, b2]
    have : (s.coalesce p.1 p.2 t).settle.nLinked i j ≤ ℓ + if cross p then 1 else 0 := by omega
    exact_mod_cast this
  have hcross : ((lineagePairs n).map fun p => if cross p then (1 : ℝ) else 0).sum ≤
      (Fintype.card X : ℝ) ^ 2 := by
    have hc := hudson_length_filter_cross (atPos s.lins (carriesSite i))
      (atPos s.lins (carriesSite j)) n
    rw [hudson_length_filter_range, hudson_length_filter_range] at hc
    have hi := hs.length_carriers_le i
    have hj := hs.length_carriers_le j
    have e : ((lineagePairs n).map fun p => if cross p then (1 : ℝ) else 0).sum =
        (((lineagePairs n).filter cross).length : ℝ) := by
      induction lineagePairs n with
      | nil => simp
      | cons q l ih =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
        cases cross q <;> simp [add_comm]
    rw [e, sq]
    have h1 : ((s.lins.filter (carriesSite i)).length : ℝ) ≤ Fintype.card X := by
      exact_mod_cast hi
    have h2 : ((s.lins.filter (carriesSite j)).length : ℝ) ≤ Fintype.card X := by
      exact_mod_cast hj
    have hc' : (((lineagePairs n).filter cross).length : ℝ) ≤
        ((s.lins.filter (carriesSite i)).length : ℝ) * (s.lins.filter (carriesSite j)).length := by
      exact_mod_cast hc
    nlinarith
  -- a recombination unlinks a lineage at the rate `R`
  have hrec : ((recombEvents r s).map fun p =>
      p.2 * ((((s.apply p.1 t).settle).nLinked i j : ℕ) : ℝ)).sum + splitRate r i j s ≤
      ((recombEvents r s).map Prod.snd).sum * ℓ := by
    rw [splitRate, ← List.sum_map_add, ← List.sum_map_mul_right]
    refine List.sum_le_sum fun p hp => ?_
    obtain ⟨a, b, rfl, ha⟩ := mem_recombEvents hp
    have h := State.nLinked_recombine ha b hij
    have h1 := State.nLinked_settle (s.recombine a b) i j
    simp only [hudson_atPos_of_lt ha]
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hr b)
    have : (s.recombine a b).settle.nLinked i j +
        (if isLinked i j s.lins[a] ∧ (i : ℕ) ≤ b ∧ b < j then 1 else 0) ≤ ℓ := by omega
    have hc : ((((s.recombine a b).settle.nLinked i j : ℕ) +
        (if isLinked i j s.lins[a] ∧ (i : ℕ) ≤ b ∧ b < j then 1 else 0 : ℕ) : ℕ) : ℝ) ≤ ℓ := by
      exact_mod_cast this
    push_cast at hc
    convert hc using 2
    rfl
  rw [events_eq_append, List.map_append, List.sum_append, List.map_map, rate_eq_add,
    ← splitRate_eq r hij s]
  have hpairs : ((lineagePairs n).map ((fun p : Event × ℝ => p.2 *
      ((((s.apply p.1 t).settle).nLinked i j : ℕ) : ℝ)) ∘ fun p => (Sum.inl p, 1))).sum ≤
      (n.choose 2 : ℕ) * ℓ + (Fintype.card X : ℝ) ^ 2 := by
    have e : ((lineagePairs n).map ((fun p : Event × ℝ => p.2 *
        ((((s.apply p.1 t).settle).nLinked i j : ℕ) : ℝ)) ∘ fun p => (Sum.inl p, 1))) =
        (lineagePairs n).map fun p => (((s.coalesce p.1 p.2 t).settle.nLinked i j : ℕ) : ℝ) := by
      refine List.map_congr_left fun p _ => ?_
      simp only [Function.comp_apply, one_mul]
      rfl
    rw [e]
    calc ((lineagePairs n).map fun p => (((s.coalesce p.1 p.2 t).settle.nLinked i j : ℕ) : ℝ)).sum
        ≤ ((lineagePairs n).map fun p => (ℓ : ℝ) + if cross p then 1 else 0).sum :=
          List.sum_le_sum hpair
      _ = (n.choose 2 : ℕ) * ℓ +
          ((lineagePairs n).map fun p => if cross p then (1 : ℝ) else 0).sum := by
          rw [List.sum_map_add, List.map_const', List.sum_replicate, length_lineagePairs,
            nsmul_eq_mul]
      _ ≤ _ := by linarith
  nlinarith [hpairs, hrec]

/-- **The trees of a site along the events**: weighted by the rates of the events, the numbers of
trees of `i` after the events add up to the total rate times the number `m` of trees, minus
`C(m, 2)`. -/
theorem sum_events_length {r : ℕ → ℝ} {s : State X k} (hs : s.Valid)
    (i : Fin k) (t : ℝ) :
    ((events r s).map fun p => p.2 * ((((s.apply p.1 t).settle).forest i).length : ℝ)).sum =
      rate r s * (s.forest i).length - ((s.forest i).length.choose 2 : ℕ) := by
  set n := s.lins.length
  set m := (s.forest i).length
  set o := forestObs (s.forest i)
  have hset : ∀ e, s.IsEvent e → ((s.apply e t).settle).forest i = (s.apply e t).forest i :=
    fun e he => State.forest_settle (((State.lineageTaxa_forest_apply he t i).nodup_iff).2
      (hs.forest i))
  have hcard : o.1.1.card = m := card_forestObs_roots (hs.forest i)
  have hpairs : ((lineagePairs n).map fun p =>
      ((((s.coalesce p.1 p.2 t).forest i).length : ℕ) : ℝ)).sum =
      (m.choose 2 : ℕ) * ((m : ℝ) - 1) + ((n.choose 2 - m.choose 2 : ℕ) : ℝ) * m := by
    have h := hudson_sum_coalesce' hs i t (M := ℝ) (fun o' => (o'.1.1.card : ℝ))
    have e : ((lineagePairs n).map fun p =>
        ((((s.coalesce p.1 p.2 t).forest i).length : ℕ) : ℝ)) =
        (lineagePairs n).map fun p =>
          (((forestObs ((s.coalesce p.1 p.2 t).forest i)).1.1.card : ℕ) : ℝ) := by
      refine List.map_congr_left fun p hp => ?_
      have hh := mem_lineagePairs hp
      have hv : ValidForest ((s.coalesce p.1 p.2 t).forest i) :=
        ((State.lineageTaxa_forest_coalesce hh.1 hh.2 t i).nodup_iff).2 (hs.forest i)
      rw [card_forestObs_roots hv]
    rw [e, h, nsmul_eq_mul, hcard]
    congr 1
    have hR : Realizable o := ⟨_, hs.forest i, rfl⟩
    rw [Finset.sum_congr rfl fun P hP => (show ((o.merge P t).1.1.card : ℝ) = (m : ℝ) - 1 by
      have := hR.card_merge hP t
      rw [hcard] at this
      rw [← this]
      push_cast
      ring), Finset.sum_const, Finset.card_powersetCard, hcard, nsmul_eq_mul]
  have hrecs : ((recombEvents r s).map fun p =>
      p.2 * ((((s.apply p.1 t).settle).forest i).length : ℝ)).sum =
      ((recombEvents r s).map Prod.snd).sum * m := by
    rw [← List.sum_map_mul_right]
    refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
    obtain ⟨a, b, rfl, ha⟩ := mem_recombEvents hp
    have he : s.IsEvent (Sum.inr (a, b)) := ha
    rw [hset _ he]
    exact congrArg _ (by exact_mod_cast (State.perm_forest_recombine ha b i).length_eq)
  have hcm : m.choose 2 ≤ n.choose 2 := by
    rcases hf : s.found i with _ | T
    · exact Nat.choose_le_choose 2 (State.length_forest_le hf)
    · simp [m, State.length_forest_of_found hs hf]
  rw [events_eq_append, List.map_append, List.sum_append, List.map_map, hrecs, rate_eq_add]
  have e : ((lineagePairs n).map ((fun p : Event × ℝ => p.2 *
      ((((s.apply p.1 t).settle).forest i).length : ℝ)) ∘ fun p => (Sum.inl p, 1))) =
      (lineagePairs n).map fun p => ((((s.coalesce p.1 p.2 t).forest i).length : ℕ) : ℝ) := by
    refine List.map_congr_left fun p hp => ?_
    have he : s.IsEvent (Sum.inl p) := mem_lineagePairs hp
    simp only [Function.comp_apply, one_mul]
    rw [hset _ he]
    rfl
  rw [e, hpairs, Nat.cast_sub hcm]
  ring

/-- The total rate is at least the rate of the coalescences plus `R` per linked lineage. -/
theorem rate_ge_linked {r : ℕ → ℝ} (hr : ∀ b, 0 ≤ r b) (s : State X k) {i j : Fin k}
    (hij : i < j) :
    ((s.lins.length.choose 2 : ℕ) : ℝ) + pairRate r i j * s.nLinked i j ≤ rate r s := by
  rw [rate_eq_add, ← splitRate_eq r hij s, splitRate]
  refine add_le_add le_rfl (List.sum_le_sum fun p hp => ?_)
  obtain ⟨a, b, rfl, -⟩ := mem_recombEvents hp
  simp only
  split_ifs <;> simp [hr b]

/-- **The coalescence rates of two sites**: the pairs of lineages carrying `i`, and those carrying
`j`, are at most all the pairs, plus the double pairs, counted twice. -/
theorem choose_add_choose_le {s : State X k} (hs : s.Valid) (i j : Fin k) :
    (s.forest i).length.choose 2 + (s.forest j).length.choose 2 ≤
      s.lins.length.choose 2 + s.nDouble i j := by
  set n := s.lins.length
  have hcount : ∀ i' : Fin k, ((lineagePairs n).map fun p =>
      if forestObs ((s.coalesce p.1 p.2 0).forest i') = forestObs (s.forest i') then 0
        else 1).sum = (s.forest i').length.choose 2 := by
    intro i'
    have hR : Realizable (forestObs (s.forest i')) := ⟨_, hs.forest i', rfl⟩
    rw [hudson_sum_coalesce' hs i' 0 (M := ℕ)
      (fun o' => if o' = forestObs (s.forest i') then 0 else 1)]
    simp only [ite_true, smul_zero, add_zero]
    rw [Finset.sum_congr rfl fun P hP => (show (if (forestObs (s.forest i')).merge P 0 =
        forestObs (s.forest i') then 0 else 1) = 1 from by
      rw [ite_eq_right fun h => ?_]
      have := hR.card_merge hP 0
      rw [h] at this
      omega), Finset.sum_const, Finset.card_powersetCard, card_forestObs_roots (hs.forest i'),
      smul_eq_mul, mul_one]
  set dbl : ℕ × ℕ → Bool := fun p =>
    atPos s.lins (isLinked i j) p.1 && atPos s.lins (isLinked i j) p.2
  have hper : ∀ p ∈ lineagePairs n,
      (if forestObs ((s.coalesce p.1 p.2 0).forest i) = forestObs (s.forest i) then 0 else 1) +
        (if forestObs ((s.coalesce p.1 p.2 0).forest j) = forestObs (s.forest j) then 0 else 1) ≤
      1 + if dbl p then 1 else 0 := by
    intro p hp
    have h := mem_lineagePairs hp
    by_cases hd : dbl p
    · simp only [hd, ite_true]
      split_ifs <;> omega
    · have hnd : ¬ (isLinked i j s.lins[p.1] ∧ isLinked i j s.lins[p.2]) := by
        simp only [dbl, hudson_atPos_of_lt (show p.1 < n by omega), hudson_atPos_of_lt h.2,
          Bool.and_eq_true] at hd
        exact hd
      rcases State.pairObs_coalesce_of_not_double h.1 h.2 0 i j hnd with h' | h' <;>
        simp only [h', ite_true, hd] <;> split_ifs <;> omega
  have hsum := List.sum_le_sum hper
  rw [List.sum_map_add, hcount i, hcount j, List.sum_map_add, List.map_const', List.sum_replicate,
    length_lineagePairs, hudson_sum_map_ite, smul_eq_mul, mul_one] at hsum
  exact hsum

end Caster.Hudson
