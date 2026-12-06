module

public import Caster.Hudson.Measurable
public import Wastral.Basic.Probability.ExponentialMixture

/-!
# Kingman's coalescent on a forest of any set of taxa

`kLaw N t top o`: the law of the forest left at the top `top` of a population by Kingman's
coalescent run from height `t` (`Wastral.popRun`, with the sources `Wastral.popLaw N` of a
population) on a forest of lineages on `X` whose forest is `o` (`Wastral.forestObs`).

* `kLaw_forestObs`: any forest with distinct taxa and at most `N + 1` trees gives the same law
  (exchangeability).
* `kLaw_eq_lintegral`: **the first step, against a faster clock.** With `m ≥ 2` trees and any rate
  `λ ≥ C(m, 2)`, the law is the law of the first of the events of a clock of rate `λ`: with
  probability `C(m, 2) / λ`, a uniform pair of the trees coalesces; otherwise nothing happens to
  the forest and the coalescent starts again. This is the form in which the coalescent of the
  forest of one site appears inside the coalescent with recombination, whose total rate `λ` counts
  all the events.

Adapted from `Wastral/Length/MSCTimes/Kingman.lean` of lean4-wastral (commit f3f51d3,
Apache-2.0), where the taxa are those of a quartet.
-/

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

open Finset MeasureTheory ProbabilityTheory Phylogenetics Wastral
open scoped ENNReal

namespace Caster.Hudson

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The forest left by Kingman's coalescent on a good forest, as a function of the start and of the
sources, is measurable. -/
theorem hudson_measurable_forestObs_popRun {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {L : Ω → List (TimedTree X)} (hL : GoodForest L) {t : Ω → ℝ} (ht : Measurable t)
    (top : WithTop ℝ) (x : X) :
    Measurable fun p : Ω × PopSources N => forestObs (popRun top (t p.1) (L p.1) p.2) :=
  GoodForest.measurable_forestObs (GoodForest.popRun measurable_snd top x (ht.comp measurable_fst)
    ⟨fun ts => measurable_fst (hL.tree ts), fun i C => (hL.height i C).comp measurable_fst⟩)

/-- **The law of the coalescent depends only on the forest** (exchangeability): two forests with
distinct taxa and the same observation give the same law. -/
private theorem hudson_popLaw_map_eq {N : ℕ} :
    ∀ (m : ℕ) {L₁ L₂ : List (TimedTree X)}, L₁.length = m → m ≤ N + 1 → ValidForest L₁ →
      ValidForest L₂ → forestObs L₁ = forestObs L₂ → ∀ (top : WithTop ℝ) (t : ℝ),
      (popLaw N).map (fun s => forestObs (popRun top t L₁ s)) =
        (popLaw N).map (fun s => forestObs (popRun top t L₂ s)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro L₁ L₂ hm hmN h₁ h₂ h top t
  have hlen : L₂.length = m := by
    rw [← card_forestObs_roots h₂, ← h, card_forestObs_roots h₁, hm]
  by_cases hm1 : m ≤ 1
  · have e : ∀ L : List (TimedTree X), L.length ≤ 1 →
        (fun s : PopSources N => forestObs (popRun top t L s)) = fun _ => forestObs L := by
      intro L hL
      funext s
      rw [popRun_of_length_le_one top t hL]
    rw [e L₁ (by omega), e L₂ (by omega), h]
  · obtain ⟨x⟩ : Nonempty X := by
      obtain ⟨T, -⟩ := List.exists_mem_of_ne_nil L₁ (by rintro rfl; simp at hm; omega)
      obtain ⟨x, -⟩ := List.exists_mem_of_ne_nil _ T.tree.leaves_ne_nil
      exact ⟨x⟩
    have hmeas : ∀ (t' : ℝ) (L : List (TimedTree X)),
        Measurable fun s : PopSources N => forestObs (popRun top t' L s) := fun t' L =>
      GoodForest.measurable_forestObs (GoodForest.popRun measurable_id top x measurable_const
        (GoodForest.const L))
    ext B hB
    rw [Measure.map_apply (hmeas _ _) hB, Measure.map_apply (hmeas _ _) hB]
    show popLaw N {s | forestObs (popRun top t L₁ s) ∈ B} =
      popLaw N {s | forestObs (popRun top t L₂ s) ∈ B}
    have hΦ : ∀ (L : List (TimedTree X)) (q : ℕ), Measurable fun p : ℝ × PopSources N =>
        forestObs (popRun top (t + p.1) (mergeLineages L (pairAt L.length q).1
          (pairAt L.length q).2 (t + p.1)) p.2) := by
      intro L q
      exact hudson_measurable_forestObs_popRun (Ω := ℝ) ((GoodForest.const L).merge _ _
        (measurable_const.add measurable_id) x) (measurable_const.add measurable_id) top x
    rw [popLaw_setOf_popRun top t (by omega) (by omega) _ (hΦ L₁) hB,
      popLaw_setOf_popRun top t (by omega) (by omega) _ (hΦ L₂) hB, hm, hlen]
    refine lintegral_congr fun w => ?_
    congr 1
    let G : ForestObs X → ℝ≥0∞ := fun o' =>
      if ((t + w : ℝ) : WithTop ℝ) < top then
        popLaw N {s | forestObs (popRun top (t + w) (decodeForest o') s) ∈ B}
      else B.indicator 1 (forestObs L₁)
    have hstep : ∀ L : List (TimedTree X), ValidForest L → L.length = m →
        forestObs L = forestObs L₁ → ∀ q ∈ range (m.choose 2),
        (if ((t + w : ℝ) : WithTop ℝ) < top then
          popLaw N {s | forestObs (popRun top (t + w) (mergeLineages L (pairAt m q).1
            (pairAt m q).2 (t + w)) s) ∈ B}
        else B.indicator 1 (forestObs L)) =
        G (forestObs (mergeLineages L (pairAt m q).1 (pairAt m q).2 (t + w))) := by
      intro L hL hLm hLo q hq
      simp only [G, hLo]
      split_ifs
      · have hp := pairAt_lt (Finset.mem_range.1 hq)
        have hp2 : (pairAt m q).2 < L.length := lt_of_lt_of_eq hp.2 hLm.symm
        have hlenM := length_mergeLineages hp.1 hp2 (t + w)
        have hvM : ValidForest (mergeLineages L (pairAt m q).1 (pairAt m q).2 (t + w)) :=
          (lineageTaxa_mergeLineages_perm hp.1 hp2 (t + w)).nodup_iff.2 hL
        have hdec := decodeForest_spec hvM
        have := congrArg (fun μ : Measure (ForestObs X) => μ B)
          (ih _ (by omega) hlenM (by omega) hvM hdec.1 hdec.2.symm top (t + w))
        simp only [Measure.map_apply (hmeas _ _) hB] at this
        exact this
      · rfl
    rw [Finset.sum_congr rfl (hstep L₁ h₁ hm rfl), Finset.sum_congr rfl (hstep L₂ h₂ hlen h.symm)]
    have e1 := sum_forestObs_mergeLineages h₁ (t + w) G
    have e2 := sum_forestObs_mergeLineages h₂ (t + w) G
    rw [hm] at e1
    rw [hlen] at e2
    rw [e1, e2, h]

/-! ### The law of the coalescent on a forest -/

/-- **The law of the forest left by Kingman's coalescent** at the top `top` of a population, run
from height `t` on a forest with observation `o`, with the sources `popLaw N`. -/
def kLaw (N : ℕ) (t : ℝ) (top : WithTop ℝ) (o : ForestObs X) : Measure (ForestObs X) :=
  (popLaw N).map fun s => forestObs (popRun top t (decodeForest o) s)

instance (N : ℕ) (t : ℝ) (top : WithTop ℝ) (o : ForestObs X) :
    IsProbabilityMeasure (kLaw N t top o) := by
  unfold kLaw
  infer_instance

/-- The law of the coalescent on a forest with distinct taxa and at most `N + 1` trees is `kLaw` of
its observation. -/
theorem kLaw_forestObs {N : ℕ} {L : List (TimedTree X)} (hL : ValidForest L)
    (hN : L.length ≤ N + 1) (top : WithTop ℝ) (t : ℝ) :
    kLaw N t top (forestObs L) = (popLaw N).map fun s => forestObs (popRun top t L s) := by
  have hdec := decodeForest_spec hL
  have hlen : (decodeForest (forestObs L)).length = L.length := by
    rw [← card_forestObs_roots hdec.1, hdec.2, card_forestObs_roots hL]
  exact hudson_popLaw_map_eq _ rfl (hlen ▸ hN) hdec.1 hL hdec.2 top t

/-- The forest after the trees with the taxa sets of `P` coalesce, as a function of the
height. -/
theorem hudson_measurable_merge (o : ForestObs X) (P : Finset (Finset X)) :
    Measurable fun t : ℝ => o.merge P t := by
  refine Measurable.prodMk measurable_const (measurable_pi_iff.2 fun D => ?_)
  simp only [Function.update_apply]
  split_ifs
  · exact measurable_id
  · exact measurable_const

/-- The probability of a measurable set under `kLaw N t top o` is measurable in `t` and `o`. -/
theorem measurable_kLaw_apply [Nonempty X] {α : Type*} [MeasurableSpace α] {N : ℕ} {f : α → ℝ}
    {g : α → ForestObs X} (hf : Measurable f) (hg : Measurable g) (top : WithTop ℝ)
    {B : Set (ForestObs X)} (hB : MeasurableSet B) :
    Measurable fun a => kLaw N (f a) top (g a) B := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have hm := hudson_measurable_forestObs_popRun (Ω := α) (N := N) (GoodForest.decode hg) hf top x
  have : (fun a => kLaw N (f a) top (g a) B) =
      fun a => popLaw N (Prod.mk a ⁻¹'
        {q : α × PopSources N |
          forestObs (popRun top (f q.1) (decodeForest (g q.1)) q.2) ∈ B}) := by
    funext a
    have hma : Measurable fun s : PopSources N =>
        forestObs (popRun top (f a) (decodeForest (g a)) s) :=
      hm.comp measurable_prodMk_left
    rw [kLaw, Measure.map_apply hma hB]
    rfl
  rw [this]
  exact measurable_measure_prodMk_left (hm hB)

/-- `kLaw N t top` is a measurable function of the forest. -/
theorem measurable_kLaw [Nonempty X] (N : ℕ) (t : ℝ) (top : WithTop ℝ) :
    Measurable (kLaw (X := X) N t top) :=
  Measure.measurable_of_measurable_coe _ fun _ hB =>
    measurable_kLaw_apply measurable_const measurable_id top hB

/-! ### The first step against a faster clock -/

/-- **Thinning of exponential laws**, with real rates `0 < a ≤ r`:
`∫ φ dExp(a) = ∫ (a φ(w) + (r - a) ∫ φ(w + w') dExp(a)(w')) / r dExp(r)(w)`. -/
theorem hudson_lintegral_expMeasure_mix {a r : ℝ} (ha : 0 < a) (har : a ≤ r) {φ : ℝ → ℝ≥0∞}
    (hφ : Measurable φ) :
    ∫⁻ w, φ w ∂expMeasure a =
      ∫⁻ w, (ENNReal.ofReal a * φ w + ENNReal.ofReal (r - a) *
        ∫⁻ w', φ (w + w') ∂expMeasure a) / ENNReal.ofReal r ∂expMeasure r := by
  have := isProbabilityMeasure_expMeasure ha
  have hr : 0 < r := ha.trans_le har
  have hr0 : ENNReal.ofReal r ≠ 0 := by simpa using hr
  rcases har.lt_or_eq with har | rfl
  · have hΨ : Measurable fun w => ∫⁻ w', φ (w + w') ∂expMeasure a :=
      (hφ.comp (measurable_fst.add measurable_snd)).lintegral_prod_right'
    have h1 : ENNReal.ofReal (a / r) = ENNReal.ofReal a / ENNReal.ofReal r :=
      ENNReal.ofReal_div_of_pos hr
    have h2 : ENNReal.ofReal (1 - a / r) = ENNReal.ofReal (r - a) / ENNReal.ofReal r := by
      rw [← ENNReal.ofReal_div_of_pos hr]
      congr 1
      field_simp
    rw [lintegral_expMeasure_eq_mix ha har hφ, h1, h2]
    simp_rw [ENNReal.add_div, ENNReal.mul_div_right_comm]
    rw [lintegral_add_left (hφ.const_mul _), lintegral_const_mul _ hφ,
      lintegral_const_mul _ hΨ]
  · simp only [sub_self, ENNReal.ofReal_zero, zero_mul, add_zero]
    refine lintegral_congr fun w => ?_
    rw [mul_comm, ENNReal.mul_div_cancel_right hr0 ENNReal.ofReal_ne_top]

/-- **The first step of Kingman's coalescent on a forest**: with `m ≥ 2` trees, after an
exponential time of rate `C(m, 2)`, if it comes before the top, a uniformly chosen pair of trees
coalesces and the coalescent goes on; otherwise the forest leaves the population unchanged. -/
theorem kLaw_apply_eq_lintegral_rate [Nonempty X] {N : ℕ} {L : List (TimedTree X)}
    (hL : ValidForest L) (hN : L.length ≤ N + 1) (h2 : 2 ≤ L.length) (top : WithTop ℝ) (t : ℝ)
    {B : Set (ForestObs X)} (hB : MeasurableSet B) :
    kLaw N t top (forestObs L) B = ∫⁻ w, (if ((t + w : ℝ) : WithTop ℝ) < top then
        (∑ P ∈ (forestObs L).1.1.powersetCard 2,
          kLaw N (t + w) top ((forestObs L).merge P (t + w)) B) /
          ((L.length.choose 2 : ℕ) : ℝ≥0∞)
      else B.indicator 1 (forestObs L)) ∂expMeasure ((L.length.choose 2 : ℕ) : ℝ) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  set o := forestObs L with ho
  set c := L.length.choose 2 with hc
  have hc0 : 0 < c := Nat.choose_pos h2
  have hmeas : ∀ (t' : ℝ) (M : List (TimedTree X)),
      Measurable fun s : PopSources N => forestObs (popRun top t' M s) := fun t' M =>
    GoodForest.measurable_forestObs (GoodForest.popRun measurable_id top x measurable_const
      (GoodForest.const M))
  have hΦ : ∀ q : ℕ, Measurable fun p : ℝ × PopSources N =>
      forestObs (popRun top (t + p.1) (mergeLineages L (pairAt L.length q).1
        (pairAt L.length q).2 (t + p.1)) p.2) := fun q =>
    hudson_measurable_forestObs_popRun (Ω := ℝ) ((GoodForest.const L).merge _ _
      (measurable_const.add measurable_id) x) (measurable_const.add measurable_id) top x
  rw [ho, kLaw_forestObs hL hN, Measure.map_apply (hmeas _ _) hB]
  rw [show popLaw N ((fun s => forestObs (popRun top t L s)) ⁻¹' B) =
    popLaw N {s | forestObs (popRun top t L s) ∈ B} from rfl,
    popLaw_setOf_popRun top t h2 hN (fun M => forestObs M) hΦ hB]
  refine lintegral_congr fun w => ?_
  split_ifs with hw
  · congr 1
    have hq : ∀ q ∈ range c, popLaw N {s | forestObs (popRun top (t + w) (mergeLineages L
        (pairAt L.length q).1 (pairAt L.length q).2 (t + w)) s) ∈ B} =
        kLaw N (t + w) top (forestObs (mergeLineages L (pairAt L.length q).1
          (pairAt L.length q).2 (t + w))) B := by
      intro q hq
      have hp := pairAt_lt (Finset.mem_range.1 hq)
      have hv := (lineageTaxa_mergeLineages_perm hp.1 hp.2 (t + w)).nodup_iff.2 hL
      rw [kLaw_forestObs hv (by rw [length_mergeLineages hp.1 hp.2]; omega),
        Measure.map_apply (hmeas _ _) hB]
      rfl
    rw [Finset.sum_congr rfl hq]
    exact sum_forestObs_mergeLineages hL (t + w) (fun o' => kLaw N (t + w) top o' B)
  · exact sum_range_const_div hc0.ne' _

/-- From a height at or above the top, the forest leaves the population unchanged. -/
theorem kLaw_of_not_lt [Nonempty X] {N : ℕ} {L : List (TimedTree X)} (hL : ValidForest L)
    (hN : L.length ≤ N + 1) (top : WithTop ℝ) {t : ℝ} (ht : ¬ ((t : WithTop ℝ) < top)) :
    kLaw N t top (forestObs L) = Measure.dirac (forestObs L) := by
  by_cases h2 : 2 ≤ L.length
  · ext B hB
    have hcR : (0 : ℝ) < ((L.length.choose 2 : ℕ) : ℝ) := by exact_mod_cast Nat.choose_pos h2
    have := isProbabilityMeasure_expMeasure hcR
    rw [kLaw_apply_eq_lintegral_rate hL hN h2 top t hB, Measure.dirac_apply' _ hB,
      lintegral_congr_ae (g := fun _ => B.indicator 1 (forestObs L)) ?_, lintegral_const,
      measure_univ, mul_one]
    filter_upwards [ae_nonneg_expMeasure ((L.length.choose 2 : ℕ) : ℝ)] with w hw
    rw [ite_eq_right]
    intro h
    exact ht (lt_of_le_of_lt (WithTop.coe_le_coe.2 (by linarith)) h)
  · rw [kLaw_forestObs hL hN]
    have e : (fun s : PopSources N => forestObs (popRun top t L s)) =
        fun _ => forestObs L := by
      funext s
      rw [popRun_of_length_le_one top t (by omega)]
    rw [e, Measure.map_const, measure_univ, one_smul]

/-- **The first step of Kingman's coalescent on a forest, against a clock of rate `λ`**: with
`m ≥ 2` trees and `λ ≥ C(m, 2)`, after an exponential time of rate `λ`, if it comes before the top,
each pair of trees coalesces with probability `1 / λ`, and with probability `(λ - C(m, 2)) / λ`
nothing happens and the coalescent starts again. -/
theorem kLaw_eq_lintegral [Nonempty X] {N : ℕ} {L : List (TimedTree X)} (hL : ValidForest L)
    (hN : L.length ≤ N + 1) (h2 : 2 ≤ L.length) (top : WithTop ℝ) (t : ℝ)
    {B : Set (ForestObs X)} (hB : MeasurableSet B) {lam : ℝ}
    (hlam : ((L.length.choose 2 : ℕ) : ℝ) ≤ lam) :
    kLaw N t top (forestObs L) B = ∫⁻ w, (if ((t + w : ℝ) : WithTop ℝ) < top then
        (∑ P ∈ (forestObs L).1.1.powersetCard 2,
          kLaw N (t + w) top ((forestObs L).merge P (t + w)) B +
          ENNReal.ofReal (lam - (L.length.choose 2 : ℕ)) * kLaw N (t + w) top (forestObs L) B) /
          ENNReal.ofReal lam
      else B.indicator 1 (forestObs L)) ∂expMeasure lam := by
  set o := forestObs L with ho
  set c := L.length.choose 2 with hc
  have hc0 : 0 < c := Nat.choose_pos h2
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc0
  have hlam0 : 0 < lam := hcR.trans_le hlam
  have hc0' : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc0.ne'
  let ψ : ℝ → ℝ≥0∞ := fun s => if (s : WithTop ℝ) < top then
    (∑ P ∈ o.1.1.powersetCard 2, kLaw N s top (o.merge P s) B) / (c : ℝ≥0∞)
    else B.indicator 1 o
  have hψ : Measurable ψ := by
    refine Measurable.ite (measurableSet_coe_lt_top measurable_id top) ?_ measurable_const
    refine Measurable.div_const (Finset.measurable_sum _ fun P _ => ?_) _
    exact measurable_kLaw_apply measurable_id (hudson_measurable_merge o P) top hB
  have hA : ∀ t', kLaw N t' top o B = ∫⁻ w, ψ (t' + w) ∂expMeasure (c : ℝ) := fun t' =>
    kLaw_apply_eq_lintegral_rate hL hN h2 top t' hB
  have hK : ∀ w', ¬ (((t + w' : ℝ) : WithTop ℝ) < top) →
      kLaw N (t + w') top o B = B.indicator 1 o := by
    intro w' hw'
    rw [ho, kLaw_of_not_lt hL hN top hw', Measure.dirac_apply' _ hB]
  rw [hA t, hudson_lintegral_expMeasure_mix (φ := fun w => ψ (t + w)) hcR hlam
    (hψ.comp (measurable_const_add t))]
  refine lintegral_congr fun w => ?_
  have hint : ∫⁻ w', ψ (t + (w + w')) ∂expMeasure (c : ℝ) = kLaw N (t + w) top o B := by
    rw [hA (t + w)]
    simp_rw [add_assoc]
  rw [hint]
  by_cases hw : ((t + w : ℝ) : WithTop ℝ) < top
  · rw [ite_eq_left hw]
    simp only [ψ, ite_eq_left hw]
    rw [ENNReal.ofReal_natCast, ENNReal.mul_div_cancel hc0' (ENNReal.natCast_ne_top c)]
  · rw [ite_eq_right hw, hK w hw]
    simp only [ψ, ite_eq_right hw]
    rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by linarith), add_sub_cancel,
      mul_comm, ENNReal.mul_div_cancel_right (by simpa using hlam0) ENNReal.ofReal_ne_top]

end Caster.Hudson
