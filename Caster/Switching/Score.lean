module

public import Caster.Switching.Rules

/-!
# Scores: the law of large numbers in the converse direction, and quartet supports

* `tendsto_prob_sum_pos`: for independent, identically distributed units and a bounded measurable
  function `F` of a unit with positive expectation, the probability that the sum of `F` over the
  first `k` units is positive tends to one (the strong law of large numbers, as in
  `consistent_of_quartetGaps`).
* `quartetSupport_eq_sum_sets`: the quartet support of a tree is the sum, over the sets of four
  taxa, of the weights of its quartet trees on them; `sum_treesOn_displays`: for a binary tree,
  this is the weight of its quartet tree; `sum_treesOn_sub_eq_zero`: two trees with the same
  traces on a set of four taxa display the same quartet tree there.
* `isQuartetSymmetric_nodropWeight`, `isQuartetSymmetric_groupedWeight`: the weights read on whole
  columns are symmetric under the relabellings that fix a quartet tree.
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory Filter Topology Phylogenetics

namespace Caster

/-! ### The strong law -/

/-- **The law of large numbers for a positive mean**: if the units are independent with law `μ`
and `F` is a bounded measurable function of a unit with positive expectation, then the
probability that `Σ_{i < k} F(g i) > 0` tends to one. -/
theorem tendsto_prob_sum_pos {E : Type*} [MeasurableSpace E] {μ : Measure E}
    [IsProbabilityMeasure μ] {F : E → ℝ} (hFm : Measurable F) {C : ℝ} (hC : ∀ e, |F e| ≤ C)
    (hpos : 0 < ∫ e, F e ∂μ) :
    Tendsto (fun k => Measure.infinitePi (fun _ : ℕ => μ) {g | 0 < ∑ i ∈ range k, F (g i)})
      atTop (𝓝 1) := by
  set P := Measure.infinitePi (fun _ : ℕ => μ)
  have hFi : Integrable F μ := Integrable.of_bound hFm.aestronglyMeasurable C
    (ae_of_all _ fun e => by rw [Real.norm_eq_abs]; exact hC e)
  have hind : iIndepFun (fun i (g : ℕ → E) => F (g i)) P :=
    iIndepFun_infinitePi (P := fun _ : ℕ => μ) (X := fun _ => F) fun _ => hFm
  have hmp : ∀ i, MeasurePreserving (fun g : ℕ → E => g i) P μ := fun i =>
    measurePreserving_eval_infinitePi (fun _ : ℕ => μ) i
  have hident : ∀ i, IdentDistrib (fun g : ℕ → E => F (g i)) (fun g => F (g 0)) P P := by
    intro i
    refine ⟨(hFm.comp (hmp i).measurable).aemeasurable,
      (hFm.comp (hmp 0).measurable).aemeasurable, ?_⟩
    change Measure.map (F ∘ fun g : ℕ → E => g i) P = Measure.map (F ∘ fun g => g 0) P
    rw [← Measure.map_map hFm (hmp i).measurable, ← Measure.map_map hFm (hmp 0).measurable,
      (hmp i).map_eq, (hmp 0).map_eq]
  have hint0 : Integrable (fun g : ℕ → E => F (g 0)) P :=
    (hmp 0).integrable_comp_of_integrable hFi
  have hslln := strong_law_ae_real (fun i (g : ℕ → E) => F (g i)) hint0
    (fun i j hij => hind.indepFun hij) hident
  have hmean : ∫ g, F (g 0) ∂P = ∫ e, F e ∂μ := by
    rw [← integral_map (hmp 0).measurable.aemeasurable hFm.aestronglyMeasurable,
      (hmp 0).map_eq]
  refine Astral.tendsto_measure_of_ae_eventually ?_
  filter_upwards [hslln] with g hg
  rw [hmean] at hg
  filter_upwards [hg.eventually (lt_mem_nhds hpos), eventually_gt_atTop 0] with k hk hk0
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk0
  exact (div_pos_iff_of_pos_right hkpos).1 hk

/-! ### Quartet supports -/

variable {X : Type*} [Fintype X] [DecidableEq X]

open scoped Classical in
/-- The quartet support of `T` is the sum, over the sets of four taxa, of the weights of the
quartet trees on them that `T` displays. -/
theorem quartetSupport_eq_sum_sets (w : QuartetTree X → ℝ) (T : Finset (Finset X)) :
    quartetSupport w T = ∑ q ∈ (univ : Finset X).powersetCard 4,
      ∑ s ∈ treesOn q, if Displays T s then w s else 0 := by
  unfold quartetSupport treesOn
  symm
  exact Finset.sum_fiberwise_of_maps_to (g := QuartetTree.taxa)
    (fun s _ => by simp [mem_powersetCard, s.card_taxa]) _

open scoped Classical in
/-- On a set of four taxa, a binary tree displays exactly one quartet tree `s₀`: the sum of the
weights of the quartet trees it displays there is the weight of `s₀`. -/
theorem sum_treesOn_displays {T : Finset (Finset X)} (hT : IsBinaryTree T) (w : QuartetTree X → ℝ)
    {q : Finset X} {s₀ : QuartetTree X} (hs₀ : s₀.taxa = q) (hd : Displays T s₀) :
    ∑ s ∈ treesOn q, (if Displays T s then w s else 0) = w s₀ := by
  have hq : q.card = 4 := hs₀ ▸ s₀.card_taxa
  have hmem : s₀ ∈ treesOn q := mem_filter.2 ⟨mem_univ _, hs₀⟩
  obtain ⟨t, -, ht⟩ := existsUnique_displays hT hq
  rw [sum_eq_single_of_mem s₀ hmem fun s hs hne => ?_, ite_eq_left hd]
  rw [ite_eq_right]
  intro hds
  exact hne ((ht s ⟨hs, hds⟩).trans (ht s₀ ⟨hmem, hd⟩).symm)

open scoped Classical in
/-- Two trees with the same traces on a set of four taxa display the same quartet trees there. -/
theorem sum_treesOn_sub_eq_zero {T S : Finset (Finset X)} (w : QuartetTree X → ℝ) {q : Finset X}
    (h : T.image (· ∩ q) = S.image (· ∩ q)) :
    ∑ s ∈ treesOn q, ((if Displays T s then w s else 0) - if Displays S s then w s else 0) = 0 := by
  refine sum_eq_zero fun s hs => ?_
  have hq : s.taxa = q := (mem_filter.1 hs).2
  have hiff : Displays T s ↔ Displays S s := by
    have key : ∀ U : Finset (Finset X), Displays U s ↔ ∃ B ∈ U.image (· ∩ q), B ∈ s.val := by
      intro U
      unfold Displays
      rw [hq]
      constructor
      · rintro ⟨A, hA, hAs⟩
        exact ⟨A ∩ q, mem_image_of_mem _ hA, hAs⟩
      · rintro ⟨B, hB, hBs⟩
        obtain ⟨A, hA, rfl⟩ := mem_image.1 hB
        exact ⟨A, hA, hBs⟩
    rw [key T, key S, h]
  by_cases hd : Displays T s
  · rw [ite_eq_left hd, ite_eq_left (hiff.1 hd), sub_self]
  · rw [ite_eq_right hd, ite_eq_right (mt hiff.2 hd), sub_self]

/-! ### Symmetry of the weights -/

theorem isQuartetSymmetric_summedWeight (π : Nucleotide → ℝ) :
    IsQuartetSymmetric (summedWeight π) := by
  obtain ⟨s1, s2, s3⟩ := isQuartetSymmetric_lmWeight classRY (piR π * piY π)
  obtain ⟨t1, t2, t3⟩ := isQuartetSymmetric_lmWeight classWS ((π .A + π .T) * (π .C + π .G))
  obtain ⟨u1, u2, u3⟩ := isQuartetSymmetric_lmWeight classMK ((π .A + π .C) * (π .G + π .T))
  refine ⟨fun xa xb xc xd => ?_, fun xa xb xc xd => ?_, fun xa xb xc xd => ?_⟩ <;>
    simp only [summedWeight, lm1Weight, lm2Weight, lm3Weight]
  · rw [s1, t1, u1]
  · rw [s2, t2, u2]
  · rw [s3, t3, u3]

omit [DecidableEq X] in
theorem isQuartetSymmetric_nodropWeight (π : Nucleotide → ℝ) (m : X → Nucleotide × Nucleotide) :
    IsQuartetSymmetric (nodropWeight π m) := by
  unfold nodropWeight
  split_ifs
  · exact isQuartetSymmetric_lmWeight _ _
  · exact isQuartetSymmetric_summedWeight π

omit [DecidableEq X] in
theorem isQuartetSymmetric_groupedWeight (π : Nucleotide → ℝ) (m : X → Nucleotide × Nucleotide) :
    IsQuartetSymmetric (groupedWeight π m) := by
  unfold groupedWeight
  split_ifs
  · exact isQuartetSymmetric_lmWeight _ _
  · exact isQuartetSymmetric_summedWeight π
  · exact ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

end Caster
