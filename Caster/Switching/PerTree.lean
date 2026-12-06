module

public import Caster.Switching.Degenerate

/-!
# Expected weights on one gene tree near the degenerate law

On a gene tree whose leaves other than `a` and `d` have long pendant edges and whose path between
`a` and `d` is short, the JC69 law of a site is close to the degenerate law
(`treePatternProb_close`), so the expectation of a bounded weight of a pair of sites is close to
its degenerate expectation (`treePair_expect_ge`).

* `exp_le_of_ge`: `e^{-4ℓ/3} ≤ 10⁻⁵` when `ℓ ≥ 500`.
* `treePair_expect_ge`: the expectation on the tree is at least the degenerate expectation minus
  `2 K (Σ 2 e^{-4ℓ/3} + 8/3 · path length)`.
* `nodropWeight_abs_le`, `groupedWeight_abs_le`: the weights with the uniform frequencies are
  bounded by `6`.
* `degExpect_nodrop_one`: the degenerate expectation of the switching weights on one quartet,
  `1/256` in favour of `ad|bc` against `ab|cd`.
-/

@[expose] public noncomputable section

open Finset Phylogenetics Phylogenetics.Nucleotide

namespace Caster

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- `e^{-4ℓ/3} ≤ 10⁻⁵` for `ℓ ≥ 500`. -/
theorem exp_le_of_ge {ℓ : ℝ} (hℓ : 500 ≤ ℓ) : Real.exp (-(4 / 3) * ℓ) ≤ 1 / 10 ^ 5 := by
  have hx : 0 ≤ 4 / 3 * ℓ := by positivity
  have h1 := Real.quadratic_le_exp_of_nonneg hx
  have h2 : (10 : ℝ) ^ 5 ≤ Real.exp (4 / 3 * ℓ) := by nlinarith
  have e : -(4 / 3) * ℓ = -(4 / 3 * ℓ) := by ring
  rw [e, Real.exp_neg, one_div]
  exact inv_anti₀ (by positivity) h2

/-- **The expectation on a tree near the degenerate law.** For a hierarchy with nonnegative
lengths, positive pendant lengths for the leaves other than `a` and `d`, and a function `f` of a
pair of columns bounded by `K`, the expectation of `f` under two independent JC69 sites on the
tree is at least its degenerate expectation minus `2 K` times the total variation bound of
`treePatternProb_close`. -/
theorem treePair_expect_ge [Nonempty X] {H : Finset (Finset X)} (hH : IsHierarchy H)
    {len : Finset X → ℝ} (hnn : ∀ A ∈ H, A ≠ univ → 0 ≤ len A) {a d : X} (had : a ≠ d)
    (hpos : ∀ y, y ≠ a → y ≠ d → 0 < len {y}) (f : (X → Nucleotide × Nucleotide) → ℝ)
    {K : ℝ} (hf : ∀ m, |f m| ≤ K) :
    ∑ m, degLaw a d (fun i => (m i).1) * degLaw a d (fun i => (m i).2) * f m -
        2 * K * (∑ y ∈ univ.filter (fun y => y ≠ a ∧ y ≠ d),
            2 * Real.exp (-(4 / 3) * len {y}) + 8 / 3 * ∑ C ∈ pathEdges H a d, len C) ≤
      ∑ m, treePairProb H len uniformFreq jc69Rate m * f m := by
  have hK : 0 ≤ K := (abs_nonneg _).trans (hf fun _ => (A, A))
  have h0 := cons_treePatternProb_nonneg (π := uniformFreq) hnn
    (fun _ => by norm_num [uniformFreq]) sw_isRateMatrix_jc69
  have h1 := cons_treePatternProb_sum (len := len) hH sw_isRateMatrix_jc69 sw_isStationary_jc69
    sw_sum_uniformFreq
  have hc := pairExpect_close h0 h1 (degLaw_nonneg a d) (degLaw_sum a d) f hf
  have htv := treePatternProb_close hH hnn had hpos
  have : ∑ m, treePairProb H len uniformFreq jc69Rate m * f m =
      ∑ m, treePatternProb H len uniformFreq jc69Rate (fun i => (m i).1) *
        treePatternProb H len uniformFreq jc69Rate (fun i => (m i).2) * f m := rfl
  rw [this]
  have hmul := mul_le_mul_of_nonneg_left htv (by positivity : (0 : ℝ) ≤ 2 * K)
  have := (abs_le.1 hc).1
  linarith

omit [DecidableEq X] in
/-- The switching weights with the uniform frequencies are bounded by `6`. -/
theorem nodropWeight_abs_le (m : X → Nucleotide × Nucleotide) (xa xb xc xd) :
    |nodropWeight uniformFreq m xa xb xc xd| ≤ 6 := by
  obtain ⟨-, -, b1, b2, b3⟩ := weights_bounded isPosDistribution_uniformFreq
  unfold nodropWeight summedWeight
  split_ifs
  · linarith [b1 xa xb xc xd]
  · calc |lm1Weight uniformFreq xa xb xc xd + lm2Weight uniformFreq xa xb xc xd +
          lm3Weight uniformFreq xa xb xc xd|
        ≤ |lm1Weight uniformFreq xa xb xc xd| + |lm2Weight uniformFreq xa xb xc xd| +
          |lm3Weight uniformFreq xa xb xc xd| := abs_add_three _ _ _
      _ ≤ 2 + 2 + 2 := add_le_add_three (b1 _ _ _ _) (b2 _ _ _ _) (b3 _ _ _ _)
      _ = 6 := by norm_num

omit [DecidableEq X] in
/-- The grouped weights with the uniform frequencies are bounded by `6`. -/
theorem groupedWeight_abs_le (m : X → Nucleotide × Nucleotide) (xa xb xc xd) :
    |groupedWeight uniformFreq m xa xb xc xd| ≤ 6 := by
  obtain ⟨-, -, b1, b2, b3⟩ := weights_bounded isPosDistribution_uniformFreq
  unfold groupedWeight summedWeight
  split_ifs
  · linarith [b1 xa xb xc xd]
  · calc |lm1Weight uniformFreq xa xb xc xd + lm2Weight uniformFreq xa xb xc xd +
          lm3Weight uniformFreq xa xb xc xd|
        ≤ |lm1Weight uniformFreq xa xb xc xd| + |lm2Weight uniformFreq xa xb xc xd| +
          |lm3Weight uniformFreq xa xb xc xd| := abs_add_three _ _ _
      _ ≤ 2 + 2 + 2 := add_le_add_three (b1 _ _ _ _) (b2 _ _ _ _) (b3 _ _ _ _)
      _ = 6 := by norm_num
  · simp

/-- The degenerate expectation of one quartet of the switching weights: `ad|bc` gets `1/256`
more than `ab|cd`. -/
theorem degExpect_nodrop_one :
    ∑ m, degLaw (0 : Fin 5) 3 (fun i => (m i).1) * degLaw 0 3 (fun i => (m i).2) *
        (nodropWeight uniformFreq m (m 0) (m 3) (m 1) (m 2) -
          nodropWeight uniformFreq m (m 0) (m 1) (m 2) (m 3)) = 1 / 256 := by
  rw [degExpect_eq, card_agreeSet_five]
  have h : ∀ u v : Fin 5 → Nucleotide,
      nodropWeight uniformFreq (fun i => (u i, v i)) (u 0, v 0) (u 3, v 3) (u 1, v 1) (u 2, v 2) -
        nodropWeight uniformFreq (fun i => (u i, v i)) (u 0, v 0) (u 1, v 1) (u 2, v 2)
          (u 3, v 3) = ((nodropInt 0 3 1 2 u v - nodropInt 0 1 2 3 u v : ℤ) : ℝ) := fun u v => by
    rw [nodropWeight_uniform, nodropWeight_uniform]
    push_cast
    ring
  simp_rw [h, ← Int.cast_sum]
  have hsum : ∑ u ∈ agreeSet (0 : Fin 5) 3, ∑ v ∈ agreeSet (0 : Fin 5) 3,
      (nodropInt 0 3 1 2 u v - nodropInt 0 1 2 3 u v) = 256 := by
    simp only [sum_sub_distrib, sum_nodropInt, pairSum_eq]
    unfold agreeSet
    decide +kernel
  rw [hsum]
  norm_num

end Caster
