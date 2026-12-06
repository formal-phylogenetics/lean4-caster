module

public import Caster.Consistency
public import Caster.Basic.MeasureTheory.CloseLaws

/-!
# Consistency with linked sites (supplementary p. S5, the Hudson coalescent)

Zhang, Nielsen, Mirarab (2025), main text p. 8: "While the model assumes independence of sites
(pairs) per gene, we use all sites of the alignment in practice. This is justified since CASTER can
be shown statistically consistent under the Hudson coalescent model"; supplementary p. S5: "It can
be proved that CASTER is statistically consistent under the Hudson coalescent model. We omit a
formal proof, which can follow a simple idea. We can divide `k` sites into `⌊√k⌋` bins in a
round-robin manner ... As `k → +∞`, sites in each bin are at linkage equilibrium (when
`⌊√k⌋ → +∞`) and therefore follow our assumed model. Thus, maximizing Eq. S4 with respect to sites
in any bin creates a statistically consistent estimator ... It follows that maximizing Eq. S4 with
respect to sites in all bins is also statistically consistent."

The sketch rests on two properties of the sites of a genome under the Hudson coalescent: each site
has the law of one gene of Theorem 1 (its genealogy is a gene tree of the multispecies coalescent),
and sites far apart are at linkage equilibrium (the joint law of two sites tends to the product of
their laws as their distance grows). This file proves the reduction: under these two properties,
the score is consistent.

* `IsLinked`: a genome of `k` sites, for each `k`, whose sites have the law of one site and whose
  pairs of sites at distance `d` are within `δ d` of independence, `δ d → 0`.
* `IsLinkedFamily`: the same for units whose laws may differ, from one unit to another and from
  one length of the genome to another.
* `consistent_of_linked_family` (`supp:hudson`): for unit data in any measurable space, with a
  bounded measurable weight for each quartet tree and premise 3 of Theorem 1 with a margin
  uniform over the units, the probability that the species tree is the only binary tree of
  largest score tends to one. The proof is a second-moment argument on all the units (Chebyshev's
  inequality) in place of the paper's bins.
* `consistent_of_linked_weights`: the same for units with one law, under which premise 3 holds.
* `consistent_of_linked`: the same for the data of one gene of Theorem 1 (CASTER-site), with
  premise 3 from `premise3_site`.
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory Filter Topology Phylogenetics Wastral
open scoped Classical ENNReal

namespace Caster

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **Linked sites**: for each length `k`, a law `G k` of the data of `k` sites along a genome, each
site with the law `μ` of one gene, and the joint law of any two sites at distance `d` within `δ d`
of the product of their laws on every measurable set, with `δ d → 0` as `d → ∞`. -/
structure IsLinked {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (G : ∀ k : ℕ, Measure (Fin k → E)) (δ : ℕ → ℝ) : Prop where
  probability : ∀ k, IsProbabilityMeasure (G k)
  marginal : ∀ k (i : Fin k), (G k).map (fun g => g i) = μ
  equilibrium : ∀ k (i j : Fin k), i ≠ j → ∀ s : Set (E × E), MeasurableSet s →
    |((G k).map (fun g => (g i, g j)) s).toReal - (μ.prod μ s).toReal| ≤ δ (Nat.dist i j)
  tendsto : Tendsto δ atTop (𝓝 0)

/-- **Linked units of varying laws**: for each length `k`, a law `G k` of the data of `k` units
along a genome, the unit `i` with the law `μ k i`, and the joint law of any two units at distance
`d` within `δ d` of the product of their laws on every measurable set, with `δ d → 0` as
`d → ∞`. -/
structure IsLinkedFamily {E : Type*} [MeasurableSpace E] (μ : ∀ k : ℕ, Fin k → Measure E)
    (G : ∀ k : ℕ, Measure (Fin k → E)) (δ : ℕ → ℝ) : Prop where
  probability : ∀ k, IsProbabilityMeasure (G k)
  marginal : ∀ k (i : Fin k), (G k).map (fun g => g i) = μ k i
  equilibrium : ∀ k (i j : Fin k), i ≠ j → ∀ s : Set (E × E), MeasurableSet s →
    |((G k).map (fun g => (g i, g j)) s).toReal - ((μ k i).prod (μ k j) s).toReal| ≤
      δ (Nat.dist i j)
  tendsto : Tendsto δ atTop (𝓝 0)

/-- Sites of one law are units whose laws are all that law. -/
theorem IsLinked.isLinkedFamily {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {G : ∀ k : ℕ, Measure (Fin k → E)} {δ : ℕ → ℝ} (hG : IsLinked μ G δ) :
    IsLinkedFamily (fun _ _ => μ) G δ :=
  ⟨hG.probability, hG.marginal, hG.equilibrium, hG.tendsto⟩

/-! ### Helpers -/

/-- Each distance `d < k` between two of `k` sites occurs at most twice from a given site. -/
private theorem linkage_sum_dist_le {k : ℕ} (f : ℕ → ℝ) (hf : ∀ d, 0 ≤ f d) (i : Fin k) :
    ∑ j : Fin k, f (Nat.dist i j) ≤ 2 * ∑ d ∈ range k, f d := by
  rw [← sum_filter_add_sum_filter_not univ (fun j : Fin k => (j : ℕ) ≤ i), two_mul]
  have hle : ∀ (A : Finset (Fin k)) (g : Fin k → ℕ), Set.InjOn g A → (∀ j ∈ A, g j < k) →
      ∑ j ∈ A, f (g j) ≤ ∑ d ∈ range k, f d := fun A g hg hlt => by
    rw [← sum_image hg]
    exact sum_le_sum_of_subset_of_nonneg
      (fun d hd => by obtain ⟨j, hj, rfl⟩ := mem_image.1 hd; exact mem_range.2 (hlt j hj))
      (fun d _ _ => hf d)
  refine add_le_add ?_ ?_
  · calc ∑ j ∈ univ.filter (fun j : Fin k => (j : ℕ) ≤ i), f (Nat.dist i j)
        = ∑ j ∈ univ.filter (fun j : Fin k => (j : ℕ) ≤ i), f (i - j) :=
          sum_congr rfl fun j hj => by
            have := (mem_filter.1 hj).2
            rw [Nat.dist, Nat.sub_eq_zero_of_le this, add_zero]
      _ ≤ _ := hle _ _ (fun j hj j' hj' h => by
            have h1 := (mem_filter.1 hj).2; have h2 := (mem_filter.1 hj').2
            exact Fin.ext (by omega))
          (fun j _ => by have := i.2; omega)
  · calc ∑ j ∈ univ.filter (fun j : Fin k => ¬ (j : ℕ) ≤ i), f (Nat.dist i j)
        = ∑ j ∈ univ.filter (fun j : Fin k => ¬ (j : ℕ) ≤ i), f (j - i) :=
          sum_congr rfl fun j hj => by
            have := (mem_filter.1 hj).2
            rw [Nat.dist, Nat.sub_eq_zero_of_le (by omega), zero_add]
      _ ≤ _ := hle _ _ (fun j hj j' hj' h => by
            have h1 := (mem_filter.1 hj).2; have h2 := (mem_filter.1 hj').2
            exact Fin.ext (by omega))
          (fun j _ => by have := j.2; omega)

/-- **The second-moment bound.** Let `k` units have pairwise laws within `δ` of independence
(`IsLinkedFamily`), and let `D` be a bounded measurable function of a unit whose expectation `m i`
under the law of each unit `i` is at least `η > 0`. The centred sum `S = ∑ (D (g i) - m i)` has
`E[S²] ≤ k M² + 4 M² k ∑_{d < k} |δ d|` (`M` bounding `|D - m i|`): the covariance of two units
at distance `d ≥ 1` is the difference of the expectations of a bounded function under their joint
law and under the product of their laws, at most `2 M² |δ d|`. Since `∑ m i ≥ k η`, by
Chebyshev's inequality and Cesàro's lemma the probability that `∑ D (g i) ≤ 0` tends to zero. -/
private theorem linkage_tendsto_measure_sum_nonpos {E : Type*} [MeasurableSpace E]
    {μ : ∀ k : ℕ, Fin k → Measure E} {G : ∀ k : ℕ, Measure (Fin k → E)} {δ : ℕ → ℝ}
    (hG : IsLinkedFamily μ G δ) {D : E → ℝ} (hD : Measurable D) {M : ℝ} (hM : ∀ e, |D e| ≤ M)
    {η : ℝ} (hη : 0 < η) (hpos : ∀ k (i : Fin k), η ≤ ∫ e, D e ∂(μ k i)) :
    Tendsto (fun k => G k {g | ∑ i, D (g i) ≤ 0}) atTop (𝓝 0) := by
  have hprob : ∀ k (i : Fin k), IsProbabilityMeasure (μ k i) := fun k i => by
    have := hG.probability k
    rw [← hG.marginal k i]
    infer_instance
  have hDint : ∀ k (i : Fin k), Integrable D (μ k i) := fun k i => by
    have := hprob k i
    exact Integrable.of_bound hD.aestronglyMeasurable M (ae_of_all _ hM)
  have hmM : ∀ k (i : Fin k), |∫ e, D e ∂(μ k i)| ≤ M := fun k i => by
    have := hprob k i
    have := norm_integral_le_of_norm_le_const (μ := μ k i) (f := D) (C := M) (ae_of_all _ hM)
    rwa [probReal_univ, mul_one, Real.norm_eq_abs] at this
  have hηM : η ≤ M := (hpos 1 0).trans ((le_abs_self _).trans (hmM 1 0))
  set M₃ : ℝ := 2 * M with hM₃_def
  have hM₃ : 0 ≤ M₃ := by linarith
  have hfin : ∀ k (A : Set (Fin k → E)), G k A ≠ ∞ := fun k A => by
    have := hG.probability k
    exact measure_ne_top _ _
  have hbound : ∀ k : ℕ, 0 < k → (G k).real {g | ∑ i, D (g i) ≤ 0} ≤
      M₃ ^ 2 / η ^ 2 * (k : ℝ)⁻¹ +
        4 * M₃ ^ 2 / η ^ 2 * ((k : ℝ)⁻¹ * ∑ d ∈ range k, |δ d|) := by
    intro k hk
    have := hG.probability k
    set m : Fin k → ℝ := fun i => ∫ e, D e ∂(μ k i) with hm
    set h₀ : Fin k → E → ℝ := fun i e => D e - m i with hh₀
    have hh₀m : ∀ i, Measurable (h₀ i) := fun i => hD.sub_const (m i)
    have hh₀M : ∀ i e, |h₀ i e| ≤ M₃ := fun i e => by
      have h1 := hM e
      have h2 := hmM k i
      rw [abs_le] at h1 h2 ⊢
      simp only [hh₀, hm]
      constructor <;> linarith
    have hh₀int : ∀ i, ∫ e, h₀ i e ∂(μ k i) = 0 := fun i => by
      have := hprob k i
      simp only [hh₀]
      rw [integral_sub (hDint k i) (integrable_const _), integral_const, probReal_univ,
        one_smul, sub_self]
    have hcoord : ∀ i : Fin k, Measurable fun g : Fin k → E => h₀ i (g i) := fun i =>
      (hh₀m i).comp (measurable_pi_apply i)
    have hprod_int : ∀ i j : Fin k,
        Integrable (fun g : Fin k → E => h₀ i (g i) * h₀ j (g j)) (G k) := fun i j =>
      Integrable.of_bound ((hcoord i).mul (hcoord j)).aestronglyMeasurable (M₃ * M₃)
        (ae_of_all _ fun g => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hh₀M _ _) (hh₀M _ _) (abs_nonneg _) hM₃)
    have hcov : ∀ i j : Fin k, ∫ g, h₀ i (g i) * h₀ j (g j) ∂(G k) ≤
        M₃ ^ 2 * (if i = j then 1 else 0) + 2 * M₃ ^ 2 * |δ (Nat.dist i j)| := by
      intro i j
      have hδ := abs_nonneg (δ (Nat.dist i j))
      by_cases hij : i = j
      · subst hij
        have := norm_integral_le_of_norm_le_const (μ := G k)
          (f := fun g => h₀ i (g i) * h₀ i (g i)) (C := M₃ * M₃) (ae_of_all _ fun g => by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (hh₀M _ _) (hh₀M _ _) (abs_nonneg _) hM₃)
        rw [probReal_univ, mul_one, Real.norm_eq_abs] at this
        have h2 : 0 ≤ 2 * M₃ ^ 2 * |δ (Nat.dist i i)| := by positivity
        simp only [↓reduceIte, mul_one]
        rw [sq]
        linarith [le_abs_self (∫ g, h₀ i (g i) * h₀ i (g i) ∂(G k))]
      · simp only [hij, ↓reduceIte, mul_zero, zero_add]
        have := hprob k i
        have := hprob k j
        have hpair : Measurable fun g : Fin k → E => (g i, g j) :=
          (measurable_pi_apply i).prodMk (measurable_pi_apply j)
        have hHm : Measurable fun z : E × E => h₀ i z.1 * h₀ j z.2 :=
          ((hh₀m i).comp measurable_fst).mul ((hh₀m j).comp measurable_snd)
        have hHM : ∀ z : E × E, |h₀ i z.1 * h₀ j z.2| ≤ M₃ ^ 2 := fun z => by
          rw [abs_mul, sq]
          exact mul_le_mul (hh₀M _ _) (hh₀M _ _) (abs_nonneg _) hM₃
        have h1 : ∫ g, h₀ i (g i) * h₀ j (g j) ∂(G k) =
            ∫ z, h₀ i z.1 * h₀ j z.2 ∂((G k).map fun g => (g i, g j)) :=
          (integral_map hpair.aemeasurable hHm.aestronglyMeasurable).symm
        have h2 : ∫ z, h₀ i z.1 * h₀ j z.2 ∂((μ k i).prod (μ k j)) = 0 := by
          rw [integral_prod_mul (f := h₀ i) (g := h₀ j), hh₀int i, zero_mul]
        have h3 := abs_integral_sub_le_of_abs_measureReal_sub_le
          (P := (G k).map fun g => (g i, g j)) (Q := (μ k i).prod (μ k j))
          (ε := δ (Nat.dist i j))
          (fun s hs => by simpa only [measureReal_def] using hG.equilibrium k i j hij s hs)
          hHm (sq_nonneg M₃) hHM
        rw [h2, sub_zero, ← h1] at h3
        calc ∫ g, h₀ i (g i) * h₀ j (g j) ∂(G k)
            ≤ |∫ g, h₀ i (g i) * h₀ j (g j) ∂(G k)| := le_abs_self _
          _ ≤ 2 * M₃ ^ 2 * δ (Nat.dist i j) := h3
          _ ≤ 2 * M₃ ^ 2 * |δ (Nat.dist i j)| := by
            gcongr
            exact le_abs_self _
    set S : (Fin k → E) → ℝ := fun g => ∑ i, h₀ i (g i) with hS
    have hSsq : ∀ g, S g ^ 2 = ∑ i, ∑ j, h₀ i (g i) * h₀ j (g j) := fun g => by
      rw [sq, hS]
      exact sum_mul_sum _ _ _ _
    have hS2 : ∫ g, S g ^ 2 ∂(G k) ≤
        k * M₃ ^ 2 + 4 * M₃ ^ 2 * k * ∑ d ∈ range k, |δ d| := by
      simp_rw [hSsq]
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hprod_int i j]
      calc ∑ i, ∫ g, ∑ j, h₀ i (g i) * h₀ j (g j) ∂(G k)
          = ∑ i : Fin k, ∑ j : Fin k, ∫ g, h₀ i (g i) * h₀ j (g j) ∂(G k) :=
            sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hprod_int i j
        _ ≤ ∑ i : Fin k, ∑ j : Fin k,
            (M₃ ^ 2 * (if i = j then 1 else 0) + 2 * M₃ ^ 2 * |δ (Nat.dist i j)|) :=
            sum_le_sum fun i _ => sum_le_sum fun j _ => hcov i j
        _ = ∑ i : Fin k, (M₃ ^ 2 + 2 * M₃ ^ 2 * ∑ j : Fin k, |δ (Nat.dist i j)|) := by
            refine sum_congr rfl fun i _ => ?_
            rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_ite_eq univ i (fun _ => (1 : ℝ))]
            simp
        _ ≤ ∑ i : Fin k, (M₃ ^ 2 + 2 * M₃ ^ 2 * (2 * ∑ d ∈ range k, |δ d|)) :=
            sum_le_sum fun i _ => by
              gcongr
              exact linkage_sum_dist_le _ (fun d => abs_nonneg _) i
        _ = _ := by
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    have hSm : Measurable S := Finset.measurable_sum _ fun i _ => hcoord i
    have hS2int : Integrable (fun g => S g ^ 2) (G k) := by
      refine Integrable.of_bound (hSm.pow_const 2).aestronglyMeasurable
        (∑ i : Fin k, ∑ j : Fin k, M₃ * M₃) (ae_of_all _ fun g => ?_)
      rw [hSsq, Real.norm_eq_abs]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
      rw [abs_mul]
      exact mul_le_mul (hh₀M _ _) (hh₀M _ _) (abs_nonneg _) hM₃
    have hkpos : (0 : ℝ) < k := Nat.cast_pos.2 hk
    have hmk : 0 < (k : ℝ) * η := mul_pos hkpos hη
    have hsum_m : (k : ℝ) * η ≤ ∑ i, m i := by
      have := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin k))) => hpos k i
      rwa [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun g => sq_nonneg (S g))
      hS2int (((k : ℝ) * η) ^ 2)
    have hsub : {g : Fin k → E | ∑ i, D (g i) ≤ 0} ⊆ {g | ((k : ℝ) * η) ^ 2 ≤ S g ^ 2} := by
      intro g hg
      simp only [Set.mem_ofPred_eq] at hg ⊢
      have hSg : S g = ∑ i, D (g i) - ∑ i, m i := by
        simp only [hS, hh₀, sum_sub_distrib]
      rw [hSg]
      nlinarith
    have hkey : ((k : ℝ) * η) ^ 2 * (G k).real {g | ∑ i, D (g i) ≤ 0} ≤
        k * M₃ ^ 2 + 4 * M₃ ^ 2 * k * ∑ d ∈ range k, |δ d| :=
      ((mul_le_mul_of_nonneg_left (measureReal_mono hsub (hfin k _)) (sq_nonneg _)).trans
        hmarkov).trans hS2
    have hrhs : M₃ ^ 2 / η ^ 2 * (k : ℝ)⁻¹ +
        4 * M₃ ^ 2 / η ^ 2 * ((k : ℝ)⁻¹ * ∑ d ∈ range k, |δ d|) =
        (k * M₃ ^ 2 + 4 * M₃ ^ 2 * k * ∑ d ∈ range k, |δ d|) / ((k : ℝ) * η) ^ 2 := by
      field_simp
    rw [hrhs, le_div_iff₀ (by positivity)]
    linarith
  have hc : Tendsto (fun k : ℕ => (k : ℝ)⁻¹ * ∑ d ∈ range k, |δ d|) atTop (𝓝 0) := by
    simpa using hG.tendsto.abs.cesaro
  have hrhs : Tendsto (fun k : ℕ => M₃ ^ 2 / η ^ 2 * (k : ℝ)⁻¹ +
      4 * M₃ ^ 2 / η ^ 2 * ((k : ℝ)⁻¹ * ∑ d ∈ range k, |δ d|)) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat.const_mul (M₃ ^ 2 / η ^ 2)).add
      (hc.const_mul (4 * M₃ ^ 2 / η ^ 2))
  have hreal : Tendsto (fun k => (G k).real {g | ∑ i, D (g i) ≤ 0}) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
      (Eventually.of_forall fun k => measureReal_nonneg)
      ((eventually_gt_atTop 0).mono fun k hk => hbound k hk)
  have := ENNReal.tendsto_ofReal hreal
  rw [ENNReal.ofReal_zero] at this
  refine this.congr fun k => ?_
  rw [measureReal_def, ENNReal.ofReal_toReal (hfin k _)]

/-- **Consistency with linked units** (`supp:hudson`): let the data of a unit (a site, or a pair
of sites) lie in a measurable space `E`, with a bounded measurable weight `F q` for each quartet
tree `q`, and let the units of a genome of `k` units be at linkage equilibrium at large distances
(`IsLinkedFamily`), the unit `i` with the law `μ k i`. If each quartet tree displayed by the
unrooted species tree has a larger expected weight than each of its alternatives under the law of
every unit, by a margin `η > 0` that does not depend on the unit (premise 3 of Theorem 1), the
probability that the species tree is the only binary tree that maximizes the score over all the
units (the sum over the units of the quartet supports of the weights) tends to one as `k` grows.

Departure from the paper: the paper divides the `k` sites into `⌊√k⌋` bins in a round-robin manner,
takes the sites of each bin to follow the model of independent sites, and concludes from the
consistency of the score on each bin. As written, that step has a gap: the number of bins grows
with `k`, so combining them needs failure probabilities `o(1/√k)` for each bin, which consistency on
one bin does not give; the round-robin bins hold only `⌊√k⌋²` of the sites; and the sites of a bin
are only asymptotically independent. The proof replaces the bins by a second-moment argument on all
the units. For each quartet tree `q` of the species tree and each alternative `r`, the difference
`X_j` of the weights of `q` and `r` at unit `j` is bounded (premise 2), its expectation under the
law of the unit is at least `η` (premise 3), and the covariance of `X_i` and `X_j` is at most a
constant times `δ |i - j|`, since a bounded function has expectations within `2 ‖f‖ δ` under two
laws within `δ` of each other on every measurable set. The sum `∑ X_j` has expectation at least
`k η` and variance `o(k²)` (Cesàro's lemma), so by Chebyshev's inequality `∑ X_j > 0` with
probability tending to one. On the intersection of these finitely many events every quartet tree
of the species tree has a larger total weight than its alternatives, and the species tree is the
unique maximum, as in the proof of Theorem 1. -/
theorem consistent_of_linked_family {σ : SpeciesTree X} (hσ : σ.IsBinary) {E : Type*}
    [MeasurableSpace E] {μ : ∀ k : ℕ, Fin k → Measure E} {F : QuartetTree X → E → ℝ}
    (hFm : ∀ q, Measurable (F q)) {B : ℝ} (hFB : ∀ q e, |F q e| ≤ B)
    (hμ : ∀ q r : QuartetTree X, Displays (unroot σ.clusters) q → r ∈ q.alternatives →
      ∃ η > 0, ∀ k (i : Fin k), ∫ e, F r e ∂(μ k i) + η ≤ ∫ e, F q e ∂(μ k i))
    {G : ∀ k : ℕ, Measure (Fin k → E)} {δ : ℕ → ℝ} (hG : IsLinkedFamily μ G δ) :
    Tendsto (fun k => G k {g | IsUniqueMax (fun T => ∑ i : Fin k,
        quartetSupport (fun q => F q (g i)) T) (unroot σ.clusters)}) atTop (𝓝 1) := by
  have hFint : ∀ k (i : Fin k) q, Integrable (F q) (μ k i) := fun k i q => by
    have := hG.probability k
    have : IsProbabilityMeasure (μ k i) := by
      rw [← hG.marginal k i]
      infer_instance
    exact Integrable.of_bound (hFm q).aestronglyMeasurable B (ae_of_all _ (hFB q))
  set pairs := (univ : Finset (QuartetTree X × QuartetTree X)).filter
    fun p => Displays (unroot σ.clusters) p.1 ∧ p.2 ∈ p.1.alternatives with hpairs
  set bad : ∀ k : ℕ, QuartetTree X × QuartetTree X → Set (Fin k → E) :=
    fun k p => {g | ∑ i, (F p.1 (g i) - F p.2 (g i)) ≤ 0} with hbad_def
  have hbad : ∀ p ∈ pairs, Tendsto (fun k => G k (bad k p)) atTop (𝓝 0) := fun p hp => by
    obtain ⟨η, hη, hgap⟩ := hμ _ _ (mem_filter.1 hp).2.1 (mem_filter.1 hp).2.2
    refine linkage_tendsto_measure_sum_nonpos hG ((hFm p.1).sub (hFm p.2)) (M := 2 * B)
      (fun e => (abs_sub _ _).trans (by linarith [hFB p.1 e, hFB p.2 e])) hη fun k i => ?_
    simp only [Pi.sub_apply]
    rw [integral_sub (hFint k i _) (hFint k i _)]
    linarith [hgap k i]
  set good : ∀ k : ℕ, Set (Fin k → E) := fun k => {g | IsUniqueMax (fun T => ∑ i : Fin k,
    quartetSupport (fun q => F q (g i)) T) (unroot σ.clusters)} with hgood
  have hsub : ∀ k, (⋃ p ∈ pairs, bad k p)ᶜ ⊆ good k := by
    intro k g hg
    simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists, hbad_def, Set.mem_ofPred_eq,
      not_le] at hg
    intro T hT hne
    change ∑ i, quartetSupport (fun q => F q (g i)) T <
      ∑ i, quartetSupport (fun q => F q (g i)) (unroot σ.clusters)
    rw [sum_quartetSupport, sum_quartetSupport]
    refine isUniqueMax_of_quartet_margins hσ (c := fun q => ∑ i, F q (g i))
      (fun q r hq hr => ?_) T hT hne
    have := hg (q, r) (mem_filter.2 ⟨mem_univ _, hq, hr⟩)
    rw [sum_sub_distrib] at this
    linarith
  have hlower : ∀ k, 1 - ∑ p ∈ pairs, G k (bad k p) ≤ G k (good k) := by
    intro k
    have := hG.probability k
    rw [tsub_le_iff_right]
    calc (1 : ℝ≥0∞) = G k Set.univ := measure_univ.symm
      _ ≤ G k (good k ∪ ⋃ p ∈ pairs, bad k p) := by
          refine measure_mono fun g _ => ?_
          by_cases h : g ∈ ⋃ p ∈ pairs, bad k p
          · exact Or.inr h
          · exact Or.inl (hsub k h)
      _ ≤ _ := (measure_union_le _ _).trans (add_le_add le_rfl (measure_biUnion_finset_le _ _))
  have hlim : Tendsto (fun k => 1 - ∑ p ∈ pairs, G k (bad k p)) atTop (𝓝 1) := by
    simpa using ENNReal.Tendsto.sub tendsto_const_nhds (tendsto_finsetSum _ hbad)
      (Or.inl ENNReal.one_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds hlower fun k => ?_
  have := hG.probability k
  exact prob_le_one

/-- **Consistency with linked sites of one law** (`supp:hudson`): let the data of a site lie in a
measurable space `E`, with a bounded measurable weight `F q` for each quartet tree `q`, and let the
sites of a genome of `k` sites have the law `μ` of one site and be at linkage equilibrium at large
distances (`IsLinked`). If, under `μ`, each quartet tree displayed by the unrooted species tree has
a larger expected weight than each of its alternatives (premise 3 of Theorem 1), the probability
that the species tree is the only binary tree that maximizes the score over all the sites tends to
one as `k` grows. This is `consistent_of_linked_family` with one law for all the sites, the margin
of each pair of quartet trees being the gap of their expected weights under `μ`. -/
theorem consistent_of_linked_weights {σ : SpeciesTree X} (hσ : σ.IsBinary) {E : Type*}
    [MeasurableSpace E] {μ : Measure E} {F : QuartetTree X → E → ℝ} (hFm : ∀ q, Measurable (F q))
    {B : ℝ} (hFB : ∀ q e, |F q e| ≤ B)
    (hμ : ∀ q r : QuartetTree X, Displays (unroot σ.clusters) q → r ∈ q.alternatives →
      ∫ e, F r e ∂μ < ∫ e, F q e ∂μ)
    {G : ∀ k : ℕ, Measure (Fin k → E)} {δ : ℕ → ℝ} (hG : IsLinked μ G δ) :
    Tendsto (fun k => G k {g | IsUniqueMax (fun T => ∑ i : Fin k,
        quartetSupport (fun q => F q (g i)) T) (unroot σ.clusters)}) atTop (𝓝 1) :=
  consistent_of_linked_family hσ hFm hFB
    (fun q r hq hr => ⟨∫ e, F q e ∂μ - ∫ e, F r e ∂μ, sub_pos.2 (hμ q r hq hr),
      fun _ _ => by linarith⟩) hG.isLinkedFamily

/-- **Consistency with linked sites for the data of one gene of Theorem 1** (CASTER-site): if the
sites of a genome of `k` sites have the law of one gene of Theorem 1 (`siteGeneLaw`) and are at
linkage equilibrium at large distances, the probability that the species tree is the only binary
tree that maximizes the score over all the sites tends to one as `k` grows. This is
`consistent_of_linked_weights` with CASTER-site's weights, bounded by premise 2, and premise 3 from
`premise3_site`. -/
theorem consistent_of_linked {σ : SpeciesTree X} (hσ : σ.IsBinary) {Ω' : Type*}
    [MeasurableSpace Ω'] {ν : Measure Ω'} {ρ : Ω' → MSCRateField X} {s : Ω' → SiteScheme}
    (hρ : IsRateLaw ν ρ) (hs : IsSiteSchemeLaw s)
    {G : ∀ k : ℕ, Measure (Fin k → (MSCSources X × Ω') × (X → Nucleotide))} {δ : ℕ → ℝ}
    (hG : IsLinked (siteGeneLaw σ ν ρ s) G δ) :
    Tendsto (fun k => G k {g | IsUniqueMax (fun T => ∑ i : Fin k,
        quartetSupport (fun q => quartetWeight (s (g i).1.2).w q (g i).2) T) (unroot σ.clusters)})
      atTop (𝓝 1) := by
  set F : QuartetTree X → (MSCSources X × Ω') × (X → Nucleotide) → ℝ :=
    fun q e => quartetWeight (s e.1.2).w q e.2 with hF
  have hFm : ∀ q, Measurable (F q) := fun q => measurable_quartetWeight hs.measurable_w q
  have hFB : ∀ q e, |F q e| ≤ Fintype.card (X × X × X × X) * 2 := fun q e =>
    abs_quartetWeight_le (by norm_num) (abs_siteWeight_le (hs.caster _)) q _
  have hμ : ∀ q r : QuartetTree X, Displays (unroot σ.clusters) q → r ∈ q.alternatives →
      ∫ e, F r e ∂(siteGeneLaw σ ν ρ s) < ∫ e, F q e ∂(siteGeneLaw σ ν ρ s) :=
    fun _ _ hq hr => premise3_site hσ hρ hs hq hr
  exact consistent_of_linked_weights hσ hFm hFB hμ hG

end Caster
