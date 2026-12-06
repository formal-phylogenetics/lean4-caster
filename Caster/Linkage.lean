module

public import Caster.Consistency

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

* `IsLinked`: a genome of `k` sites, for each `k`, whose sites have the law of one gene and whose
  pairs of sites at distance `d` are within `δ d` of independence, `δ d → 0`.
* `consistent_of_linked` (`supp:hudson`): then the probability that the species tree is the only
  binary tree of largest score tends to one. The proof is a second-moment argument on all the sites
  (Chebyshev's inequality) in place of the paper's bins.
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory Filter Topology Phylogenetics Wastral
open scoped Classical ENNReal

namespace Caster

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **Linked sites**: for each length `k`, a law `G k` of the data of `k` sites along a genome, each
site with the law `μ` of one gene, and the joint law of any two sites at distance `d` within `δ d`
of the product of their laws on every measurable set, with `δ d → 0` as `d → ∞`. -/
structure IsLinked {E : Type*} [MeasurableSpace E] (μ : Measure E) (G : ∀ k : ℕ, Measure (Fin k → E))
    (δ : ℕ → ℝ) : Prop where
  probability : ∀ k, IsProbabilityMeasure (G k)
  marginal : ∀ k (i : Fin k), (G k).map (fun g => g i) = μ
  equilibrium : ∀ k (i j : Fin k), i ≠ j → ∀ s : Set (E × E), MeasurableSet s →
    |((G k).map (fun g => (g i, g j)) s).toReal - (μ.prod μ s).toReal| ≤ δ (Nat.dist i j)
  tendsto : Tendsto δ atTop (𝓝 0)

/-! ### Helpers -/

/-- **The unique maximum from the margins** (as in the proof of Theorem 1): if each quartet tree of
the binary species tree has a larger weight `c` than each of its alternatives, the unrooted species
tree has a larger quartet support than every other binary tree. -/
private theorem linkage_isUniqueMax_of_margin {σ : SpeciesTree X} (hσ : σ.IsBinary)
    {c : QuartetTree X → ℝ}
    (hm : ∀ q r : QuartetTree X, Displays (unroot σ.clusters) q → r ∈ q.alternatives →
      c r < c q) :
    IsUniqueMax (quartetSupport c) (unroot σ.clusters) := by
  intro T hT hne
  have hTs : IsBinaryTree (unroot σ.clusters) :=
    isBinaryTree_iff.2 ⟨σ.clusters, ⟨σ.isHierarchy, hσ⟩, rfl⟩
  have hUs := hTs.isUnrootedTree
  have hU := hT.isUnrootedTree
  let star : QuartetTree X → QuartetTree X := fun q => (hTs.exists_displays q.card_taxa).choose
  have hstar : ∀ q, star q ∈ treesOn q.taxa ∧ Displays (unroot σ.clusters) (star q) := fun q =>
    (hTs.exists_displays q.card_taxa).choose_spec
  have hle : ∀ q, Displays T q → c q ≤ c (star q) := fun q _ => by
    by_cases h : q = star q
    · rw [← h]
    · exact (hm (star q) q (hstar q).2 (QuartetTree.mem_alternatives.2
        ⟨(mem_treesOn.1 (hstar q).1).symm, h⟩)).le
  obtain ⟨q₀, hq₀, hq₀'⟩ : ∃ q, Displays T q ∧ ¬ Displays (unroot σ.clusters) q := by
    by_contra hno
    push Not at hno
    exact hne (Astral.eq_of_forall_displays hT hTs hno)
  have hq₀s : q₀ ≠ star q₀ := fun h => hq₀' (h ▸ (hstar q₀).2)
  unfold quartetSupport
  rw [← sum_filter, ← sum_filter]
  calc ∑ q ∈ univ.filter (fun q => Displays T q), c q
      < ∑ q ∈ univ.filter (fun q => Displays T q), c (star q) := by
        refine sum_lt_sum (fun q hq => hle q (mem_filter.1 hq).2)
          ⟨q₀, mem_filter.2 ⟨mem_univ _, hq₀⟩, ?_⟩
        exact hm (star q₀) q₀ (hstar q₀).2 (QuartetTree.mem_alternatives.2
          ⟨(mem_treesOn.1 (hstar q₀).1).symm, hq₀s⟩)
    _ = ∑ q ∈ univ.filter (fun q => Displays (unroot σ.clusters) q), c q := by
        refine sum_bij (fun q _ => star q) (fun q _ => mem_filter.2 ⟨mem_univ _, (hstar q).2⟩)
          (fun q hq q' hq' h => ?_) (fun q' hq' => ?_) (fun _ _ => rfl)
        · have ht : q.taxa = q'.taxa := by
            rw [← mem_treesOn.1 (hstar q).1, ← mem_treesOn.1 (hstar q').1, h]
          exact hU.displays_unique (mem_filter.1 hq).2 (mem_filter.1 hq').2 ht
        · obtain ⟨q, hq, hdq⟩ := hT.exists_displays q'.card_taxa
          refine ⟨q, mem_filter.2 ⟨mem_univ _, hdq⟩, ?_⟩
          have ht : (star q).taxa = q'.taxa := by
            rw [mem_treesOn.1 (hstar q).1, mem_treesOn.1 hq]
          exact hUs.displays_unique (hstar q).2 (mem_filter.1 hq').2 ht

/-- The quartet support is linear in the weights. -/
private theorem linkage_sum_quartetSupport {ι : Type*} (S : Finset ι) (w : ι → QuartetTree X → ℝ)
    (T : Finset (Finset X)) :
    ∑ i ∈ S, quartetSupport (w i) T = quartetSupport (fun q => ∑ i ∈ S, w i q) T := by
  unfold quartetSupport
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  split_ifs <;> simp


/-- The uniform frequencies are a positive distribution. -/
private theorem linkage_isPosDistribution_uniformFreq : IsPosDistribution uniformFreq := by
  refine ⟨fun _ => by norm_num [uniformFreq], ?_⟩
  simp only [uniformFreq, sum_const, card_univ, nsmul_eq_mul]
  rw [show Fintype.card Nucleotide = 4 from rfl]
  norm_num

/-- The weights of a CASTER-site scheme are bounded by `2` (premise 2). -/
private theorem linkage_abs_w_le {s : SiteScheme} (hs : s.IsCaster) (a b c d : Nucleotide) :
    |s.w a b c d| ≤ 2 := by
  rcases hs with ⟨-, -, hw⟩ | ⟨κ, -, hπ, -, hw⟩
  · rw [hw]; exact (weights_bounded linkage_isPosDistribution_uniformFreq).1 a b c d
  · rw [hw]; exact (weights_bounded hπ).2.1 a b c d

/-- A weight bounded by `2` gives a quartet weight bounded by `|X|⁴ / 4`. -/
private theorem linkage_abs_quartetWeight_le {α : Type*} {w : α → α → α → α → ℝ}
    (hw : ∀ a b c d, |w a b c d| ≤ 2) (q : QuartetTree X) (m : X → α) :
    |quartetWeight w q m| ≤ Fintype.card (X × X × X × X) / 4 := by
  unfold quartetWeight
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
  calc 1 / 8 * |∑ abcd : X × X × X × X, _| ≤ 1 / 8 * ∑ _abcd : X × X × X × X, (2 : ℝ) := by
        gcongr
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun abcd _ => ?_)
        split_ifs
        · exact hw _ _ _ _
        · simp
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring

/-- The weight of a quartet tree is measurable in the data of a site. -/
private theorem linkage_measurable_weight {Ω' : Type*} [MeasurableSpace Ω'] {s : Ω' → SiteScheme}
    (hs : IsSiteSchemeLaw s) (q : QuartetTree X) :
    Measurable fun e : (MSCSources X × Ω') × (X → Nucleotide) =>
      quartetWeight (s e.1.2).w q e.2 := by
  refine measurable_from_prod_countable_left fun y => ?_
  unfold quartetWeight
  refine Measurable.const_mul (Finset.measurable_sum _ fun abcd _ => ?_) _
  split_ifs
  · exact (hs.measurable_w _ _ _ _).comp measurable_snd
  · exact measurable_const

/-- **Expectations under two close laws.** If two probability measures are within `ε` of each other
on every measurable set, the expectations of a measurable function bounded by `M` differ by at most
`2 M ε`: by the layer-cake formula, the expectation of `h + M`, which lies in `[0, 2M]`, is the
integral over `t ∈ (0, 2M]` of the measure of `{t ≤ h + M}`. -/
private theorem linkage_abs_integral_sub_le {Y : Type*} [MeasurableSpace Y] {P Q : Measure Y}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {ε : ℝ}
    (hPQ : ∀ s, MeasurableSet s → |P.real s - Q.real s| ≤ ε) {h : Y → ℝ} (hh : Measurable h)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ y, |h y| ≤ M) :
    |∫ y, h y ∂P - ∫ y, h y ∂Q| ≤ 2 * M * ε := by
  set f : Y → ℝ := fun y => h y + M with hf_def
  have hf : Measurable f := hh.add_const M
  have hf0 : ∀ y, 0 ≤ f y := fun y => by
    have := neg_abs_le (h y); have := hM y; simp only [f]; linarith
  have hfM : ∀ y, f y ≤ 2 * M := fun y => by
    have := le_abs_self (h y); have := hM y; simp only [f]; linarith
  have hhint : ∀ R : Measure Y, IsProbabilityMeasure R → Integrable h R := fun R _ =>
    Integrable.of_bound hh.aestronglyMeasurable M (ae_of_all _ fun y => hM y)
  have hfint : ∀ R : Measure Y, IsProbabilityMeasure R → Integrable f R := fun R hR =>
    (hhint R hR).add (integrable_const M)
  have hsplit : ∀ R : Measure Y, IsProbabilityMeasure R →
      ∫ y, h y ∂R = (∫ t in Set.Ioc 0 (2 * M), R.real {y | t ≤ f y}) - M := fun R hR => by
    rw [← (hfint R hR).integral_eq_integral_Ioc_meas_le (ae_of_all _ hf0) (ae_of_all _ hfM),
      hf_def, integral_add (hhint R hR) (integrable_const M), integral_const, probReal_univ,
      one_smul]
    ring
  have hio : ∀ R : Measure Y, IsProbabilityMeasure R →
      IntegrableOn (fun t => R.real {y | t ≤ f y}) (Set.Ioc 0 (2 * M)) := fun R hR => by
    apply Measure.integrableOn_of_bounded (M := 1) measure_Ioc_lt_top.ne
    · apply (Measurable.ennreal_toReal (Antitone.measurable ?_)).aestronglyMeasurable
      exact fun _ _ hst => measure_mono (fun _ h => hst.trans h)
    · refine Eventually.of_forall fun t => ?_
      simp only [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  rw [hsplit P inferInstance, hsplit Q inferInstance, sub_sub_sub_cancel_right,
    ← integral_sub (hio P inferInstance) (hio Q inferInstance)]
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Ioc 0 (2 * M))
    (f := fun t => P.real {y | t ≤ f y} - Q.real {y | t ≤ f y}) (C := ε) measure_Ioc_lt_top
    (fun t _ => hPQ _ (measurableSet_le measurable_const hf))
  rw [Real.norm_eq_abs, Real.volume_real_Ioc_of_le (by linarith)] at this
  linarith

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

/-- **The second-moment bound.** Let `k` sites have pairwise laws within `δ` of independence
(`IsLinked`), and let `D` be a bounded measurable function of a site with positive expectation `m`
under the law of one site. The centred sum `S = ∑ (D (g i) - m)` has
`E[S²] ≤ k M² + 4 M² k ∑_{d < k} |δ d|` (`M` bounding `|D - m|`): the covariance of two sites at
distance `d ≥ 1` is the difference of the expectations of a bounded function under their joint law
and under the product law, at most `2 M² |δ d|`. By Chebyshev's inequality and Cesàro's lemma,
the probability that `∑ D (g i) ≤ 0` tends to zero. -/
private theorem linkage_tendsto_measure_sum_nonpos {E : Type*} [MeasurableSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {G : ∀ k : ℕ, Measure (Fin k → E)} {δ : ℕ → ℝ}
    (hG : IsLinked μ G δ) {D : E → ℝ} (hD : Measurable D) {M : ℝ} (hM : ∀ e, |D e| ≤ M)
    (hpos : 0 < ∫ e, D e ∂μ) :
    Tendsto (fun k => G k {g | ∑ i, D (g i) ≤ 0}) atTop (𝓝 0) := by
  set m₀ := ∫ e, D e ∂μ with hm₀
  have hDint : Integrable D μ := Integrable.of_bound hD.aestronglyMeasurable M (ae_of_all _ hM)
  have hm₀M : m₀ ≤ M := by
    have := norm_integral_le_of_norm_le_const (μ := μ) (f := D) (C := M) (ae_of_all _ hM)
    rw [probReal_univ, mul_one, Real.norm_eq_abs] at this
    exact (le_abs_self _).trans this
  set h₀ : E → ℝ := fun e => D e - m₀ with hh₀
  have hh₀m : Measurable h₀ := hD.sub_const m₀
  set M₃ : ℝ := 2 * M with hM₃_def
  have hM₃ : 0 ≤ M₃ := by linarith
  have hh₀M : ∀ e, |h₀ e| ≤ M₃ := fun e => by
    have := hM e
    rw [abs_le] at this ⊢
    constructor <;> linarith
  have hh₀int : ∫ e, h₀ e ∂μ = 0 := by
    simp only [h₀]
    rw [integral_sub hDint (integrable_const m₀), integral_const, probReal_univ, one_smul,
      sub_self]
  have hfin : ∀ k (A : Set (Fin k → E)), G k A ≠ ∞ := fun k A => by
    have := hG.probability k
    exact measure_ne_top _ _
  have hbound : ∀ k : ℕ, 0 < k → (G k).real {g | ∑ i, D (g i) ≤ 0} ≤
      M₃ ^ 2 / m₀ ^ 2 * (k : ℝ)⁻¹ +
        4 * M₃ ^ 2 / m₀ ^ 2 * ((k : ℝ)⁻¹ * ∑ d ∈ range k, |δ d|) := by
    intro k hk
    have := hG.probability k
    have hcoord : ∀ i : Fin k, Measurable fun g : Fin k → E => h₀ (g i) := fun i =>
      hh₀m.comp (measurable_pi_apply i)
    have hprod_int : ∀ i j : Fin k,
        Integrable (fun g : Fin k → E => h₀ (g i) * h₀ (g j)) (G k) := fun i j =>
      Integrable.of_bound ((hcoord i).mul (hcoord j)).aestronglyMeasurable (M₃ * M₃)
        (ae_of_all _ fun g => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hh₀M _) (hh₀M _) (abs_nonneg _) hM₃)
    have hcov : ∀ i j : Fin k, ∫ g, h₀ (g i) * h₀ (g j) ∂(G k) ≤
        M₃ ^ 2 * (if i = j then 1 else 0) + 2 * M₃ ^ 2 * |δ (Nat.dist i j)| := by
      intro i j
      have hδ := abs_nonneg (δ (Nat.dist i j))
      by_cases hij : i = j
      · subst hij
        have := norm_integral_le_of_norm_le_const (μ := G k)
          (f := fun g => h₀ (g i) * h₀ (g i)) (C := M₃ * M₃) (ae_of_all _ fun g => by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (hh₀M _) (hh₀M _) (abs_nonneg _) hM₃)
        rw [probReal_univ, mul_one, Real.norm_eq_abs] at this
        have h2 : 0 ≤ 2 * M₃ ^ 2 * |δ (Nat.dist i i)| := by positivity
        simp only [↓reduceIte, mul_one]
        rw [sq]
        linarith [le_abs_self (∫ g, h₀ (g i) * h₀ (g i) ∂(G k))]
      · simp only [hij, ↓reduceIte, mul_zero, zero_add]
        have hpair : Measurable fun g : Fin k → E => (g i, g j) :=
          (measurable_pi_apply i).prodMk (measurable_pi_apply j)
        have hHm : Measurable fun z : E × E => h₀ z.1 * h₀ z.2 :=
          (hh₀m.comp measurable_fst).mul (hh₀m.comp measurable_snd)
        have hHM : ∀ z : E × E, |h₀ z.1 * h₀ z.2| ≤ M₃ ^ 2 := fun z => by
          rw [abs_mul, sq]
          exact mul_le_mul (hh₀M _) (hh₀M _) (abs_nonneg _) hM₃
        have h1 : ∫ g, h₀ (g i) * h₀ (g j) ∂(G k) =
            ∫ z, h₀ z.1 * h₀ z.2 ∂((G k).map fun g => (g i, g j)) :=
          (integral_map hpair.aemeasurable hHm.aestronglyMeasurable).symm
        have h2 : ∫ z, h₀ z.1 * h₀ z.2 ∂(μ.prod μ) = 0 := by
          rw [integral_prod_mul (f := h₀) (g := h₀), hh₀int, mul_zero]
        have h3 := linkage_abs_integral_sub_le (P := (G k).map fun g => (g i, g j))
          (Q := μ.prod μ) (ε := δ (Nat.dist i j))
          (fun s hs => by simpa only [measureReal_def] using hG.equilibrium k i j hij s hs)
          hHm (sq_nonneg M₃) hHM
        rw [h2, sub_zero, ← h1] at h3
        calc ∫ g, h₀ (g i) * h₀ (g j) ∂(G k)
            ≤ |∫ g, h₀ (g i) * h₀ (g j) ∂(G k)| := le_abs_self _
          _ ≤ 2 * M₃ ^ 2 * δ (Nat.dist i j) := h3
          _ ≤ 2 * M₃ ^ 2 * |δ (Nat.dist i j)| := by
            gcongr
            exact le_abs_self _
    set S : (Fin k → E) → ℝ := fun g => ∑ i, h₀ (g i) with hS
    have hSsq : ∀ g, S g ^ 2 = ∑ i, ∑ j, h₀ (g i) * h₀ (g j) := fun g => by
      rw [sq, hS]
      exact sum_mul_sum _ _ _ _
    have hS2 : ∫ g, S g ^ 2 ∂(G k) ≤
        k * M₃ ^ 2 + 4 * M₃ ^ 2 * k * ∑ d ∈ range k, |δ d| := by
      simp_rw [hSsq]
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hprod_int i j]
      calc ∑ i, ∫ g, ∑ j, h₀ (g i) * h₀ (g j) ∂(G k)
          = ∑ i : Fin k, ∑ j : Fin k, ∫ g, h₀ (g i) * h₀ (g j) ∂(G k) :=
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
      exact mul_le_mul (hh₀M _) (hh₀M _) (abs_nonneg _) hM₃
    have hkpos : (0 : ℝ) < k := Nat.cast_pos.2 hk
    have hmk : 0 < (k : ℝ) * m₀ := mul_pos hkpos hpos
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun g => sq_nonneg (S g))
      hS2int (((k : ℝ) * m₀) ^ 2)
    have hsub : {g : Fin k → E | ∑ i, D (g i) ≤ 0} ⊆ {g | ((k : ℝ) * m₀) ^ 2 ≤ S g ^ 2} := by
      intro g hg
      simp only [Set.mem_ofPred_eq] at hg ⊢
      have hSg : S g = ∑ i, D (g i) - k * m₀ := by
        simp only [hS, h₀, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul]
      rw [hSg]
      nlinarith
    have hkey : ((k : ℝ) * m₀) ^ 2 * (G k).real {g | ∑ i, D (g i) ≤ 0} ≤
        k * M₃ ^ 2 + 4 * M₃ ^ 2 * k * ∑ d ∈ range k, |δ d| :=
      ((mul_le_mul_of_nonneg_left (measureReal_mono hsub (hfin k _)) (sq_nonneg _)).trans
        hmarkov).trans hS2
    have hrhs : M₃ ^ 2 / m₀ ^ 2 * (k : ℝ)⁻¹ +
        4 * M₃ ^ 2 / m₀ ^ 2 * ((k : ℝ)⁻¹ * ∑ d ∈ range k, |δ d|) =
        (k * M₃ ^ 2 + 4 * M₃ ^ 2 * k * ∑ d ∈ range k, |δ d|) / ((k : ℝ) * m₀) ^ 2 := by
      field_simp
    rw [hrhs, le_div_iff₀ (by positivity)]
    linarith
  have hc : Tendsto (fun k : ℕ => (k : ℝ)⁻¹ * ∑ d ∈ range k, |δ d|) atTop (𝓝 0) := by
    simpa using hG.tendsto.abs.cesaro
  have hrhs : Tendsto (fun k : ℕ => M₃ ^ 2 / m₀ ^ 2 * (k : ℝ)⁻¹ +
      4 * M₃ ^ 2 / m₀ ^ 2 * ((k : ℝ)⁻¹ * ∑ d ∈ range k, |δ d|)) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat.const_mul (M₃ ^ 2 / m₀ ^ 2)).add
      (hc.const_mul (4 * M₃ ^ 2 / m₀ ^ 2))
  have hreal : Tendsto (fun k => (G k).real {g | ∑ i, D (g i) ≤ 0}) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
      (Eventually.of_forall fun k => measureReal_nonneg)
      ((eventually_gt_atTop 0).mono fun k hk => hbound k hk)
  have := ENNReal.tendsto_ofReal hreal
  rw [ENNReal.ofReal_zero] at this
  refine this.congr fun k => ?_
  rw [measureReal_def, ENNReal.ofReal_toReal (hfin k _)]

/-- **Consistency with linked sites** (`supp:hudson`): if the sites of a genome of `k` sites have
the law of one gene of Theorem 1 (CASTER-site) and are at linkage equilibrium at large distances,
the probability that the species tree is the only binary tree that maximizes the score over all the
sites tends to one as `k` grows.

Departure from the paper: the paper divides the `k` sites into `⌊√k⌋` bins in a round-robin manner,
takes the sites of each bin to follow the model of independent sites, and concludes from the
consistency of the score on each bin. As written, that step has a gap: the number of bins grows
with `k`, so combining them needs failure probabilities `o(1/√k)` for each bin, which consistency on
one bin does not give; the round-robin bins hold only `⌊√k⌋²` of the sites; and the sites of a bin
are only asymptotically independent. The proof replaces the bins by a second-moment argument on all
the sites. For each quartet tree `q` of the species tree and each alternative `r`, the difference
`X_j` of the weights of `q` and `r` at site `j` is bounded (premise 2), its expectation under the
law of one gene is positive (premise 3), and the covariance of `X_i` and `X_j` is at most a constant
times `δ |i - j|`, since a bounded function has expectations within `2 ‖f‖ δ` under two laws within
`δ` of each other on every measurable set. The variance of `∑ X_j` is then `o(k²)` (Cesàro's
lemma), so by Chebyshev's inequality `∑ X_j > 0` with probability tending to one. On the
intersection of these finitely many events every quartet tree of the species tree has a larger
total weight than its alternatives, and the species tree is the unique maximum, as in the proof of
Theorem 1. -/
theorem consistent_of_linked {σ : SpeciesTree X} (hσ : σ.IsBinary) {Ω' : Type*}
    [MeasurableSpace Ω'] {ν : Measure Ω'} {ρ : Ω' → MSCRateField X} {s : Ω' → SiteScheme}
    (hρ : IsRateLaw ν ρ) (hs : IsSiteSchemeLaw s)
    {G : ∀ k : ℕ, Measure (Fin k → (MSCSources X × Ω') × (X → Nucleotide))} {δ : ℕ → ℝ}
    (hG : IsLinked (siteGeneLaw σ ν ρ s) G δ) :
    Tendsto (fun k => G k {g | IsUniqueMax (fun T => ∑ i : Fin k,
        quartetSupport (fun q => quartetWeight (s (g i).1.2).w q (g i).2) T) (unroot σ.clusters)})
      atTop (𝓝 1) := by
  have : IsProbabilityMeasure (siteGeneLaw σ ν ρ s) := by
    have := hG.probability 1
    rw [← hG.marginal 1 0]
    infer_instance
  set F : QuartetTree X → (MSCSources X × Ω') × (X → Nucleotide) → ℝ :=
    fun q e => quartetWeight (s e.1.2).w q e.2 with hF
  have hFm : ∀ q, Measurable (F q) := linkage_measurable_weight hs
  set B : ℝ := Fintype.card (X × X × X × X) / 4
  have hFB : ∀ q e, |F q e| ≤ B := fun q e =>
    linkage_abs_quartetWeight_le (linkage_abs_w_le (hs.caster _)) q _
  have hFint : ∀ q, Integrable (F q) (siteGeneLaw σ ν ρ s) := fun q =>
    Integrable.of_bound (hFm q).aestronglyMeasurable B (ae_of_all _ (hFB q))
  set pairs := (univ : Finset (QuartetTree X × QuartetTree X)).filter
    fun p => Displays (unroot σ.clusters) p.1 ∧ p.2 ∈ p.1.alternatives with hpairs
  set bad : ∀ k : ℕ, QuartetTree X × QuartetTree X →
      Set (Fin k → (MSCSources X × Ω') × (X → Nucleotide)) :=
    fun k p => {g | ∑ i, (F p.1 (g i) - F p.2 (g i)) ≤ 0} with hbad_def
  have hbad : ∀ p ∈ pairs, Tendsto (fun k => G k (bad k p)) atTop (𝓝 0) := fun p hp =>
    linkage_tendsto_measure_sum_nonpos hG ((hFm p.1).sub (hFm p.2)) (M := 2 * B)
      (fun e => (abs_sub _ _).trans (by linarith [hFB p.1 e, hFB p.2 e]))
      (by
        simp only [Pi.sub_apply]
        rw [integral_sub (hFint _) (hFint _), sub_pos]
        exact premise3_site hσ hρ hs (mem_filter.1 hp).2.1 (mem_filter.1 hp).2.2)
  have hsub : ∀ k, (⋃ p ∈ pairs, bad k p)ᶜ ⊆ {g | IsUniqueMax (fun T => ∑ i : Fin k,
      quartetSupport (fun q => quartetWeight (s (g i).1.2).w q (g i).2) T)
        (unroot σ.clusters)} := by
    intro k g hg
    simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists, hbad_def, Set.mem_ofPred_eq,
      not_le] at hg
    intro T hT hne
    change ∑ i, quartetSupport (fun q => F q (g i)) T <
      ∑ i, quartetSupport (fun q => F q (g i)) (unroot σ.clusters)
    rw [linkage_sum_quartetSupport, linkage_sum_quartetSupport]
    refine linkage_isUniqueMax_of_margin hσ (c := fun q => ∑ i, F q (g i))
      (fun q r hq hr => ?_) T hT hne
    have := hg (q, r) (mem_filter.2 ⟨mem_univ _, hq, hr⟩)
    rw [sum_sub_distrib] at this
    linarith
  have hlower : ∀ k, 1 - ∑ p ∈ pairs, G k (bad k p) ≤ G k {g | IsUniqueMax (fun T => ∑ i : Fin k,
      quartetSupport (fun q => quartetWeight (s (g i).1.2).w q (g i).2) T)
        (unroot σ.clusters)} := by
    intro k
    have := hG.probability k
    rw [tsub_le_iff_right]
    calc (1 : ℝ≥0∞) = G k Set.univ := measure_univ.symm
      _ ≤ G k ({g | IsUniqueMax (fun T => ∑ i : Fin k,
            quartetSupport (fun q => quartetWeight (s (g i).1.2).w q (g i).2) T)
              (unroot σ.clusters)} ∪ ⋃ p ∈ pairs, bad k p) := by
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

end Caster
