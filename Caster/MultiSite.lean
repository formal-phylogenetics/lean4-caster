module

public import Caster.Consistency
import Mathlib.Analysis.Matrix.MeasurableSpace

/-!
# Several sites per gene (supplementary "Sampling multiple sites")

Zhang, Nielsen, Mirarab (2025), supplementary p. S5: "While the model assumes independent evolution
of one site (or pair) per gene, we use all sites of the aligned genomes in practice. Thus, we allow
multiple sites per genealogy ... Because the expected score of any site is higher for the species
tree compared to the alternative topologies, sampling multiple sites does not break consistency, as
long as the number of sites sampled per genealogy is not adversarially designed to overrepresent
topologies not matching the species tree."

Each gene carries a number `m` of sites, drawn from a law `lawM` on `ℕ` independently of its gene tree
and of its parameters (the number is not designed from the genealogy), with a finite mean and some
gene having a site; given the gene tree, its `m` sites evolve on it independently.

* `multiSiteGeneLaw`: the law of the data of one gene; `isProbabilityMeasure_multiSiteGeneLaw`:
  it is a probability measure (the pattern law of a site on a gene tree is a probability law,
  measurable in the sources and the parameters of the gene).
* `multiSiteScore`: CASTER's score summed over the genes and their sites.
* `theorem_multiSite` (`supp:multi-site`): the estimator is consistent. The weight of a gene is
  integrable but not bounded, and the proof applies the strong law of large numbers to it.
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory Filter Topology Phylogenetics Wastral
open scoped Classical ENNReal

namespace Caster

variable {X : Type*} [Fintype X] [DecidableEq X]

instance : MeasurableSpace (List (X → Nucleotide)) := ⊤

/-- The law of `m` independent sites with the pattern law `p`, as a measure on lists. -/
def listMeasure (p : (X → Nucleotide) → ℝ) (m : ℕ) : Measure (List (X → Nucleotide)) :=
  ∑ x : Fin m → (X → Nucleotide), ENNReal.ofReal (∏ i, p (x i)) • Measure.dirac (List.ofFn x)

/-- **The data of one gene with several sites**: the sources and parameters `p`, the number of
sites `m` drawn from `lawM`, and `m` independent sites on the gene tree. -/
def multiSiteGeneLaw (σ : SpeciesTree X) {Ω' : Type*} [MeasurableSpace Ω'] (ν : Measure Ω')
    (ρ : Ω' → MSCRateField X) (s : Ω' → SiteScheme) (lawM : Measure ℕ) :
    Measure ((MSCSources X × Ω') × List (X → Nucleotide)) :=
  (((mscSourcesLaw X).prod ν).prod lawM).bind fun q =>
    (Measure.dirac q.1).prod
      (listMeasure (fun x => sitePatternProb (mscVariableGeneTree σ ρ q.1) (s q.1.2).π
        (s q.1.2).Q x) q.2)

/-- CASTER's score after `k` genes, summed over the sites of each gene. -/
def multiSiteScore {Ω' : Type*} (s : Ω' → SiteScheme) (k : ℕ)
    (g : ℕ → (MSCSources X × Ω') × List (X → Nucleotide)) (T : Finset (Finset X)) : ℝ :=
  ∑ i ∈ range k, ((g i).2.map fun x =>
    quartetSupport (fun q => quartetWeight (s (g i).1.2).w q x) T).sum

/-! ### Finite combinations of Dirac masses -/

/-- A finite combination of Dirac masses, applied to a measurable set. -/
private theorem multi_sum_dirac_apply {B ι : Type*} [MeasurableSpace B] (I : Finset ι)
    (c : ι → ℝ≥0∞) (w : ι → B) {S : Set B} (hS : MeasurableSet S) :
    (∑ i ∈ I, c i • Measure.dirac (w i)) S = ∑ i ∈ I, c i * S.indicator 1 (w i) := by
  simp [Measure.dirac_apply' _ hS]

/-- A Dirac mass times a finite combination of Dirac masses. -/
private theorem multi_dirac_prod_sum {A B ι : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [Fintype ι] (a : A) (c : ι → ℝ≥0∞) (hc : ∀ i, c i ≠ ∞) (w : ι → B) :
    (Measure.dirac a).prod (∑ i, c i • Measure.dirac (w i)) =
      ∑ i, c i • Measure.dirac (a, w i) := by
  have : IsFiniteMeasure (∑ i, c i • Measure.dirac (w i)) := ⟨by
    rw [multi_sum_dirac_apply _ _ _ MeasurableSet.univ]
    simpa using fun i => (hc i).lt_top⟩
  ext S hS
  rw [Measure.prod_apply hS, lintegral_dirac' _ (measurable_measure_prodMk_left hS),
    multi_sum_dirac_apply _ _ _ (measurable_prodMk_left hS), multi_sum_dirac_apply _ _ _ hS]
  rfl

/-- The integral against a finite combination of Dirac masses. -/
private theorem multi_integral_sum_dirac {B ι : Type*} [MeasurableSpace B] [Fintype ι]
    (c : ι → ℝ≥0∞) (hc : ∀ i, c i ≠ ∞) (w : ι → B) {φ : B → ℝ} (hφ : Measurable φ) :
    ∫ b, φ b ∂(∑ i, c i • Measure.dirac (w i)) = ∑ i, (c i).toReal * φ (w i) := by
  have hint : ∀ i, Integrable φ (Measure.dirac (w i)) := fun i =>
    Integrable.of_bound hφ.aestronglyMeasurable ‖φ (w i)‖
      ((ae_dirac_iff (measurableSet_le hφ.norm measurable_const)).2 le_rfl)
  rw [integral_finsetSum_measure fun i _ => (hint i).smul_measure (hc i)]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_smul_measure, integral_dirac' _ _ hφ.stronglyMeasurable, smul_eq_mul]

/-- A measurable function is integrable against a finite combination of Dirac masses. -/
private theorem multi_integrable_sum_dirac {B ι : Type*} [MeasurableSpace B] [Fintype ι]
    (c : ι → ℝ≥0∞) (hc : ∀ i, c i ≠ ∞) (w : ι → B) {φ : B → ℝ} (hφ : Measurable φ) :
    Integrable φ (∑ i, c i • Measure.dirac (w i)) :=
  integrable_finsetSum_measure.2 fun i _ => (Integrable.of_bound hφ.aestronglyMeasurable
    ‖φ (w i)‖ ((ae_dirac_iff (measurableSet_le hφ.norm measurable_const)).2 le_rfl)).smul_measure
      (hc i)

/-- Finite combinations of Dirac masses with measurable weights and points depend measurably on
the parameter. -/
private theorem multi_measurable_sum_dirac {A B ι : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [Fintype ι] {c : A → ι → ℝ≥0∞} (hc : ∀ i, Measurable fun a => c a i) {w : A → ι → B}
    (hw : ∀ i, Measurable fun a => w a i) :
    Measurable fun a => ∑ i, c a i • Measure.dirac (w a i) := by
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  simp_rw [multi_sum_dirac_apply _ _ _ hS]
  exact Finset.measurable_sum _ fun i _ =>
    (hc i).mul ((measurable_const.indicator hS).comp (hw i))

/-- The mass of a finite combination of Dirac masses with nonnegative real weights. -/
private theorem multi_sum_dirac_univ {B ι : Type*} [MeasurableSpace B] [Fintype ι]
    (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) (w : ι → B) :
    (∑ i, ENNReal.ofReal (c i) • Measure.dirac (w i)) Set.univ = ENNReal.ofReal (∑ i, c i) := by
  rw [multi_sum_dirac_apply _ _ _ MeasurableSet.univ, ENNReal.ofReal_sum_of_nonneg fun i _ => hc i]
  simp

/-- The integral against the composition of a measure with a kernel. -/
private theorem multi_integral_bind {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} (κ : Kernel A B) {φ : B → ℝ} (hφ : Integrable φ (μ.bind κ)) :
    ∫ b, φ b ∂(μ.bind κ) = ∫ a, ∫ b, φ b ∂(κ a) ∂μ := by
  rw [Measure.comp_eq_comp_const_apply] at hφ ⊢
  rw [Kernel.integral_comp hφ, Kernel.const_apply]

/-- The composition of a probability measure with a kernel of probability measures is a
probability measure. -/
private theorem multi_isProbabilityMeasure_bind {A B : Type*} [MeasurableSpace A]
    [MeasurableSpace B] {μ : Measure A} [IsProbabilityMeasure μ] (κ : Kernel A B)
    (hκ : ∀ a, κ a Set.univ = 1) : IsProbabilityMeasure (μ.bind κ) :=
  ⟨by rw [Measure.bind_apply MeasurableSet.univ κ.measurable.aemeasurable]; simp [hκ]⟩

/-! ### Sums over the sites of a gene -/

/-- **The expected weight of the sites of a gene**: for `m` independent sites with the pattern law
`R`, the expected sum over the sites of `f` is `m` times the expectation of `f` for one site. -/
private theorem multi_sum_prod_ofFn {Pat : Type*} [Fintype Pat] (R f : Pat → ℝ)
    (hR : ∑ y, R y = 1) (m : ℕ) :
    ∑ x : Fin m → Pat, (∏ i, R (x i)) * ((List.ofFn x).map f).sum = m * ∑ y, R y * f y := by
  have hj : ∀ j : Fin m, ∑ x : Fin m → Pat, (∏ i, R (x i)) * f (x j) = ∑ y, R y * f y := by
    intro j
    have h1 : ∀ x : Fin m → Pat, (∏ i, R (x i)) * f (x j) =
        ∏ i, R (x i) * (if i = j then f (x i) else 1) := by
      intro x
      rw [prod_mul_distrib, prod_ite_eq' univ j (fun i => f (x i))]
      simp
    simp_rw [h1]
    rw [← Fintype.prod_sum (fun i y => R y * (if i = j then f y else 1))]
    have h2 : ∀ i, ∑ y, R y * (if i = j then f y else 1) =
        if i = j then ∑ y, R y * f y else 1 := by
      intro i
      by_cases h : i = j <;> simp [h, hR]
    simp_rw [h2]
    rw [prod_ite_eq' univ j (fun _ => ∑ y, R y * f y)]
    simp
  simp_rw [List.map_ofFn, List.sum_ofFn, Function.comp_apply, mul_sum]
  rw [sum_comm]
  simp_rw [hj, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_sum]

/-! ### The unique maximum from the margins -/

/-- **The unique maximum from the margins** (as in the proof of Theorem 1): if each quartet tree of
the binary species tree has a larger weight `c` than each of its alternatives, the unrooted species
tree has a larger quartet support than every other binary tree. -/
private theorem multi_isUniqueMax_of_margin {σ : SpeciesTree X} (hσ : σ.IsBinary)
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

/-- The quartet support is additive in the weights. -/
private theorem multi_quartetSupport_add (w w' : QuartetTree X → ℝ) (T : Finset (Finset X)) :
    quartetSupport w T + quartetSupport w' T = quartetSupport (fun q => w q + w' q) T := by
  unfold quartetSupport
  rw [← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  split_ifs <;> simp

/-- The quartet support of a sum over a list of weights. -/
private theorem multi_list_sum_quartetSupport {β : Type*} (l : List β)
    (w : β → QuartetTree X → ℝ) (T : Finset (Finset X)) :
    (l.map fun x => quartetSupport (w x) T).sum =
      quartetSupport (fun q => (l.map fun x => w x q).sum) T := by
  induction l with
  | nil => simp [quartetSupport]
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih, multi_quartetSupport_add]

/-- The quartet support of a sum over a finite set of weights. -/
private theorem multi_sum_quartetSupport {ι : Type*} (S : Finset ι) (w : ι → QuartetTree X → ℝ)
    (T : Finset (Finset X)) :
    ∑ i ∈ S, quartetSupport (w i) T = quartetSupport (fun q => ∑ i ∈ S, w i q) T := by
  unfold quartetSupport
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  split_ifs <;> simp

/-! ### The weights of the sites -/

/-- The uniform frequencies are a positive distribution. -/
private theorem multi_isPosDistribution_uniformFreq : IsPosDistribution uniformFreq := by
  refine ⟨fun _ => by norm_num [uniformFreq], ?_⟩
  simp only [uniformFreq, sum_const, card_univ, nsmul_eq_mul]
  rw [show Fintype.card Nucleotide = 4 from rfl]
  norm_num

/-- The weight of a quartet tree under a CASTER-site scheme is bounded (premise 2). -/
private theorem multi_abs_quartetWeight_le {s : SiteScheme} (hs : s.IsCaster) (q : QuartetTree X)
    (m : X → Nucleotide) : |quartetWeight s.w q m| ≤ Fintype.card (X × X × X × X) / 4 := by
  have hw : ∀ a b c d, |s.w a b c d| ≤ 2 := by
    rcases hs with ⟨-, -, hw⟩ | ⟨κ, -, hπ, -, hw⟩
    · rw [hw]; exact (weights_bounded multi_isPosDistribution_uniformFreq).1
    · rw [hw]; exact (weights_bounded hπ).2.1
  unfold quartetWeight
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
  calc 1 / 8 * |∑ abcd : X × X × X × X, _| ≤ 1 / 8 * ∑ _abcd : X × X × X × X, (2 : ℝ) := by
        gcongr
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun abcd _ => ?_)
        split_ifs
        · exact hw _ _ _ _
        · simp
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring

/-- The weight of a quartet tree on a pattern is measurable in the parameters of the gene. -/
private theorem multi_measurable_quartetWeight {Ω' : Type*} [MeasurableSpace Ω']
    {s : Ω' → SiteScheme} (hs : IsSiteSchemeLaw s) (q : QuartetTree X) (y : X → Nucleotide) :
    Measurable fun ω => quartetWeight (s ω).w q y := by
  unfold quartetWeight
  refine Measurable.const_mul (Finset.measurable_sum _ fun abcd _ => ?_) _
  split_ifs
  · exact hs.measurable_w _ _ _ _
  · exact measurable_const

/-- A sum over a list of terms bounded by `B`. -/
private theorem multi_abs_list_sum_le {β : Type*} (l : List β) (f : β → ℝ) {B : ℝ}
    (hB : ∀ y, |f y| ≤ B) : |(l.map f).sum| ≤ B * l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    calc |f x + (l.map f).sum| ≤ |f x| + |(l.map f).sum| := abs_add_le _ _
      _ ≤ B + B * l.length := add_le_add (hB x) ih
      _ = B * (l.length + 1) := by ring

/-- **The strong law of large numbers** for independent copies of a datum with law `μ`: the
averages of an integrable function over the first `n` copies tend to its expectation almost surely. -/
private theorem multi_slln {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
    {f : E → ℝ} (hf : Measurable f) (hint : Integrable f μ) :
    ∀ᵐ g ∂(Measure.infinitePi fun _ : ℕ => μ),
      Tendsto (fun n : ℕ => (∑ i ∈ range n, f (g i)) / n) atTop (𝓝 (∫ e, f e ∂μ)) := by
  set P := Measure.infinitePi fun _ : ℕ => μ
  have hY : ∀ i, Measurable fun g : ℕ → E => f (g i) := fun i => hf.comp (measurable_pi_apply i)
  have hmap : ∀ i, P.map (fun g => g i) = μ := fun i => Measure.infinitePi_map_eval _ i
  have hint0 : Integrable (fun g : ℕ → E => f (g 0)) P :=
    (integrable_map_measure hf.aestronglyMeasurable (measurable_pi_apply 0).aemeasurable).1
      (by rw [hmap 0]; exact hint)
  have hind : Pairwise fun i j => IndepFun (fun g : ℕ → E => f (g i)) (fun g => f (g j)) P :=
    fun i j hij => (iIndepFun_infinitePi (P := fun _ => μ) (X := fun _ => f)
      (fun _ => hf)).indepFun hij
  have hident : ∀ i, IdentDistrib (fun g : ℕ → E => f (g i)) (fun g => f (g 0)) P P := fun i =>
    ⟨(hY i).aemeasurable, (hY 0).aemeasurable, by
      have h : ∀ j, P.map (fun g => f (g j)) = μ.map f := fun j => by
        rw [← hmap j, Measure.map_map hf (measurable_pi_apply j)]
        rfl
      rw [h i, h 0]⟩
  have hmean0 : ∫ g, f (g 0) ∂P = ∫ e, f e ∂μ := by
    rw [← hmap 0, integral_map (measurable_pi_apply 0).aemeasurable hf.aestronglyMeasurable]
  have := strong_law_ae_real (fun i (g : ℕ → E) => f (g i)) hint0 hind hident
  rw [hmean0] at this
  exact this

/-! ### The law of the pattern of a site on a tree -/

omit [Fintype X] in
/-- The clusters of a gene tree with distinct leaf labels contain the singletons of its leaves, are
nonempty, and are pairwise nested or disjoint. -/
private theorem multi_clusters_laminar (t : GeneTree X) (ht : t.leaves.Nodup) :
    (∀ x ∈ t.leafSet, {x} ∈ t.clusters) ∧ (∀ A ∈ t.clusters, A.Nonempty) ∧
      ∀ A ∈ t.clusters, ∀ B ∈ t.clusters, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B := by
  induction t with
  | leaf x =>
    refine ⟨fun y hy => ?_, fun A hA => ?_, fun A hA B hB => ?_⟩
    · rw [GeneTree.leafSet_leaf, mem_singleton] at hy
      subst hy
      simp [GeneTree.clusters]
    · rw [GeneTree.clusters, mem_singleton] at hA
      subst hA
      exact singleton_nonempty x
    · rw [GeneTree.clusters, mem_singleton] at hA hB
      subst hA hB
      exact Or.inl subset_rfl
  | node l r ihl ihr =>
    rw [GeneTree.leaves, List.nodup_append] at ht
    obtain ⟨hl, hr, hlr⟩ := ht
    have hdisj : Disjoint l.leafSet r.leafSet := by
      refine Finset.disjoint_left.2 fun a ha hb => ?_
      rw [GeneTree.mem_leafSet] at ha hb
      exact hlr a ha a hb rfl
    obtain ⟨hl1, hl2, hl3⟩ := ihl hl
    obtain ⟨hr1, hr2, hr3⟩ := ihr hr
    have hsubl : ∀ C ∈ l.clusters, C ⊆ l.leafSet ∪ r.leafSet := fun C hC =>
      (GeneTree.subset_leafSet_of_mem_clusters hC).trans subset_union_left
    have hsubr : ∀ C ∈ r.clusters, C ⊆ l.leafSet ∪ r.leafSet := fun C hC =>
      (GeneTree.subset_leafSet_of_mem_clusters hC).trans subset_union_right
    refine ⟨fun y hy => ?_, fun A hA => ?_, fun A hA B hB => ?_⟩
    · rw [GeneTree.leafSet_node, mem_union] at hy
      simp only [GeneTree.clusters, mem_insert, mem_union]
      rcases hy with hy | hy
      · exact Or.inr (Or.inl (hl1 y hy))
      · exact Or.inr (Or.inr (hr1 y hy))
    · simp only [GeneTree.clusters, mem_insert, mem_union] at hA
      rcases hA with rfl | hA | hA
      · obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ l.leaves_ne_nil
        exact ⟨y, mem_union_left _ (GeneTree.mem_leafSet.2 hy)⟩
      · exact hl2 A hA
      · exact hr2 A hA
    · simp only [GeneTree.clusters, mem_insert, mem_union] at hA hB
      rcases hA with rfl | hA | hA <;> rcases hB with rfl | hB | hB
      · exact Or.inl subset_rfl
      · exact Or.inr (Or.inl (hsubl B hB))
      · exact Or.inr (Or.inl (hsubr B hB))
      · exact Or.inl (hsubl A hA)
      · exact hl3 A hA B hB
      · exact Or.inr (Or.inr (hdisj.mono (GeneTree.subset_leafSet_of_mem_clusters hA)
          (GeneTree.subset_leafSet_of_mem_clusters hB)))
      · exact Or.inl (hsubr A hA)
      · exact Or.inr (Or.inr (hdisj.mono (GeneTree.subset_leafSet_of_mem_clusters hB)
          (GeneTree.subset_leafSet_of_mem_clusters hA)).symm)
      · exact hr3 A hA B hB


section TreeSum

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype X] [DecidableEq α] in
/-- A sum over the assignments of states to the clusters of `D` is a sum over the assignments to
the clusters of `D` other than `M` and over the state at `M`. -/
private theorem multi_sum_split {D : Finset (Finset X)} {M : Finset X} (hM : M ∈ D)
    (f : (D → α) → ℝ) :
    ∑ s, f s = ∑ s : D.erase M → α, ∑ j, f (fun A =>
      if h : A.1 = M then j else s ⟨A.1, mem_erase.2 ⟨h, A.2⟩⟩) := by
  let e : (D.erase M → α) × α ≃ (D → α) :=
    { toFun := fun p A => if h : A.1 = M then p.2 else p.1 ⟨A.1, mem_erase.2 ⟨h, A.2⟩⟩
      invFun := fun s => (fun A => s ⟨A.1, mem_of_mem_erase A.2⟩, s ⟨M, hM⟩)
      left_inv := by
        rintro ⟨s, j⟩
        ext A
        · simp [(mem_erase.1 A.2).1]
        · simp
      right_inv := by
        intro s
        funext A
        by_cases h : A.1 = M
        · simp only [h, dite_true]
          exact congrArg s (Subtype.ext h.symm)
        · simp [h] }
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv e (fun p => f (e p)) f (fun _ => rfl)).symm

/-- The weight of an assignment `t` of states to the clusters of `D ⊆ H`: `π` at the root, and the
transition probabilities along the edges above the clusters of `D` other than the root. -/
private def multi_weight (H D : Finset (Finset X)) (len : Finset X → ℝ) (π : α → ℝ)
    (Q : Matrix α α ℝ) (t : Finset X → α) : ℝ :=
  π (t univ) * ∏ A ∈ D.erase univ, transition Q (len A) (t (parentCluster H A)) (t A)

/-- An assignment of states to the clusters of `D`, extended to all sets by a fixed state. -/
private def multi_ext (D : Finset (Finset X)) (j₀ : α) (s : D → α) : Finset X → α :=
  fun A => if h : A ∈ D then s ⟨A, h⟩ else j₀

omit [Fintype α] [DecidableEq α] [Fintype X] in
/-- Extending an assignment on `D` that is split at `M` is updating the extension of its part on
`D` without `M`. -/
private theorem multi_ext_split {D : Finset (Finset X)} {M : Finset X} (hM : M ∈ D) (j₀ : α)
    (s : D.erase M → α) (j : α) :
    multi_ext D j₀ (fun A => if h : A.1 = M then j else s ⟨A.1, mem_erase.2 ⟨h, A.2⟩⟩) =
      Function.update (multi_ext (D.erase M) j₀ s) M j := by
  funext A
  by_cases hA : A = M
  · subst hA
    simp [multi_ext, hM]
  · rw [Function.update_of_ne hA]
    by_cases hAD : A ∈ D
    · have hAD' : A ∈ D.erase M := mem_erase.2 ⟨hA, hAD⟩
      simp [multi_ext, hAD, hAD', hA]
    · have hAD' : A ∉ D.erase M := fun h => hAD (mem_of_mem_erase h)
      simp [multi_ext, hAD, hAD']

/-- **The weights of the assignments sum to one** (summing out the states from the leaves of the
family up): for a family `D ⊆ H` of clusters of a hierarchy, containing the root and closed under
taking parents, with transition matrices whose rows sum to one. -/
private theorem multi_sum_weight {H : Finset (Finset X)} (hH : IsHierarchy H) (len : Finset X → ℝ)
    (π : α → ℝ) (Q : Matrix α α ℝ) (hrow : ∀ A i, ∑ j, transition Q (len A) i j = 1) (j₀ : α) :
    ∀ (n : ℕ) (D : Finset (Finset X)), D.card = n → D ⊆ H → univ ∈ D →
      (∀ A ∈ D, A ≠ univ → parentCluster H A ∈ D) →
      ∑ s : D → α, multi_weight H D len π Q (multi_ext D j₀ s) = ∑ j, π j := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro D hn hDH hu hcl
  by_cases hD : D.erase univ = ∅
  · rw [multi_sum_split hu]
    have : IsEmpty (D.erase univ) := by rw [hD]; infer_instance
    rw [Fintype.sum_unique]
    refine sum_congr rfl fun j _ => ?_
    rw [multi_ext_split hu, multi_weight, Function.update_self, prod_eq_one fun A hA => by
      rw [hD] at hA; exact absurd hA (notMem_empty A), mul_one]
  · obtain ⟨M, hM, hmin⟩ := (D.erase univ).exists_min_image card (nonempty_of_ne_empty hD)
    have hMD : M ∈ D := mem_of_mem_erase hM
    have hMu : M ≠ univ := ne_of_mem_erase hM
    have hnopar : ∀ A ∈ D, A ≠ univ → parentCluster H A ≠ M := by
      intro A hA hAu he
      have hlt : A ⊂ parentCluster H A := hH.ssubset_parentCluster (hDH hA) hAu
      rw [he] at hlt
      exact absurd (card_lt_card hlt) (not_lt.2 (hmin A (mem_erase.2 ⟨hAu, hA⟩)))
    have hparM : parentCluster H M ≠ M := fun he =>
      (hH.ssubset_parentCluster (hDH hMD) hMu).ne he.symm
    rw [multi_sum_split hMD]
    have hstep : ∀ (s : D.erase M → α) (j : α),
        multi_weight H D len π Q (multi_ext D j₀ (fun A =>
          if h : A.1 = M then j else s ⟨A.1, mem_erase.2 ⟨h, A.2⟩⟩)) =
        multi_weight H (D.erase M) len π Q (multi_ext (D.erase M) j₀ s) *
          transition Q (len M) (multi_ext (D.erase M) j₀ s (parentCluster H M)) j := by
      intro s j
      rw [multi_ext_split hMD]
      set t := multi_ext (D.erase M) j₀ s
      unfold multi_weight
      rw [Function.update_of_ne (Ne.symm hMu), ← mul_prod_erase (D.erase univ) _ hM,
        Function.update_of_ne hparM, Function.update_self, erase_right_comm]
      have hprod : ∏ A ∈ (D.erase M).erase univ,
          transition Q (len A) (Function.update t M j (parentCluster H A))
            (Function.update t M j A) =
          ∏ A ∈ (D.erase M).erase univ, transition Q (len A) (t (parentCluster H A)) (t A) := by
        refine prod_congr rfl fun A hA => ?_
        have hAu : A ≠ univ := ne_of_mem_erase hA
        have hAM : A ≠ M := ne_of_mem_erase (mem_of_mem_erase hA)
        have hAD := mem_of_mem_erase (mem_of_mem_erase hA)
        rw [Function.update_of_ne hAM, Function.update_of_ne (hnopar A hAD hAu)]
      rw [hprod]
      ring
    simp_rw [hstep, ← mul_sum, hrow, mul_one]
    refine ih _ ?_ _ rfl ((erase_subset _ _).trans hDH) (mem_erase.2 ⟨hMu.symm, hu⟩)
      (fun A hA hAu => mem_erase.2 ⟨hnopar A (mem_of_mem_erase hA) hAu,
        hcl A (mem_of_mem_erase hA) hAu⟩)
    rw [← hn]
    exact card_erase_lt_of_mem hMD

/-- **The pattern law on a tree sums to one** when the root law does: on a hierarchy, with
transition matrices whose rows sum to one, the sum over the patterns of `treePatternProb` is the
sum of `π`. -/
private theorem multi_sum_treePatternProb {H : Finset (Finset X)} (hH : IsHierarchy H)
    (len : Finset X → ℝ) (π : α → ℝ) (Q : Matrix α α ℝ) [Inhabited α]
    (hrow : ∀ A i, ∑ j, transition Q (len A) i j = 1) :
    ∑ y : X → α, treePatternProb H len π Q y = ∑ j, π j := by
  have key : ∀ s : H → α, (if h : univ ∈ H then π (s ⟨univ, h⟩) else 0) *
      ∏ A : H, (if hA : A.1 ≠ univ ∧ parentCluster H A.1 ∈ H then
        transition Q (len A.1) (s ⟨parentCluster H A.1, hA.2⟩) (s A) else 1) =
      multi_weight H H len π Q (multi_ext H default s) := by
    intro s
    simp only [hH.1, ↓reduceDIte, multi_weight]
    congr 1
    · simp [multi_ext, hH.1]
    · have h1 : ∀ A : H, (if hA : A.1 ≠ univ ∧ parentCluster H A.1 ∈ H then
          transition Q (len A.1) (s ⟨parentCluster H A.1, hA.2⟩) (s A) else 1) =
          (fun B => if B = univ then 1 else transition Q (len B)
            (multi_ext H default s (parentCluster H B)) (multi_ext H default s B)) A.1 := by
        intro A
        by_cases hAu : A.1 = univ
        · simp [hAu]
        · have hp := hH.parentCluster_mem A.2 hAu
          simp [hAu, hp, multi_ext, A.2]
      rw [Fintype.prod_congr _ _ h1, prod_coe_sort H (fun B => if B = univ then 1 else
        transition Q (len B) (multi_ext H default s (parentCluster H B)) (multi_ext H default s B)),
        ← mul_prod_erase H _ hH.1]
      simp only [↓reduceIte, one_mul]
      refine prod_congr rfl fun A hA => ?_
      simp [ne_of_mem_erase hA]
  have hleaf : ∀ (s : H → α) (c : ℝ),
      ∑ y : X → α, (if ∀ (a : X) (h : {a} ∈ H), s ⟨{a}, h⟩ = y a then c else 0) = c := by
    intro s c
    have hiff : ∀ y : X → α, (∀ (a : X) (h : {a} ∈ H), s ⟨{a}, h⟩ = y a) ↔
        (fun a => s ⟨{a}, hH.2.1 a⟩) = y := fun y =>
      ⟨fun h => funext fun a => h a _, fun h a ha => h ▸ rfl⟩
    simp_rw [hiff]
    simp
  unfold treePatternProb
  rw [sum_comm]
  simp_rw [hleaf, key]
  exact multi_sum_weight hH len π Q hrow default _ H rfl subset_rfl hH.1
    (fun A hA hAu => hH.parentCluster_mem hA hAu)

/-- The pattern law on a tree is nonnegative when the root law and the transition probabilities
along the edges are. -/
private theorem multi_treePatternProb_nonneg {H : Finset (Finset X)} (len : Finset X → ℝ)
    {π : α → ℝ} {Q : Matrix α α ℝ} (hπ : ∀ i, 0 ≤ π i)
    (hT : ∀ A ∈ H, A ≠ univ → ∀ i j, 0 ≤ transition Q (len A) i j) (y : X → α) :
    0 ≤ treePatternProb H len π Q y := by
  unfold treePatternProb
  refine sum_nonneg fun s _ => ?_
  have hprod : 0 ≤ ∏ A : H, (if hA : A.1 ≠ univ ∧ parentCluster H A.1 ∈ H then
      transition Q (len A.1) (s ⟨parentCluster H A.1, hA.2⟩) (s A) else 1) :=
    prod_nonneg fun A _ => by
      split_ifs with hA
      · exact hT A.1 A.2 hA.1 _ _
      · exact zero_le_one
  split_ifs with h1 h2
  · exact mul_nonneg (hπ _) hprod
  · rw [zero_mul]
  · exact le_rfl

end TreeSum

/-! ### The substitution models of CASTER-site -/

/-- A sum over the four nucleotides, term by term. -/
private theorem multi_sum_nucleotide (f : Nucleotide → ℝ) :
    ∑ x, f x = f .A + f .G + f .C + f .T := by
  rw [show (univ : Finset Nucleotide) = {.A, .G, .C, .T} by ext x; cases x <;> simp]
  simp [add_assoc]

/-- The rows of `withDiagonal q` sum to zero. -/
private theorem multi_withDiagonal_row_sum (q : Nucleotide → Nucleotide → ℝ) (x : Nucleotide) :
    ∑ y, withDiagonal q x y = 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
  simp only [withDiagonal, ite_true, neg_add_eq_zero]
  exact Finset.sum_congr rfl fun z hz => by simp [(Finset.ne_of_mem_erase hz).symm]

/-- **The models of CASTER-site** (JC69, F84 with positive frequencies and `κ ≥ 0`): the
frequencies form a distribution, the rows of the rate matrix sum to zero, and its off-diagonal
entries are nonnegative. -/
private theorem multi_scheme_facts {s : SiteScheme} (hs : s.IsCaster) :
    (∀ i, 0 ≤ s.π i) ∧ ∑ i, s.π i = 1 ∧ s.Q.mulVec (fun _ => 1) = 0 ∧
      ∀ x y, x ≠ y → 0 ≤ s.Q x y := by
  rcases hs with ⟨hπ, hQ, -⟩ | ⟨κ, hκ, hπ, hQ, -⟩
  · refine ⟨fun i => by rw [hπ, uniformFreq]; norm_num, by
      rw [hπ, multi_sum_nucleotide]; norm_num [uniformFreq], ?_, fun x y hxy => ?_⟩
    · funext x
      simp only [hQ, Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply]
      rw [multi_sum_nucleotide]
      cases x <;> norm_num [jc69Rate]
    · simp only [hQ, jc69Rate, hxy, ↓reduceIte]
      norm_num
  · obtain ⟨hpos, hsum⟩ := hπ
    rw [multi_sum_nucleotide] at hsum
    have hA := hpos .A
    have hG := hpos .G
    have hC := hpos .C
    have hT := hpos .T
    have hlam : 0 ≤ f84Lambda s.π κ := by
      unfold f84Lambda piR piY
      refine div_nonneg (by positivity) ?_
      have h1 : 0 ≤ 1 - s.π .A ^ 2 - s.π .G ^ 2 - s.π .C ^ 2 - s.π .T ^ 2 := by
        nlinarith [mul_pos hA hG, mul_pos hA hC, mul_pos hA hT, mul_pos hG hC, mul_pos hG hT,
          mul_pos hC hT]
      positivity
    refine ⟨fun i => (hpos i).le, by rw [multi_sum_nucleotide]; exact hsum, ?_,
      fun x y hxy => ?_⟩
    · funext x
      simp only [hQ, f84Rate, Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply,
        Matrix.smul_apply, smul_eq_mul]
      rw [← mul_sum, multi_withDiagonal_row_sum, mul_zero]
    · simp only [hQ, f84Rate, Matrix.smul_apply, smul_eq_mul, withDiagonal, hxy, ↓reduceIte]
      refine mul_nonneg hlam ?_
      have hR : 0 < piR s.π := by unfold piR; positivity
      have hY : 0 < piY s.π := by unfold piY; positivity
      have hy := (hpos y).le
      split_ifs <;> positivity

/-- The transition matrices of a rate matrix whose rows sum to zero have rows summing to one. -/
private theorem multi_sum_transition {Q : Matrix Nucleotide Nucleotide ℝ}
    (hQ : Q.mulVec (fun _ => 1) = 0) (ℓ : ℝ) (i : Nucleotide) : ∑ j, transition Q ℓ i j = 1 := by
  have := congrFun (Matrix.exp_smul_mulVec_one hQ ℓ) i
  simpa [Matrix.mulVec, dotProduct, transition] using this


/-! ### The pattern law of a site of a gene -/

section PatternLaw

variable {Ω' : Type*} [MeasurableSpace Ω']

/-- The clusters of the gene tree of the multispecies coalescent form a hierarchy. -/
private theorem multi_isHierarchy_mscGeneTree (σ : SpeciesTree X) (ω : MSCSources X) :
    IsHierarchy (mscGeneTree σ ω).tree.clusters := by
  obtain ⟨hnd, hleaf⟩ := mscGeneTree_leaves σ ω
  obtain ⟨h1, h2, h3⟩ := multi_clusters_laminar _ hnd
  exact ⟨hleaf ▸ GeneTree.leafSet_mem_clusters _, fun x => h1 x (hleaf ▸ mem_univ x), h2, h3⟩

/-- On a built gene tree with positive rates, the length in substitution units of the edge above a
cluster other than the root is nonnegative: the parent is not lower than its child. -/
private theorem multi_mscSuLength_nonneg (σ : SpeciesTree X) {r : MSCRateField X}
    (hr : ∀ D h, 0 < r D h) {ω : MSCSources X} (hT : (mscGeneTree σ ω).Built)
    {A : Finset X} (hA : A ∈ (mscGeneTree σ ω).tree.clusters) (hAu : A ≠ univ) :
    0 ≤ mscSuLength σ r (mscGeneTree σ ω) A := by
  have hH := multi_isHierarchy_mscGeneTree σ ω
  have hle : (mscGeneTree σ ω).height A ≤ (mscGeneTree σ ω).parentHeight A := by
    refine le_csInf ⟨_, univ, ⟨hH.1, ssubset_univ_iff.2 hAu⟩, rfl⟩ ?_
    rintro _ ⟨D, ⟨hD, hAD⟩, rfl⟩
    exact hT.height_mono hA hD hAD.subset
  exact intervalIntegral.integral_nonneg hle fun u _ => (hr _ _).le

/-- **The pattern law of a site is measurable** in the sources of the coalescent and the
parameters of the gene: it is a polynomial in the root frequencies and in the entries of the
transition matrices along the edges, whose lengths are measurable integrals of the rate field. -/
private theorem multi_measurable_patternProb (σ : SpeciesTree X) {ρ : Ω' → MSCRateField X}
    {s : Ω' → SiteScheme} (hρm : ∀ D, Measurable fun p : Ω' × ℝ => ρ p.1 D p.2)
    (hs : IsSiteSchemeLaw s) (y : X → Nucleotide) :
    Measurable fun p : MSCSources X × Ω' =>
      sitePatternProb (mscVariableGeneTree σ ρ p) (s p.2).π (s p.2).Q y := by
  have hQ : Measurable fun q : (Finset X → ℝ) × Ω' => (s q.2).Q :=
    measurable_pi_iff.2 fun x => measurable_pi_iff.2 fun z =>
      (hs.measurable_Q x z).comp measurable_snd
  have hexp : Continuous (fun M : Matrix Nucleotide Nucleotide ℝ => NormedSpace.exp M) := by
    open scoped Matrix.Norms.Operator in
    exact NormedSpace.exp_continuous
  have hcont : ∀ i j : Nucleotide,
      Continuous fun z : ℝ × Matrix Nucleotide Nucleotide ℝ => transition z.2 z.1 i j :=
    fun i j => ((continuous_apply j).comp (continuous_apply i)).comp
      (hexp.comp (continuous_fst.smul continuous_snd))
  have hT : ∀ (shp : Finset X × Finset (Finset X)) (A : Finset X) (i j : Nucleotide),
      Measurable fun q : (Finset X → ℝ) × Ω' => transition (s q.2).Q
        (∫ h in q.1 A..TimedTree.parentHeightOf shp q.1 A, ρ q.2 (mscBranchAt σ A h) h) i j := by
    intro shp A i j
    have hlen : Measurable fun q : (Finset X → ℝ) × Ω' =>
        ∫ h in q.1 A..TimedTree.parentHeightOf shp q.1 A, ρ q.2 (mscBranchAt σ A h) h :=
      measurable_intervalIntegral_prod (a := fun hv : Finset X → ℝ => hv A)
        (b := fun hv => TimedTree.parentHeightOf shp hv A)
        (g := fun ω' h => ρ ω' (mscBranchAt σ A h) h)
        (measurable_pi_apply A) (TimedTree.measurable_parentHeightOf shp A)
        (measurable_rate_mscBranchAt σ A hρm)
    exact Measurable.comp
      (g := fun z : ℝ × Matrix Nucleotide Nucleotide ℝ => transition z.2 z.1 i j)
      (f := fun q : (Finset X → ℝ) × Ω' =>
        ((∫ h in q.1 A..TimedTree.parentHeightOf shp q.1 A, ρ q.2 (mscBranchAt σ A h) h),
          (s q.2).Q))
      (hcont i j).measurable (hlen.prodMk hQ)
  refine (goodTree_mscGeneTree σ).measurable_comp_prod (Ω' := Ω')
    (fun shp q => treePatternProb shp.2 (fun C => ∫ h in q.1 C..TimedTree.parentHeightOf shp q.1 C,
      ρ q.2 (mscBranchAt σ C h) h) (s q.2).π (s q.2).Q y) (fun shp => ?_)
  unfold treePatternProb
  refine Finset.measurable_sum _ fun st _ => ?_
  by_cases hc : ∀ (a : X) (h : {a} ∈ shp.2), st ⟨{a}, h⟩ = y a
  · simp only [hc, implies_true, ↓reduceIte]
    refine Measurable.mul ?_ (Finset.measurable_prod _ fun A _ => ?_)
    · by_cases hu : (univ : Finset X) ∈ shp.2
      · simp only [hu, ↓reduceDIte]
        exact (hs.measurable_π _).comp measurable_snd
      · simp only [hu, ↓reduceDIte]
        exact measurable_const
    · by_cases hA : A.1 ≠ univ ∧ parentCluster shp.2 A.1 ∈ shp.2
      · simp only [hA.1, hA.2, ne_eq, not_false_eq_true, and_self, ↓reduceDIte]
        exact hT shp A.1 _ _
      · simp only [hA, ↓reduceDIte]
        exact measurable_const
  · simp only [hc, ↓reduceIte]
    exact measurable_const

end PatternLaw

/-! ### The laws of the data of a gene as compositions with kernels -/

omit [Fintype X] [DecidableEq X] in
/-- On the lists of patterns, with every set measurable, singletons are measurable. -/
private theorem multi_measurableSingletonClass_list :
    MeasurableSingletonClass (List (X → Nucleotide)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

attribute [local instance] multi_measurableSingletonClass_list

section Laws

variable {Ω' : Type*} [MeasurableSpace Ω']

/-- The pattern law of one site of the gene with sources and parameters `p`. -/
private def multi_P (σ : SpeciesTree X) (ρ : Ω' → MSCRateField X) (s : Ω' → SiteScheme)
    (p : MSCSources X × Ω') (y : X → Nucleotide) : ℝ :=
  sitePatternProb (mscVariableGeneTree σ ρ p) (s p.2).π (s p.2).Q y

/-- **The pattern law of a site is a probability law, measurable in the sources and the parameters
of the gene.** -/
private theorem multi_patternFacts {σ : SpeciesTree X} {ν : Measure Ω'}
    {ρ : Ω' → MSCRateField X} {s : Ω' → SiteScheme} (hρ : IsRateLaw ν ρ)
    (hs : IsSiteSchemeLaw s) :
    (∀ y, Measurable fun p => multi_P σ ρ s p y) ∧
      ∀ᵐ p ∂((mscSourcesLaw X).prod ν),
        (∀ y, 0 ≤ multi_P σ ρ s p y) ∧ ∑ y, multi_P σ ρ s p y = 1 := by
  have := hρ.probability
  refine ⟨multi_measurable_patternProb σ hρ.measurable hs, ?_⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_mscGeneTree_spec σ)] with p hp
  have hH := multi_isHierarchy_mscGeneTree σ p.1
  obtain ⟨hπ0, hπ1, hQrow, hQoff⟩ := multi_scheme_facts (hs.caster p.2)
  unfold multi_P sitePatternProb
  refine ⟨fun y => ?_, ?_⟩
  · exact multi_treePatternProb_nonneg _ hπ0 (fun A hA hAu i j => Matrix.exp_smul_nonneg hQoff
      (multi_mscSuLength_nonneg σ (hρ.pos p.2) hp.1 hA hAu) i j) y
  · have : Inhabited Nucleotide := ⟨.A⟩
    exact (multi_sum_treePatternProb hH _ _ _ fun A i => multi_sum_transition hQrow _ i).trans hπ1

/-- The law `P a` where it is a probability law, and a point mass elsewhere. -/
private def multi_fix {A : Type*} (P : A → (X → Nucleotide) → ℝ) (a : A) (y : X → Nucleotide) :
    ℝ :=
  if (∀ y, 0 ≤ P a y) ∧ ∑ y, P a y = 1 then P a y
  else if y = fun _ => Nucleotide.A then 1 else 0

/-- The corrected law is nonnegative. -/
private theorem multi_fix_nonneg {A : Type*} (P : A → (X → Nucleotide) → ℝ) (a : A)
    (y : X → Nucleotide) : 0 ≤ multi_fix P a y := by
  unfold multi_fix
  split_ifs with h h'
  · exact h.1 y
  · exact zero_le_one
  · exact le_rfl

/-- The corrected law sums to one. -/
private theorem multi_fix_sum {A : Type*} (P : A → (X → Nucleotide) → ℝ) (a : A) :
    ∑ y, multi_fix P a y = 1 := by
  unfold multi_fix
  split_ifs with h
  · exact h.2
  · simp

/-- Where `P a` is a probability law, the corrected law is `P a`. -/
private theorem multi_fix_eq {A : Type*} {P : A → (X → Nucleotide) → ℝ} {a : A}
    (h : (∀ y, 0 ≤ P a y) ∧ ∑ y, P a y = 1) : multi_fix P a = P a :=
  funext fun _ => by simp only [multi_fix, h.1, h.2, implies_true, and_self, ↓reduceIte]

/-- The corrected law is measurable in the parameter when `P` is. -/
private theorem multi_measurable_fix {A : Type*} [MeasurableSpace A]
    {P : A → (X → Nucleotide) → ℝ} (hP : ∀ y, Measurable fun a => P a y) (y : X → Nucleotide) :
    Measurable fun a => multi_fix P a y := by
  have hset : MeasurableSet {a | (∀ y, 0 ≤ P a y) ∧ ∑ y, P a y = 1} := by
    have : {a | (∀ y, 0 ≤ P a y) ∧ ∑ y, P a y = 1} =
        (⋂ y, {a | 0 ≤ P a y}) ∩ {a | ∑ y, P a y = 1} := by
      ext a
      simp
    rw [this]
    exact (MeasurableSet.iInter fun y => measurableSet_le measurable_const (hP y)).inter
      (measurableSet_eq_fun (Finset.measurable_sum _ fun y _ => hP y) measurable_const)
  exact Measurable.ite hset (hP y) measurable_const

/-- The kernel of one site: from the sources and parameters `a` of the gene, the data `(a, y)`
with the pattern `y` drawn from `R a`. -/
private def multi_siteKernel {A : Type*} [MeasurableSpace A] (R : A → (X → Nucleotide) → ℝ)
    (hR : ∀ y, Measurable fun a => R a y) : Kernel A (A × (X → Nucleotide)) :=
  ⟨fun a => ∑ y, ENNReal.ofReal (R a y) • Measure.dirac (a, y),
    multi_measurable_sum_dirac (fun y => ENNReal.measurable_ofReal.comp (hR y))
      (fun _ => measurable_id.prodMk measurable_const)⟩

/-- The law of the data of the sites of a gene depends measurably on its sources, parameters and
number of sites. -/
private theorem multi_measurable_listKernel {A : Type*} [MeasurableSpace A]
    (R : A → (X → Nucleotide) → ℝ) (hR : ∀ y, Measurable fun a => R a y) :
    Measurable fun q : A × ℕ => ∑ x : Fin q.2 → X → Nucleotide,
      ENNReal.ofReal (∏ i, R q.1 (x i)) • Measure.dirac (q.1, List.ofFn x) := by
  refine measurable_from_prod_countable_left fun m => ?_
  exact multi_measurable_sum_dirac (ι := Fin m → X → Nucleotide)
    (c := fun a x => ENNReal.ofReal (∏ i, R a (x i))) (w := fun a x => (a, List.ofFn x))
    (fun x => ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun i _ => hR (x i)))
    (fun _ => measurable_id.prodMk measurable_const)

/-- The kernel of the sites of a gene: from `(a, m)`, the data `(a, l)` with `l` a list of `m`
independent patterns with the law `R a`. -/
private def multi_listKernel {A : Type*} [MeasurableSpace A] (R : A → (X → Nucleotide) → ℝ)
    (hR : ∀ y, Measurable fun a => R a y) : Kernel (A × ℕ) (A × List (X → Nucleotide)) :=
  ⟨fun q => ∑ x : Fin q.2 → X → Nucleotide,
      ENNReal.ofReal (∏ i, R q.1 (x i)) • Measure.dirac (q.1, List.ofFn x),
    multi_measurable_listKernel R hR⟩

/-- The kernel of one site, applied. -/
private theorem multi_siteKernel_apply {A : Type*} [MeasurableSpace A]
    (R : A → (X → Nucleotide) → ℝ) (hR : ∀ y, Measurable fun a => R a y) (a : A) :
    multi_siteKernel R hR a = ∑ y, ENNReal.ofReal (R a y) • Measure.dirac (a, y) := rfl

/-- The kernel of the sites of a gene, applied. -/
private theorem multi_listKernel_apply {A : Type*} [MeasurableSpace A]
    (R : A → (X → Nucleotide) → ℝ) (hR : ∀ y, Measurable fun a => R a y) (a : A) (m : ℕ) :
    multi_listKernel R hR (a, m) = ∑ x : Fin m → X → Nucleotide,
      ENNReal.ofReal (∏ i, R a (x i)) • Measure.dirac (a, List.ofFn x) := rfl

/-- The kernel of one site gives probability measures. -/
private theorem multi_siteKernel_univ {A : Type*} [MeasurableSpace A]
    (P : A → (X → Nucleotide) → ℝ) (hR : ∀ y, Measurable fun a => multi_fix P a y) (a : A) :
    multi_siteKernel (multi_fix P) hR a Set.univ = 1 := by
  rw [multi_siteKernel_apply, multi_sum_dirac_univ _ (multi_fix_nonneg P a), multi_fix_sum,
    ENNReal.ofReal_one]

/-- The kernel of the sites of a gene gives probability measures. -/
private theorem multi_listKernel_univ {A : Type*} [MeasurableSpace A]
    (P : A → (X → Nucleotide) → ℝ) (hR : ∀ y, Measurable fun a => multi_fix P a y)
    (q : A × ℕ) : multi_listKernel (multi_fix P) hR q Set.univ = 1 := by
  obtain ⟨a, m⟩ := q
  rw [multi_listKernel_apply, multi_sum_dirac_univ _
    (fun x => prod_nonneg fun i _ => multi_fix_nonneg P a (x i)),
    ← Fintype.prod_sum (fun _ y => multi_fix P a y)]
  simp [multi_fix_sum]

/-- The law of one gene is the composition of the law of its sources and parameters with the kernel
of one site. -/
private theorem multi_siteGeneLaw_eq {σ : SpeciesTree X} {ν : Measure Ω'}
    {ρ : Ω' → MSCRateField X} {s : Ω' → SiteScheme}
    (hR : ∀ y, Measurable fun p => multi_fix (multi_P σ ρ s) p y)
    (hPae : ∀ᵐ p ∂((mscSourcesLaw X).prod ν),
      (∀ y, 0 ≤ multi_P σ ρ s p y) ∧ ∑ y, multi_P σ ρ s p y = 1) :
    siteGeneLaw σ ν ρ s = ((mscSourcesLaw X).prod ν).bind (multi_siteKernel _ hR) := by
  refine Measure.bind_congr_right ?_
  filter_upwards [hPae] with p hp
  rw [multi_siteKernel_apply, multi_fix_eq hp, patternMeasure,
    multi_dirac_prod_sum _ _ (fun _ => ENNReal.ofReal_ne_top)]
  rfl

/-- The law of the data of one gene with several sites is the composition of the law of its
sources, parameters and number of sites with the kernel of the sites. -/
private theorem multi_multiSiteGeneLaw_eq {σ : SpeciesTree X} {ν : Measure Ω'}
    [IsProbabilityMeasure ν] {ρ : Ω' → MSCRateField X} {s : Ω' → SiteScheme} {lawM : Measure ℕ}
    [IsProbabilityMeasure lawM]
    (hR : ∀ y, Measurable fun p => multi_fix (multi_P σ ρ s) p y)
    (hPae : ∀ᵐ p ∂((mscSourcesLaw X).prod ν),
      (∀ y, 0 ≤ multi_P σ ρ s p y) ∧ ∑ y, multi_P σ ρ s p y = 1) :
    multiSiteGeneLaw σ ν ρ s lawM =
      (((mscSourcesLaw X).prod ν).prod lawM).bind (multi_listKernel _ hR) := by
  refine Measure.bind_congr_right ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hPae] with q hq
  obtain ⟨p, m⟩ := q
  rw [multi_listKernel_apply, multi_fix_eq hq, listMeasure,
    multi_dirac_prod_sum _ _ (fun _ => ENNReal.ofReal_ne_top)]
  rfl

end Laws

/-- The law of the data of one gene with several sites is a probability measure. -/
theorem isProbabilityMeasure_multiSiteGeneLaw {σ : SpeciesTree X} {Ω' : Type*}
    [MeasurableSpace Ω'] {ν : Measure Ω'} {ρ : Ω' → MSCRateField X} {s : Ω' → SiteScheme}
    (hρ : IsRateLaw ν ρ) (hs : IsSiteSchemeLaw s) {lawM : Measure ℕ} [IsProbabilityMeasure lawM] :
    IsProbabilityMeasure (multiSiteGeneLaw σ ν ρ s lawM) := by
  have := hρ.probability
  obtain ⟨hPm, hPae⟩ := multi_patternFacts (σ := σ) hρ hs
  rw [multi_multiSiteGeneLaw_eq (multi_measurable_fix hPm) hPae]
  exact multi_isProbabilityMeasure_bind _ (multi_listKernel_univ _ _)

/-- **Several sites per gene keep consistency** (`supp:multi-site`): with a law `lawM` of the number
of sites per gene that has a finite mean and gives some gene a site, independent of the gene
trees, the probability that the species tree is the only binary tree of largest score tends to
one.

Given its sources and parameters, the `m` sites of a gene are independent with the law of one site,
and `m` is independent of them; so the expected weight of a quartet tree summed over the sites of
a gene is `E[m]` times its expected weight for one site, and premise 3 holds for the genes with
several sites (`premise3_site`, `E[m] > 0`). The weight of a gene is not bounded, since `m` is not,
but it is integrable (`|weight| ≤ C m`, `E[m] < ∞`), which is all the strong law of large numbers
needs: almost surely, for all large numbers of genes, every quartet tree of the species tree has a
larger total weight than each of its alternatives, and then the species tree is the unique
maximum of the score. -/
theorem theorem_multiSite {σ : SpeciesTree X} (hσ : σ.IsBinary) {Ω' : Type*}
    [MeasurableSpace Ω'] {ν : Measure Ω'} {ρ : Ω' → MSCRateField X} {s : Ω' → SiteScheme}
    (hρ : IsRateLaw ν ρ) (hs : IsSiteSchemeLaw s) {lawM : Measure ℕ} [IsProbabilityMeasure lawM]
    (hmean : ∑' m, lawM {m} * m < ∞) (hpos : lawM {0}ᶜ ≠ 0) :
    Tendsto (fun k => Measure.infinitePi (fun _ : ℕ => multiSiteGeneLaw σ ν ρ s lawM)
        {g | IsUniqueMax (multiSiteScore s k g) (unroot σ.clusters)}) atTop (𝓝 1) := by
  have := hρ.probability
  obtain ⟨hPm, hPae⟩ := multi_patternFacts (σ := σ) hρ hs
  set μ₀ := (mscSourcesLaw X).prod ν with hμ₀
  set R := multi_fix (multi_P σ ρ s) with hR_def
  have hRm : ∀ y, Measurable fun p => R p y := multi_measurable_fix hPm
  have hsite := multi_siteGeneLaw_eq (ν := ν) hRm hPae
  have hmulti := multi_multiSiteGeneLaw_eq (lawM := lawM) hRm hPae
  have : IsProbabilityMeasure (siteGeneLaw σ ν ρ s) := by
    rw [hsite]; exact multi_isProbabilityMeasure_bind _ (multi_siteKernel_univ _ _)
  have : IsProbabilityMeasure (multiSiteGeneLaw σ ν ρ s lawM) := by
    rw [hmulti]; exact multi_isProbabilityMeasure_bind _ (multi_listKernel_univ _ _)
  -- the weights of a quartet tree on one site and on the sites of a gene
  set B : ℝ := Fintype.card (X × X × X × X) / 4 with hB
  set F : QuartetTree X → Ω' → (X → Nucleotide) → ℝ := fun q ω y => quartetWeight (s ω).w q y
    with hF
  have hFm : ∀ q y, Measurable fun ω => F q ω y := multi_measurable_quartetWeight hs
  have hFB : ∀ q ω y, |F q ω y| ≤ B := fun q ω y => multi_abs_quartetWeight_le (hs.caster ω) q y
  set W : QuartetTree X → (MSCSources X × Ω') × List (X → Nucleotide) → ℝ :=
    fun q g => (g.2.map (F q g.1.2)).sum with hW
  have hWm : ∀ q, Measurable (W q) := by
    intro q
    refine measurable_from_prod_countable_left fun l => ?_
    induction l with
    | nil => simp only [hW, List.map_nil, List.sum_nil]; exact measurable_const
    | cons y l ih =>
      simp only [hW, List.map_cons, List.sum_cons] at ih ⊢
      exact ((hFm q y).comp measurable_snd).add ih
  -- the number of sites
  have hmint : Integrable (fun m : ℕ => (m : ℝ)) lawM := by
    refine ⟨Measurable.of_discrete.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_countable']
    refine lt_of_eq_of_lt (tsum_congr fun m => ?_) hmean
    rw [mul_comm]
    simp
  have hEm : 0 < ∫ m, (m : ℝ) ∂lawM := by
    rw [integral_pos_iff_support_of_nonneg (fun m => Nat.cast_nonneg m) hmint]
    have : Function.support (fun m : ℕ => (m : ℝ)) = {0}ᶜ := by
      ext m
      simp
    rw [this]
    exact pos_iff_ne_zero.2 hpos
  -- the expected gap for one gene, for a quartet tree of the species tree and an alternative
  set pairs := (univ : Finset (QuartetTree X × QuartetTree X)).filter
    fun p => Displays (unroot σ.clusters) p.1 ∧ p.2 ∈ p.1.alternatives with hpairs
  set Ψ : QuartetTree X × QuartetTree X → (MSCSources X × Ω') × List (X → Nucleotide) → ℝ :=
    fun p g => W p.1 g - W p.2 g with hΨ
  have hΨm : ∀ p, Measurable (Ψ p) := fun p => (hWm p.1).sub (hWm p.2)
  have hΨB : ∀ p g, |Ψ p g| ≤ 2 * B * g.2.length := fun p g => by
    have h1 := multi_abs_list_sum_le g.2 (F p.1 g.1.2) (hFB p.1 g.1.2)
    have h2 := multi_abs_list_sum_le g.2 (F p.2 g.1.2) (hFB p.2 g.1.2)
    calc |Ψ p g| ≤ |W p.1 g| + |W p.2 g| := abs_sub _ _
      _ ≤ _ := by simp only [hW]; linarith
  have hκsum : ∀ (a : MSCSources X × Ω') (m : ℕ), ∑ x : Fin m → X → Nucleotide, ∏ i, R a (x i) = 1 :=
    fun a m => by
      rw [← Fintype.prod_sum (fun _ y => R a y)]
      simp [hR_def, multi_fix_sum]
  have hΨint : ∀ p, Integrable (Ψ p) (multiSiteGeneLaw σ ν ρ s lawM) := by
    intro p
    rw [hmulti]
    refine (Measure.integrable_comp_iff (hΨm p).aestronglyMeasurable).2 ⟨ae_of_all _ fun q => ?_, ?_⟩
    · obtain ⟨a, m⟩ := q
      rw [multi_listKernel_apply]
      exact multi_integrable_sum_dirac _ (fun _ => ENNReal.ofReal_ne_top) _ (hΨm p)
    · refine Integrable.mono' ((hmint.comp_snd μ₀).const_mul (2 * B))
        ((hΨm p).norm.stronglyMeasurable.integral_kernel).aestronglyMeasurable
        (ae_of_all _ fun q => ?_)
      obtain ⟨a, m⟩ := q
      rw [multi_listKernel_apply, multi_integral_sum_dirac _ (fun _ => ENNReal.ofReal_ne_top) _
        (hΨm p).norm, Real.norm_eq_abs, abs_of_nonneg (sum_nonneg fun x _ => mul_nonneg
          ENNReal.toReal_nonneg (norm_nonneg _))]
      calc ∑ x : Fin m → X → Nucleotide, (ENNReal.ofReal (∏ i, R a (x i))).toReal *
            ‖Ψ p (a, List.ofFn x)‖
          ≤ ∑ x : Fin m → X → Nucleotide, (∏ i, R a (x i)) * (2 * B * m) := by
            refine sum_le_sum fun x _ => ?_
            rw [ENNReal.toReal_ofReal (prod_nonneg fun i _ => multi_fix_nonneg _ a (x i))]
            refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun i _ => multi_fix_nonneg _ a (x i))
            have := hΨB p (a, List.ofFn x)
            rwa [List.length_ofFn, ← Real.norm_eq_abs] at this
        _ = 2 * B * m := by rw [← sum_mul, hκsum, one_mul]
  have hgap : ∀ p ∈ pairs, 0 < ∫ g, Ψ p g ∂(multiSiteGeneLaw σ ν ρ s lawM) := by
    intro p hp
    set G : MSCSources X × Ω' → ℝ := fun a => ∑ y, R a y * (F p.1 a.2 y - F p.2 a.2 y) with hG
    -- one site
    set φ : (MSCSources X × Ω') × (X → Nucleotide) → ℝ :=
      fun e => F p.1 e.1.2 e.2 - F p.2 e.1.2 e.2 with hφ
    have hφm : Measurable φ := by
      refine measurable_from_prod_countable_left fun y => ?_
      exact ((hFm p.1 y).comp measurable_snd).sub ((hFm p.2 y).comp measurable_snd)
    have hφint : Integrable φ (siteGeneLaw σ ν ρ s) :=
      Integrable.of_bound hφm.aestronglyMeasurable (2 * B) (ae_of_all _ fun e => by
        rw [Real.norm_eq_abs]
        exact (abs_sub _ _).trans (by linarith [hFB p.1 e.1.2 e.2, hFB p.2 e.1.2 e.2]))
    have hsite_int : ∫ e, φ e ∂(siteGeneLaw σ ν ρ s) = ∫ a, G a ∂μ₀ := by
      rw [hsite] at hφint ⊢
      rw [multi_integral_bind _ hφint]
      refine integral_congr_ae (ae_of_all _ fun a => ?_)
      dsimp only
      rw [multi_siteKernel_apply, multi_integral_sum_dirac _ (fun _ => ENNReal.ofReal_ne_top) _ hφm]
      refine sum_congr rfl fun y _ => ?_
      rw [ENNReal.toReal_ofReal (multi_fix_nonneg _ a y)]
    have hsite_pos : 0 < ∫ e, φ e ∂(siteGeneLaw σ ν ρ s) := by
      have hint : ∀ q, Integrable (fun e : (MSCSources X × Ω') × (X → Nucleotide) =>
          quartetWeight (s e.1.2).w q e.2) (siteGeneLaw σ ν ρ s) := fun q =>
        Integrable.of_bound (measurable_from_prod_countable_left fun y =>
            (hFm q y).comp measurable_snd).aestronglyMeasurable B
          (ae_of_all _ fun e => hFB q e.1.2 e.2)
      simp only [hφ, hF]
      rw [integral_sub (hint _) (hint _), sub_pos]
      exact premise3_site hσ hρ hs (mem_filter.1 hp).2.1 (mem_filter.1 hp).2.2
    -- several sites
    have hmulti_int : ∫ g, Ψ p g ∂(multiSiteGeneLaw σ ν ρ s lawM) =
        ∫ q, G q.1 * (q.2 : ℝ) ∂(μ₀.prod lawM) := by
      have hint := hΨint p
      rw [hmulti] at hint ⊢
      rw [multi_integral_bind _ hint]
      refine integral_congr_ae (ae_of_all _ fun q => ?_)
      obtain ⟨a, m⟩ := q
      dsimp only
      rw [multi_listKernel_apply, multi_integral_sum_dirac _ (fun _ => ENNReal.ofReal_ne_top) _
        (hΨm p)]
      have := multi_sum_prod_ofFn (R a) (fun y => F p.1 a.2 y - F p.2 a.2 y)
        (multi_fix_sum _ a) m
      simp only [hG]
      rw [mul_comm, ← this]
      refine sum_congr rfl fun x _ => ?_
      rw [ENNReal.toReal_ofReal (prod_nonneg fun i _ => multi_fix_nonneg _ a (x i))]
      congr 1
      simp only [hΨ, hW, List.map_ofFn, List.sum_ofFn, Function.comp_apply, sum_sub_distrib]
    rw [hmulti_int, integral_prod_mul (f := G) (g := fun m : ℕ => (m : ℝ)), ← hsite_int]
    exact mul_pos hsite_pos hEm
  -- the strong law of large numbers for each pair
  set Pinf := Measure.infinitePi (fun _ : ℕ => multiSiteGeneLaw σ ν ρ s lawM) with hPinf
  have hslln : ∀ p, ∀ᵐ g ∂Pinf, Tendsto (fun n : ℕ => (∑ i ∈ range n, Ψ p (g i)) / n) atTop
      (𝓝 (∫ e, Ψ p e ∂(multiSiteGeneLaw σ ν ρ s lawM))) := fun p =>
    multi_slln _ (hΨm p) (hΨint p)
  have hev : ∀ᵐ g ∂Pinf, ∀ᶠ k in atTop, ∀ p ∈ pairs, 0 < ∑ i ∈ range k, Ψ p (g i) := by
    filter_upwards [ae_all_iff.2 hslln] with g hg
    refine (eventually_all_finset pairs).2 fun p hp => ?_
    filter_upwards [(hg p).eventually (lt_mem_nhds (hgap p hp)), eventually_gt_atTop 0]
      with n hn hn0
    exact (div_pos_iff_of_pos_right (Nat.cast_pos.2 hn0)).1 hn
  refine Astral.tendsto_measure_of_ae_eventually ?_
  filter_upwards [hev] with g hg
  filter_upwards [hg] with k hk
  have hscore : ∀ T, multiSiteScore s k g T =
      quartetSupport (fun q => ∑ i ∈ range k, W q (g i)) T := fun T => by
    rw [multiSiteScore, ← multi_sum_quartetSupport]
    refine sum_congr rfl fun i _ => ?_
    rw [multi_list_sum_quartetSupport]
  intro T hT hne
  rw [hscore, hscore]
  refine multi_isUniqueMax_of_margin hσ (fun q r hq hr => ?_) T hT hne
  have := hk (q, r) (mem_filter.2 ⟨mem_univ _, hq, hr⟩)
  simp only [hΨ, sum_sub_distrib] at this
  linarith

end Caster
