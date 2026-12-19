module

public import Caster.Switching.Gene
public import Caster.Switching.PerTree
public import Caster.Switching.Score

/-!
# From a gap on every gene tree to the rival winning

* `jcPairScheme`, `isPairSchemeLaw_jc`: the CASTER-pair scheme of JC69, a law of schemes allowed by
  Remark 2 (JC69 is F81, hence LM1).
* `sum_pathEdges_eq_pairLength`, `mscBranchAt_singleton_cases`: the path between two taxa, and
  the branches along the lineage of a taxon.
* `switch_tendsto`: on a species tree `σ` with rates `ρ` allowed by Remark 2, if the difference of
  the quartet supports of a rival tree `T` and of the species tree under weights `W` read on whole
  columns is a bounded function `D` of the pair of columns, and the expectation of `D` on the gene
  tree of every draw of the coalescent (with nonnegative waiting times) is at least `c > 0`, then
  the probability that `T` has a larger score than the species tree tends to one.
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory Filter Topology Phylogenetics Phylogenetics.Nucleotide
  Wastral

namespace Caster

/-- The CASTER-pair scheme of JC69 (with the LM1 weights, which the scores of `columnScore` do not
use). -/
def jcPairScheme : Unit → PairScheme := fun _ => ⟨uniformFreq, jc69Rate, lm1Weight uniformFreq⟩

/-- JC69 is F81 with the uniform frequencies and the rate `4/3`. -/
theorem jc69Rate_eq_f81 : jc69Rate = f81Rate uniformFreq (4 / 3) := by
  ext x y
  unfold jc69Rate f81Rate withDiagonal
  by_cases hxy : x = y
  · subst hxy
    rw [ite_eq_left rfl, ite_eq_left rfl]
    simp only [uniformFreq, sum_const, card_erase_of_mem (mem_univ x), Finset.card_univ,
      show Fintype.card Nucleotide = 4 from rfl, nsmul_eq_mul]
    norm_num
  · rw [ite_eq_right hxy, ite_eq_right hxy]
    norm_num [uniformFreq]

/-- **The JC69 scheme is a law of CASTER-pair schemes** (Remark 2): JC69 is F81, hence LM1. -/
theorem isPairSchemeLaw_jc : IsPairSchemeLaw jcPairScheme := by
  have hF : IsF81 uniformFreq jc69Rate :=
    ⟨isPosDistribution_uniformFreq, 4 / 3, by norm_num, jc69Rate_eq_f81⟩
  obtain ⟨α, β, γ, δ, hp, hQ⟩ := (isLMi_of_isF81 hF).1
  exact ⟨fun _ => ⟨α, β, γ, δ, Or.inl ⟨hp, hQ, rfl⟩⟩, fun _ => measurable_const,
    fun _ _ => measurable_const, fun _ _ _ _ => measurable_const⟩

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The gene tree of a draw with nonnegative waiting times is a rooted binary tree on all the taxa,
with nonnegative SU lengths for nonnegative rates. -/
theorem gene_binary_len (σ : SpeciesTree X) {ω : MSCSources X} (hw : ∀ A n, 0 ≤ ω.wait A n)
    {r : MSCRateField X} (hr : ∀ D h, 0 ≤ r D h) :
    IsBinaryHierarchy (mscGeneTree σ ω).tree.clusters ∧
      ∀ A ∈ (mscGeneTree σ ω).tree.clusters, A ≠ univ →
        0 ≤ mscSuLength σ r (mscGeneTree σ ω) A := by
  obtain ⟨hB, hl, -⟩ := mscGeneTree_spec σ hw
  have h := cons_isBinaryClusterTree_of_built hB
  rw [hl] at h
  refine ⟨isBinaryHierarchy_iff_card_childClusters.2 ⟨h.isHierarchy, h.binary⟩, ?_⟩
  intro A hA hAu
  have hAe : A ∈ (Wastral.TimedTree.toGeneTreeData (mscGeneTree σ ω)).edges :=
    mem_erase.2 ⟨fun h' => hAu (h'.trans hl), hA⟩
  have := Wastral.TimedTree.Built.len_nonneg hB A hAe
  simp only [TimedTree.toGeneTreeData, sub_nonneg] at this
  exact intervalIntegral.integral_nonneg this fun u _ => hr _ _

/-- The sum of the lengths of the edges between `a` and `d` is the length of the path between
them. -/
theorem sum_pathEdges_eq_pairLength (G : GeneTreeData X) (hl : G.tree.leafSet = univ) {a d : X}
    (had : a ≠ d) : ∑ C ∈ pathEdges G.tree.clusters a d, G.len C = G.pairLength {a, d} := by
  unfold pathEdges GeneTreeData.pairLength GeneTreeData.edges
  congr 1
  ext C
  simp only [mem_filter, mem_erase, hl, Finset.card_inter_pair C had]
  constructor
  · rintro ⟨hC, h | h⟩
    · refine ⟨⟨fun hCu => h.2 (hCu ▸ mem_univ d), hC⟩, ?_⟩
      simp [h.1, h.2]
    · refine ⟨⟨fun hCu => h.2 (hCu ▸ mem_univ a), hC⟩, ?_⟩
      simp [h.1, h.2]
  · rintro ⟨⟨-, hC⟩, h⟩
    refine ⟨hC, ?_⟩
    by_cases ha : a ∈ C <;> by_cases hd : d ∈ C <;> simp_all

/-- The branch of the lineage of `x` at any height is empty (below the leaf) or contains `x`. -/
theorem mscBranchAt_singleton_cases (σ : SpeciesTree X) (x : X) (h : ℝ) :
    mscBranchAt σ {x} h = ∅ ∨ x ∈ mscBranchAt σ {x} h := by
  unfold mscBranchAt
  by_cases hF : (σ.clusters.filter fun D => {x} ⊆ D ∧ speciesHeight σ D ≤ h).Nonempty
  · obtain ⟨D, hD⟩ := hF
    right
    exact (le_sup (f := id) hD) ((mem_filter.1 hD).2.1 (mem_singleton_self x))
  · left
    rw [not_nonempty_iff_eq_empty.1 hF, sup_empty]
    rfl

/-- **From a gap on every gene tree to the rival winning.** -/
theorem switch_tendsto (σ : SpeciesTree X) {ρ : Unit → MSCRateField X}
    (hρ : IsRateLaw (Measure.dirac ()) ρ)
    (W : (Nucleotide → ℝ) → (X → Nucleotide × Nucleotide) → Nucleotide × Nucleotide →
      Nucleotide × Nucleotide → Nucleotide × Nucleotide → Nucleotide × Nucleotide → ℝ)
    (T : Finset (Finset X)) (D : (X → Nucleotide × Nucleotide) → ℝ) {K : ℝ}
    (hDK : ∀ m, |D m| ≤ K)
    (hD : ∀ m, quartetSupport (fun q => quartetWeight (W uniformFreq m) q m) T -
      quartetSupport (fun q => quartetWeight (W uniformFreq m) q m) (unroot σ.clusters) = D m)
    {c : ℝ} (hc : 0 < c)
    (hgap : ∀ ω : MSCSources X, (∀ A n, 0 ≤ ω.wait A n) →
      c ≤ ∑ m, pairPatternProb (mscVariableGeneTree σ ρ (ω, ())) uniformFreq jc69Rate m * D m) :
    Tendsto (fun k => Measure.infinitePi
        (fun _ : ℕ => pairGeneLaw σ (Measure.dirac ()) ρ jcPairScheme)
        {g | columnScore W jcPairScheme k g (unroot σ.clusters) <
          columnScore W jcPairScheme k g T}) atTop (𝓝 1) := by
  have hs := isPairSchemeLaw_jc
  have := isProbabilityMeasure_pairGeneLaw (σ := σ) hρ hs
  have := hρ.probability
  set P : MSCSources X × Unit → (X → Nucleotide × Nucleotide) → ℝ :=
    fun p m => pairPatternProb (mscVariableGeneTree σ ρ p) uniformFreq jc69Rate m
  have hPm : ∀ m, Measurable fun p => P p m := fun m =>
    measurable_pairPatternProb σ hρ.measurable (π := fun _ => uniformFreq)
      (Q := fun _ => jc69Rate) (fun _ => measurable_const) (fun _ _ => measurable_const) m
  have hae : ∀ᵐ p ∂((mscSourcesLaw X).prod (Measure.dirac ())), ∀ A n, 0 ≤ p.1.wait A n :=
    Measure.quasiMeasurePreserving_fst.ae ae_mscWait_nonneg
  have hPprob : ∀ p : MSCSources X × Unit, (∀ A n, 0 ≤ p.1.wait A n) →
      (∀ m, 0 ≤ P p m) ∧ ∑ m, P p m = 1 := fun p hw => by
    obtain ⟨hH, hlen⟩ := gene_binary_len σ hw (r := ρ p.2) fun D h => (hρ.pos p.2 D h).le
    have := cons_nonempty_of_speciesTree σ
    exact cons_treePairProb_sum hH.1 hlen sw_isRateMatrix_jc69 sw_isStationary_jc69
      (fun _ => by norm_num [uniformFreq]) sw_sum_uniformFreq
  have hP0 : ∀ᵐ p ∂((mscSourcesLaw X).prod (Measure.dirac ())), ∀ m, 0 ≤ P p m :=
    hae.mono fun p hp => (hPprob p hp).1
  have hP1 : ∀ᵐ p ∂((mscSourcesLaw X).prod (Measure.dirac ())), ∑ m, P p m = 1 :=
    hae.mono fun p hp => (hPprob p hp).2
  have hDm : Measurable D := measurable_of_countable D
  set F : (MSCSources X × Unit) × (X → Nucleotide × Nucleotide) → ℝ := fun e => D e.2
  have hFm : Measurable F := hDm.comp measurable_snd
  have hint : ∫ e, F e ∂(pairGeneLaw σ (Measure.dirac ()) ρ jcPairScheme) =
      ∫ p, ∑ m, P p m * D m ∂((mscSourcesLaw X).prod (Measure.dirac ())) :=
    cons_integral_bind_pattern hPm hP0 hP1 (f := F) hFm fun e => hDK e.2
  have hpos : 0 < ∫ e, F e ∂(pairGeneLaw σ (Measure.dirac ()) ρ jcPairScheme) := by
    rw [hint]
    have hmeas : Measurable fun p => ∑ m, P p m * D m :=
      Finset.measurable_sum _ fun m _ => (hPm m).mul measurable_const
    have hi : Integrable (fun p => ∑ m, P p m * D m)
        ((mscSourcesLaw X).prod (Measure.dirac ())) := by
      refine Integrable.of_bound hmeas.aestronglyMeasurable K ?_
      filter_upwards [hP0, hP1] with p hp0 hp1
      rw [Real.norm_eq_abs]
      calc |∑ m, P p m * D m| ≤ ∑ m, |P p m * D m| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ m, P p m * K := sum_le_sum fun m _ => by
            rw [abs_mul, abs_of_nonneg (hp0 m)]
            exact mul_le_mul_of_nonneg_left (hDK m) (hp0 m)
        _ = K := by rw [← sum_mul, hp1, one_mul]
    have hle : ∫ _p, c ∂((mscSourcesLaw X).prod (Measure.dirac ())) ≤
        ∫ p, ∑ m, P p m * D m ∂((mscSourcesLaw X).prod (Measure.dirac ())) :=
      integral_mono_ae (integrable_const c) hi (hae.mono fun p hp => hgap p.1 hp)
    rw [integral_const, probReal_univ, one_smul] at hle
    linarith
  have h := tendsto_prob_sum_pos hFm (fun e => hDK e.2) hpos
  refine h.congr fun k => ?_
  congr 1
  ext g
  simp only [Set.mem_ofPred_eq, columnScore, F, ← hD, sum_sub_distrib, sub_pos]
  rfl

end Caster
