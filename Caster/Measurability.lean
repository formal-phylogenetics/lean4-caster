module

public import Phylogenetics.Models.SiteLaw
public import Wastral.Length.MSCTimes.VariableLaw

/-! # Measurability of the law of a pattern

The law of the site pattern of a gene is measurable in its coalescent sources and its parameters,
so that the law of the data given the sources and the parameters is a measurable kernel.

* `measurable_transition_apply`: an entry of the transition matrix `exp (ℓ • Q)` is measurable in
  the branch length and the rate matrix.
* `measurable_treePatternProb`: the pattern law on a rooted tree is measurable in the branch
  lengths, the frequencies and the rate matrix.
* `measurable_sitePatternProb`, `measurable_pairPatternProb`: the pattern law on the gene tree of
  the multispecies coalescent with the SU lengths of a rate field, by the measurability of the gene
  tree of lean4-wastral (`Wastral.goodTree_mscGeneTree`) and of the lengths of its edges.
* `measurable_dirac_prod_sum_dirac`: the law of the data given the sources and the parameters,
  `δ_p ⊗ ∑ₓ P(p, x) δₓ`, is a measurable kernel when `P` is measurable in `p`.
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory

namespace Caster

/-- The exponential of `ℓ • Q` is continuous in `(ℓ, Q)`. -/
private theorem continuous_exp_smul {α : Type*} [Fintype α] [DecidableEq α] :
    Continuous fun w : ℝ × Matrix α α ℝ => NormedSpace.exp (w.1 • w.2) := by
  open scoped Matrix.Norms.Operator in
  exact NormedSpace.exp_continuous.comp (continuous_fst.smul continuous_snd)

/-- An entry of the transition matrix is measurable in the branch length and the rate matrix. -/
theorem measurable_transition_apply {α : Type*} [Fintype α] [DecidableEq α] {β : Type*}
    [MeasurableSpace β] {ℓ : β → ℝ} {Q : β → Matrix α α ℝ} (hℓ : Measurable ℓ)
    (hQ : ∀ a b, Measurable fun z => Q z a b) (a b : α) :
    Measurable fun z => Phylogenetics.transition (Q z) (ℓ z) a b := by
  have hm : Measurable fun z => (ℓ z, Q z) := hℓ.prodMk (Measurable.of_eval_matrix Q hQ)
  have h0 : Measurable fun M : Matrix α α ℝ => M a b := Matrix.measurable_apply
  have h1 : Measurable fun w : ℝ × Matrix α α ℝ => NormedSpace.exp (w.1 • w.2) a b :=
    h0.comp continuous_exp_smul.measurable
  exact h1.comp hm

/-- The pattern law on a rooted tree is measurable in the branch lengths, the frequencies and the
rate matrix: a finite sum of products of frequencies and of entries of transition matrices. -/
theorem measurable_treePatternProb {α : Type*} [Fintype α] [DecidableEq α] {X : Type*} [Fintype X]
    [DecidableEq X] {β : Type*} [MeasurableSpace β] (H : Finset (Finset X))
    {len : β → Finset X → ℝ} {π : β → α → ℝ} {Q : β → Matrix α α ℝ}
    (hlen : ∀ C, Measurable fun z => len z C) (hπ : ∀ a, Measurable fun z => π z a)
    (hQ : ∀ a b, Measurable fun z => Q z a b) (x : X → α) :
    Measurable fun z => Phylogenetics.treePatternProb H (len z) (π z) (Q z) x := by
  unfold Phylogenetics.treePatternProb
  refine Finset.measurable_sum _ fun s _ => ?_
  by_cases hc : ∀ (a : X) (h : {a} ∈ H), s ⟨{a}, h⟩ = x a
  · simp only [ite_eq_left_of_eq_true _ _ (eq_true hc)]
    refine Measurable.mul ?_ (Finset.measurable_prod _ fun A _ => ?_)
    · by_cases hu : (univ : Finset X) ∈ H
      · simp only [dite_eq_left_of_eq_true (eq_true hu)]
        exact hπ _
      · simp only [dite_eq_right_of_eq_false (eq_false hu)]
        exact measurable_const
    · by_cases hA : A.1 ≠ univ ∧ Phylogenetics.parentCluster H A.1 ∈ H
      · simp only [dite_eq_left_of_eq_true (eq_true hA)]
        exact measurable_transition_apply (hlen A.1) hQ _ _
      · simp only [dite_eq_right_of_eq_false (eq_false hA)]
        exact measurable_const
  · simp only [ite_eq_right_of_eq_false _ _ (eq_false hc)]
    exact measurable_const

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **The law of the site pattern of a gene is measurable** in its coalescent sources and its
parameters: the gene tree of the sources has measurable fibers and heights
(`Wastral.goodTree_mscGeneTree`), the lengths of its edges are interval integrals of a jointly
measurable rate between measurable heights, and the pattern law is measurable in the lengths and
the model. -/
theorem measurable_sitePatternProb (σ : Phylogenetics.SpeciesTree X) {Ω' : Type*}
    [MeasurableSpace Ω'] {ρ : Ω' → Wastral.MSCRateField X}
    (hρ : ∀ D, Measurable fun p : Ω' × ℝ => ρ p.1 D p.2) {π : Ω' → Phylogenetics.Nucleotide → ℝ}
    {Q : Ω' → Matrix Phylogenetics.Nucleotide Phylogenetics.Nucleotide ℝ}
    (hπ : ∀ a, Measurable fun ω => π ω a) (hQ : ∀ a b, Measurable fun ω => Q ω a b)
    (x : X → Phylogenetics.Nucleotide) :
    Measurable fun p : Phylogenetics.MSCSources X × Ω' =>
      Phylogenetics.treePatternProb (Wastral.mscVariableGeneTree σ ρ p).tree.clusters
        (Wastral.mscVariableGeneTree σ ρ p).len (π p.2) (Q p.2) x := by
  have := (Wastral.goodTree_mscGeneTree σ).measurable_comp_prod (Ω' := Ω')
    (fun s z => Phylogenetics.treePatternProb s.2
      (fun C => ∫ h in z.1 C..Wastral.TimedTree.parentHeightOf s z.1 C,
        ρ z.2 (Wastral.mscBranchAt σ C h) h)
      (π z.2) (Q z.2) x) fun s => ?_
  · exact this
  · refine measurable_treePatternProb s.2 (fun C => ?_) (fun a => (hπ a).comp measurable_snd)
      (fun a b => (hQ a b).comp measurable_snd) x
    exact measurable_intervalIntegral_prod (g := fun ω' h => ρ ω' (Wastral.mscBranchAt σ C h) h)
      (measurable_pi_apply C) (Wastral.TimedTree.measurable_parentHeightOf s C)
      (Wastral.measurable_rate_mscBranchAt σ C hρ)

/-- The law of the pattern of a pair of sites of a gene is measurable in its sources and
parameters. -/
theorem measurable_pairPatternProb (σ : Phylogenetics.SpeciesTree X) {Ω' : Type*}
    [MeasurableSpace Ω'] {ρ : Ω' → Wastral.MSCRateField X}
    (hρ : ∀ D, Measurable fun p : Ω' × ℝ => ρ p.1 D p.2) {π : Ω' → Phylogenetics.Nucleotide → ℝ}
    {Q : Ω' → Matrix Phylogenetics.Nucleotide Phylogenetics.Nucleotide ℝ}
    (hπ : ∀ a, Measurable fun ω => π ω a) (hQ : ∀ a b, Measurable fun ω => Q ω a b)
    (x : X → Phylogenetics.Nucleotide × Phylogenetics.Nucleotide) :
    Measurable fun p : Phylogenetics.MSCSources X × Ω' =>
      Phylogenetics.treePairProb (Wastral.mscVariableGeneTree σ ρ p).tree.clusters
        (Wastral.mscVariableGeneTree σ ρ p).len (π p.2) (Q p.2) x :=
  (measurable_sitePatternProb σ hρ hπ hQ fun a => (x a).1).mul
    (measurable_sitePatternProb σ hρ hπ hQ fun a => (x a).2)

/-- A sum of weighted Dirac masses at the points of a finite type is a finite measure. -/
theorem isFiniteMeasure_sum_dirac {α : Type*} [Fintype α] [MeasurableSpace α] (p : α → ℝ) :
    IsFiniteMeasure (∑ x, ENNReal.ofReal (p x) • Measure.dirac x) := by
  constructor
  simp only [sum_apply, smul_apply, smul_eq_mul,
    measure_univ, mul_one]
  exact ENNReal.sum_lt_top.2 fun _ _ => ENNReal.ofReal_lt_top

/-- **The law of the data given the sources and the parameters is a measurable kernel** when the
law of the pattern is measurable in them. -/
theorem measurable_dirac_prod_sum_dirac {E α : Type*} [MeasurableSpace E] [Fintype α]
    [MeasurableSpace α] {P : E → α → ℝ} (hP : ∀ x, Measurable fun p => P p x) :
    Measurable fun p => (Measure.dirac p).prod (∑ x, ENNReal.ofReal (P p x) • Measure.dirac x) := by
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  have h : ∀ p, (Measure.dirac p).prod (∑ x, ENNReal.ofReal (P p x) • Measure.dirac x) S =
      ∑ x, ENNReal.ofReal (P p x) * S.indicator 1 (p, x) := by
    intro p
    have := isFiniteMeasure_sum_dirac (P p)
    rw [Measure.dirac_prod, Measure.map_apply measurable_prodMk_left hS]
    simp only [sum_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurable_prodMk_left hS)]
    rfl
  simp_rw [h]
  refine Finset.measurable_sum _ fun x _ => (ENNReal.measurable_ofReal.comp (hP x)).mul ?_
  exact (measurable_const.indicator hS).comp (measurable_id.prodMk measurable_const)

end Caster
