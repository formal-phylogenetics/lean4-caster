module

public import Caster.Switching.Core

/-!
# CASTER-pair's switching of weights is not statistically consistent

Zhang, Nielsen, Mirarab (2025), supplementary "Site pairing and model heterogeneity" (p. S11-S12):
"For site pairs with fewer than four unique nucleotide letters (indicating low mutation rates), we
sum the weights from LM1, LM2 and LM3. This reduces the statistical guarantees proved so far to a
4-parameter model F81 and a 3-parameter model K81", and "With additional counters, CASTER-pair is
still statistically consistent under simpler models such as F81 and K81."

The rule of the paper reads the letters of the whole columns, over all the species:

* without grouping (`nodropWeight`), a pair of sites gets the LM1 weights when both sites have four
  distinct letters and `LM1 + LM2 + LM3` otherwise;
* for large alignments (`n ≥ 20`) the sites are first grouped by their number of distinct letters
  and paired within a group (`groupedWeight`: a pair counts only when its two sites have the same
  number of letters).

The statement that holds is the consistency of the summed weights `LM1 + LM2 + LM3` on every pair
under F81 and K81 (`theorem1_pair_sum`). The theorems below show that the switching weights are not
consistent under F81 and K81, in Theorem 1's model.

* `nodrop_not_consistent` (`supp:switch`): on a species tree on five species, under JC69 (a case of
  both F81 and K81) with positive bounded rates varying across the branches of the species tree and
  one pair of sites per gene (`pairGeneLaw`), a binary tree other than the species tree has a larger
  score under the switching weights with probability tending to one;
  `exists_nodrop_not_consistent` states it in the form of Theorem 1.
* `nodrop_tree_gap_neg` (`supp:switch`): on one gene tree with five leaves and topology `ab|cd` on
  `a, b, c, d`, the expected switching weight of `ad|bc` exceeds that of `ab|cd`: the structure of
  Proposition 2 fails for the switching weights.
* `grouped_tree_gap_neg` (`supp:switch`): the same for the grouped weights on one gene tree with
  four leaves (`ac|bd` against `ab|cd`).
* `grouped_not_consistent` (`supp:switch`): the grouped weights on four species under the same
  model. The paper groups sites only for `n ≥ 20` species, so this refutes the grouped rule as a
  method, not the claim at four species.

**The proofs.** The rates are small along the lineages of `a` and `d` (`a` and `b` for the grouped
rule) and large on the pendant branches of the other species, so on every gene tree the letters of
`a` and `d` nearly agree and the other letters are nearly independent and uniform: the JC69 law of
a site is within `10⁻⁴` in total variation of the degenerate law (`treePatternProb_close`). Under
the degenerate law the switching weights favour the quartet trees that pair `a` with `d` by `1/256`
per quartet (`degExpect_nodrop`), the grouped weights favour `ac|bd` over `ab|cd` by `3/64`
(`degExpect_grouped`), so the expected difference of the scores of the rival and of the species
tree is positive on every gene tree, and the strong law of large numbers concludes
(`switch_tendsto`).
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory Filter Topology Phylogenetics Phylogenetics.Nucleotide
  Wastral

namespace Caster

/-! ### Five species: the switching weights -/

/-- The clusters of the species tree `((((a,b),d),c),e)` on `a, b, c, d, e = 0, …, 4`. -/
def sw5Clusters : Finset (Finset (Fin 5)) :=
  {univ, {0, 1, 2, 3}, {0, 1, 3}, {0, 1}, {0}, {1}, {2}, {3}, {4}}

/-- The species tree `((((a,b),d),c),e)`, every branch of length one coalescent unit. -/
def sw5Species : SpeciesTree (Fin 5) where
  clusters := sw5Clusters
  univ_mem := by decide
  singleton_mem := by decide
  nonempty_of_mem := by decide
  laminar := by decide
  length := fun _ => 1
  length_pos := fun _ _ _ => one_pos

/-- The clusters of the rival tree `((((a,d),b),c),e)`. -/
def sw5RivalClusters : Finset (Finset (Fin 5)) :=
  {univ, {0, 1, 2, 3}, {0, 1, 3}, {0, 3}, {0}, {1}, {2}, {3}, {4}}

/-- The rival tree `((((a,d),b),c),e)`, unrooted. -/
def sw5Rival : Finset (Finset (Fin 5)) := unroot sw5RivalClusters

/-- The rates: `1000` substitutions per coalescent unit on the pendant branches of `b`, `c` and
`e`, and `10⁻⁶ / (1 + h²)` at the height `h` on every other branch. -/
def sw5Rate : Unit → MSCRateField (Fin 5) := fun _ D h =>
  if D = {1} ∨ D = {2} ∨ D = {4} then 1000 else 1 / (10 ^ 6 * (1 + h ^ 2))

theorem sw5Rate_continuous (D : Finset (Fin 5)) : Continuous (sw5Rate () D) := by
  unfold sw5Rate
  split_ifs
  · exact continuous_const
  · exact continuous_const.div (by fun_prop) fun h => by positivity

/-- The rates `sw5Rate` satisfy the conditions of Remark 2. -/
theorem isRateLaw_sw5 : IsRateLaw (Measure.dirac ()) sw5Rate where
  probability := inferInstance
  measurable D := (sw5Rate_continuous D).measurable.comp measurable_snd
  pos _ D h := by unfold sw5Rate; split_ifs <;> positivity
  intervalIntegrable _ D a b := (sw5Rate_continuous D).intervalIntegrable a b

/-- Along the lineages of `a` and `d` the rate is `10⁻⁶ / (1 + h²)`. -/
theorem sw5Rate_lineage {x : Fin 5} (hx : x = 0 ∨ x = 3) (h : ℝ) :
    sw5Rate () (mscBranchAt sw5Species {x} h) h = 1 / 10 ^ 6 * (1 + h ^ 2)⁻¹ := by
  have hD : ¬ (mscBranchAt sw5Species {x} h = {1} ∨ mscBranchAt sw5Species {x} h = {2} ∨
      mscBranchAt sw5Species {x} h = {4}) := by
    rcases mscBranchAt_singleton_cases sw5Species x h with h0 | hmem
    · rw [h0]
      decide
    · intro hc
      rcases hc with e | e | e <;> rw [e] at hmem <;> rcases hx with rfl | rfl <;>
        simp at hmem
  simp only [sw5Rate, hD, ite_false]
  field_simp

theorem sw5_isBinaryTree_rival : IsBinaryTree sw5Rival :=
  ⟨sw5RivalClusters, by unfold sw5RivalClusters IsHierarchy; decide +kernel, rfl,
    by unfold sw5RivalClusters; decide +kernel⟩

theorem sw5_isBinaryTree_species : IsBinaryTree (unroot sw5Species.clusters) :=
  ⟨sw5Clusters, by unfold sw5Clusters IsHierarchy; decide +kernel, rfl,
    by unfold sw5Clusters; decide +kernel⟩

open scoped Classical in
/-- **The rival and the species tree differ on the quartets `{a,b,c,d}` and `{a,b,d,e}`**: the
difference of their quartet supports under symmetric weights is the difference of the weights of
`ad|bc` and `ab|cd`, plus that of `ad|be` and `ab|de`. -/
theorem sw5_support_sub
    (W : (Nucleotide → ℝ) → (Fin 5 → Nucleotide × Nucleotide) → Nucleotide × Nucleotide →
      Nucleotide × Nucleotide → Nucleotide × Nucleotide → Nucleotide × Nucleotide → ℝ)
    (hW : ∀ m, IsQuartetSymmetric (W uniformFreq m)) (m : Fin 5 → Nucleotide × Nucleotide) :
    quartetSupport (fun q => quartetWeight (W uniformFreq m) q m) sw5Rival -
        quartetSupport (fun q => quartetWeight (W uniformFreq m) q m)
          (unroot sw5Species.clusters) =
      (W uniformFreq m (m 0) (m 3) (m 1) (m 2) - W uniformFreq m (m 0) (m 1) (m 2) (m 3)) +
        (W uniformFreq m (m 0) (m 3) (m 1) (m 4) - W uniformFreq m (m 0) (m 1) (m 3) (m 4)) := by
  set w := fun q => quartetWeight (W uniformFreq m) q m
  set S := unroot sw5Species.clusters
  let qADBC : QuartetTree (Fin 5) := ⟨{{0, 3}, {1, 2}}, by unfold IsQuartetTree; decide⟩
  let qABCD : QuartetTree (Fin 5) := ⟨{{0, 1}, {2, 3}}, by unfold IsQuartetTree; decide⟩
  let qADBE : QuartetTree (Fin 5) := ⟨{{0, 3}, {1, 4}}, by unfold IsQuartetTree; decide⟩
  let qABDE : QuartetTree (Fin 5) := ⟨{{0, 1}, {3, 4}}, by unfold IsQuartetTree; decide⟩
  have e1 : ∑ s ∈ treesOn {0, 1, 2, 3}, (if Displays sw5Rival s then w s else 0) = w qADBC :=
    sum_treesOn_displays sw5_isBinaryTree_rival w (by decide)
      (by unfold Displays sw5Rival sw5RivalClusters; decide)
  have e2 : ∑ s ∈ treesOn {0, 1, 2, 3}, (if Displays S s then w s else 0) = w qABCD :=
    sum_treesOn_displays sw5_isBinaryTree_species w (by decide)
      (by unfold Displays; decide +kernel)
  have e3 : ∑ s ∈ treesOn {0, 1, 3, 4}, (if Displays sw5Rival s then w s else 0) = w qADBE :=
    sum_treesOn_displays sw5_isBinaryTree_rival w (by decide)
      (by unfold Displays sw5Rival sw5RivalClusters; decide)
  have e4 : ∑ s ∈ treesOn {0, 1, 3, 4}, (if Displays S s then w s else 0) = w qABDE :=
    sum_treesOn_displays sw5_isBinaryTree_species w (by decide)
      (by unfold Displays; decide +kernel)
  have z : ∀ q : Finset (Fin 5), sw5Rival.image (· ∩ q) = S.image (· ∩ q) →
      ∑ s ∈ treesOn q, (if Displays sw5Rival s then w s else 0) -
        ∑ s ∈ treesOn q, (if Displays S s then w s else 0) = 0 := fun q hq => by
    rw [← sum_sub_distrib]
    exact sum_treesOn_sub_eq_zero w hq
  rw [quartetSupport_eq_sum_sets, quartetSupport_eq_sum_sets, ← sum_sub_distrib,
    show (univ : Finset (Fin 5)).powersetCard 4 =
      {{0, 1, 2, 3}, {0, 1, 3, 4}, {0, 1, 2, 4}, {0, 2, 3, 4}, {1, 2, 3, 4}} by decide,
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_singleton, e1, e2, e3, e4,
    z _ (by unfold sw5Rival sw5RivalClusters S; decide +kernel),
    z _ (by unfold sw5Rival sw5RivalClusters S; decide +kernel),
    z _ (by unfold sw5Rival sw5RivalClusters S; decide +kernel)]
  simp only [w, quartetWeight_eq (hW m) (show ({0, 3} : Finset (Fin 5)) ∈ qADBC.val by decide)
      (show ({1, 2} : Finset (Fin 5)) ∈ qADBC.val by decide) (by decide),
    quartetWeight_eq (hW m) (show ({0, 1} : Finset (Fin 5)) ∈ qABCD.val by decide)
      (show ({2, 3} : Finset (Fin 5)) ∈ qABCD.val by decide) (by decide),
    quartetWeight_eq (hW m) (show ({0, 3} : Finset (Fin 5)) ∈ qADBE.val by decide)
      (show ({1, 4} : Finset (Fin 5)) ∈ qADBE.val by decide) (by decide),
    quartetWeight_eq (hW m) (show ({0, 1} : Finset (Fin 5)) ∈ qABDE.val by decide)
      (show ({3, 4} : Finset (Fin 5)) ∈ qABDE.val by decide) (by decide)]
  ring

/-- **The gap on every gene tree** (five species): on the gene tree of every draw of the
coalescent, the expected difference of the switching weights of the rival and of the species
tree is at least `1/256`. -/
theorem sw5_gap (ω : MSCSources (Fin 5)) (hw : ∀ A n, 0 ≤ ω.wait A n) :
    1 / 256 ≤ ∑ m, pairPatternProb (mscVariableGeneTree sw5Species sw5Rate (ω, ())) uniformFreq
      jc69Rate m * nodropGap m := by
  have hr0 : ∀ D h, 0 ≤ sw5Rate () D h := fun D h => (isRateLaw_sw5.pos () D h).le
  have hrm : ∀ D, Measurable (sw5Rate () D) := fun D => (sw5Rate_continuous D).measurable
  have hri : ∀ D a b, IntervalIntegrable (sw5Rate () D) volume a b := fun D a b =>
    (sw5Rate_continuous D).intervalIntegrable a b
  obtain ⟨hH, hlen⟩ := gene_binary_len sw5Species hw hr0
  set G := mscGeneTree sw5Species ω
  set len := mscSuLength sw5Species (sw5Rate ()) G
  have hsat : ∀ y : Fin 5, y ≠ 0 → y ≠ 3 → 500 ≤ len {y} := by
    intro y h0 h3
    have hy : y = 1 ∨ y = 2 ∨ y = 4 := by revert y; decide
    have hbu : ({y} : Finset (Fin 5)) ≠ univ := fun h => by
      have := congrArg Finset.card h
      simp at this
    have hR : ∀ h, sw5Rate () {y} h = 1000 := fun h => by
      rcases hy with rfl | rfl | rfl <;> simp [sw5Rate]
    have := mscSuLength_singleton_ge sw5Species hw hr0 hrm hri hbu hR
    rw [show sw5Species.length {y} = 1 from rfl] at this
    linarith
  have hbound : ∀ m, |nodropGap m| ≤ 24 := fun m => by
    have h1 := nodropWeight_abs_le m (m 0) (m 3) (m 1) (m 2)
    have h2 := nodropWeight_abs_le m (m 0) (m 1) (m 2) (m 3)
    have h3 := nodropWeight_abs_le m (m 0) (m 3) (m 1) (m 4)
    have h4 := nodropWeight_abs_le m (m 0) (m 1) (m 3) (m 4)
    unfold nodropGap
    rw [abs_le] at *
    constructor <;> linarith
  have key := treePair_expect_ge hH.1 hlen (by decide : (0 : Fin 5) ≠ 3)
    (fun y h0 h3 => by linarith [hsat y h0 h3]) nodropGap hbound
  rw [degExpect_nodrop,
    show univ.filter (fun y : Fin 5 => y ≠ 0 ∧ y ≠ 3) = {1, 2, 4} by decide,
    sum_insert (by decide), sum_insert (by decide), sum_singleton] at key
  have e1 := exp_le_of_ge (hsat 1 (by decide) (by decide))
  have e2 := exp_le_of_ge (hsat 2 (by decide) (by decide))
  have e4 := exp_le_of_ge (hsat 4 (by decide) (by decide))
  have hpath : ∑ C ∈ pathEdges G.tree.clusters 0 3, len C ≤ 2 * Real.pi * (1 / 10 ^ 6) := by
    have h := sum_pathEdges_eq_pairLength (mscSuGeneTree sw5Species (sw5Rate ()) G)
      (mscGeneTree_spec sw5Species hw).2.1 (by decide : (0 : Fin 5) ≠ 3)
    have h' := pairLength_le_of_rate sw5Species hw hrm hri (by decide : (0 : Fin 5) ≠ 3)
      (by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 6) (sw5Rate_lineage (Or.inl rfl))
      (sw5Rate_lineage (Or.inr rfl))
    exact h ▸ h'
  have hpi := Real.pi_lt_d2
  change 1 / 256 ≤ ∑ m, treePairProb G.tree.clusters len uniformFreq jc69Rate m * nodropGap m
  linarith

/-- **CASTER-pair's switching weights are not consistent** (`supp:switch`). On the species tree
`((((a,b),d),c),e)` with the rates `sw5Rate`, under JC69 with one pair of sites per gene drawn
from the multispecies coalescent, the probability that the rival tree `((((a,d),b),c),e)` has a
larger score than the species tree under the switching weights `nodropWeight` tends to one as the
number of genes grows. The parameters are inside Theorem 1's model: JC69 is both F81 and K81, and
the rates are positive, bounded by `1000`, and vary across the branches of the species tree as
Remark 2 allows. They are extreme (the pendant branches of `b`, `c`, `e` saturated, the lineages
of `a` and `d` nearly without substitutions) to make the proof elementary. -/
theorem nodrop_not_consistent :
    sw5Species.IsBinary ∧ IsRateLaw (Measure.dirac ()) sw5Rate ∧ IsPairSchemeLaw jcPairScheme ∧
      (∀ ω D h, sw5Rate ω D h ≤ 1000) ∧ IsBinaryTree sw5Rival ∧
      sw5Rival ≠ unroot sw5Species.clusters ∧
      Tendsto (fun k => Measure.infinitePi
          (fun _ : ℕ => pairGeneLaw sw5Species (Measure.dirac ()) sw5Rate jcPairScheme)
          {g | columnScore nodropWeight jcPairScheme k g (unroot sw5Species.clusters) <
            columnScore nodropWeight jcPairScheme k g sw5Rival}) atTop (𝓝 1) := by
  refine ⟨by unfold SpeciesTree.IsBinary sw5Species sw5Clusters; decide +kernel, isRateLaw_sw5,
    isPairSchemeLaw_jc, fun _ D h => ?_, sw5_isBinaryTree_rival,
    by unfold sw5Rival sw5RivalClusters sw5Species sw5Clusters; decide +kernel, ?_⟩
  · unfold sw5Rate
    split_ifs
    · exact le_rfl
    · rw [div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg h]
  · refine switch_tendsto sw5Species isRateLaw_sw5 nodropWeight sw5Rival nodropGap (K := 24)
      (fun m => ?_) (fun m => ?_) (by norm_num : (0 : ℝ) < 1 / 256) sw5_gap
    · have h1 := nodropWeight_abs_le m (m 0) (m 3) (m 1) (m 2)
      have h2 := nodropWeight_abs_le m (m 0) (m 1) (m 2) (m 3)
      have h3 := nodropWeight_abs_le m (m 0) (m 3) (m 1) (m 4)
      have h4 := nodropWeight_abs_le m (m 0) (m 1) (m 3) (m 4)
      unfold nodropGap
      rw [abs_le] at *
      constructor <;> linarith
    · rw [sw5_support_sub nodropWeight (fun m => isQuartetSymmetric_nodropWeight _ m) m]
      rfl

/-- **The claim of supplementary p. S12 fails** (`supp:switch`), in the form of Theorem 1: there
are a binary species tree on five species, a law of the rates satisfying Remark 2, a law of JC69
CASTER-pair schemes (JC69 is both F81 and K81), and a binary tree other than the species tree whose
score under the switching weights exceeds that of the species tree with probability tending to
one. -/
theorem exists_nodrop_not_consistent :
    ∃ (σ : SpeciesTree (Fin 5)) (ν : Measure Unit) (ρ : Unit → MSCRateField (Fin 5))
      (s : Unit → PairScheme) (T : Finset (Finset (Fin 5))),
      σ.IsBinary ∧ IsRateLaw ν ρ ∧ IsPairSchemeLaw s ∧
      (∀ ω, (s ω).π = uniformFreq ∧ (s ω).Q = jc69Rate) ∧ IsBinaryTree T ∧
      T ≠ unroot σ.clusters ∧
      Tendsto (fun k => Measure.infinitePi (fun _ : ℕ => pairGeneLaw σ ν ρ s)
          {g | columnScore nodropWeight s k g (unroot σ.clusters) <
            columnScore nodropWeight s k g T}) atTop (𝓝 1) := by
  obtain ⟨h1, h2, h3, -, h5, h6, h7⟩ := nodrop_not_consistent
  exact ⟨sw5Species, _, sw5Rate, jcPairScheme, sw5Rival, h1, h2, h3, fun _ => ⟨rfl, rfl⟩, h5, h6,
    h7⟩

/-! ### One gene tree -/

/-- The clusters of the gene tree `((a,b),((c,e),d))` of `nodrop_tree_gap_neg`. -/
def f2Clusters : Finset (Finset (Fin 5)) :=
  {univ, {0, 1}, {2, 3, 4}, {2, 4}, {0}, {1}, {2}, {3}, {4}}

/-- Its lengths: `1000` on the pendant edges of `b`, `c` and `e`, `10⁻⁶` on the others. -/
def f2Len : Finset (Fin 5) → ℝ := fun A => if A = {1} ∨ A = {2} ∨ A = {4} then 1000 else 1 / 10 ^ 6

/-- **Proposition 2 fails for the switching weights** (`supp:switch`). On the gene tree
`((a,b),((c,e),d))` with the lengths `f2Len`, whose unrooted topology on `a, b, c, d` is `ab|cd`
with a positive internal edge, the expected switching weight of `ad|bc` is larger than that of
`ab|cd` (JC69, two sites evolving independently on the tree). -/
theorem nodrop_tree_gap_neg :
    IsBinaryHierarchy f2Clusters ∧ ({0, 1} : Finset (Fin 5)) ∈ f2Clusters ∧
      (∀ A ∈ f2Clusters, A ≠ univ → 0 < f2Len A) ∧
      ∑ x, treePairProb f2Clusters f2Len uniformFreq jc69Rate x *
          nodropWeight uniformFreq x (x 0) (x 1) (x 2) (x 3) <
        ∑ x, treePairProb f2Clusters f2Len uniformFreq jc69Rate x *
          nodropWeight uniformFreq x (x 0) (x 3) (x 1) (x 2) := by
  have hH : IsBinaryHierarchy f2Clusters := by
    unfold f2Clusters IsBinaryHierarchy IsHierarchy
    decide +kernel
  have hlen : ∀ A, 0 < f2Len A := fun A => by unfold f2Len; split_ifs <;> norm_num
  refine ⟨hH, by decide, fun A _ _ => hlen A, ?_⟩
  have hf : ∀ m : Fin 5 → Nucleotide × Nucleotide,
      |nodropWeight uniformFreq m (m 0) (m 3) (m 1) (m 2) -
        nodropWeight uniformFreq m (m 0) (m 1) (m 2) (m 3)| ≤ 12 := fun m => by
    have h1 := nodropWeight_abs_le m (m 0) (m 3) (m 1) (m 2)
    have h2 := nodropWeight_abs_le m (m 0) (m 1) (m 2) (m 3)
    rw [abs_le] at *
    constructor <;> linarith
  have key := treePair_expect_ge hH.1 (fun A _ _ => (hlen A).le) (by decide : (0 : Fin 5) ≠ 3)
    (fun y _ _ => hlen {y}) _ hf
  rw [degExpect_nodrop_one] at key
  have hS : univ.filter (fun y : Fin 5 => y ≠ 0 ∧ y ≠ 3) = {1, 2, 4} := by decide
  have hP : pathEdges f2Clusters 0 3 = {{0}, {0, 1}, {2, 3, 4}, {3}} := by
    unfold pathEdges f2Clusters
    decide
  have l1 : ∀ y : Fin 5, y = 1 ∨ y = 2 ∨ y = 4 → f2Len {y} = 1000 := fun y hy => by
    unfold f2Len
    rw [ite_eq_left]
    rcases hy with rfl | rfl | rfl <;> simp
  have l0 : ∀ A ∈ ({{0}, {0, 1}, {2, 3, 4}, {3}} : Finset (Finset (Fin 5))),
      f2Len A = 1 / 10 ^ 6 := fun A hA => by
    unfold f2Len
    rw [ite_eq_right]
    revert A
    decide
  rw [hS, hP, sum_insert (by decide), sum_insert (by decide), sum_singleton,
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton,
    l1 1 (by simp), l1 2 (by simp), l1 4 (by simp), l0 {0} (by decide), l0 {0, 1} (by decide),
    l0 {2, 3, 4} (by decide), l0 {3} (by decide)] at key
  have hE := exp_le_of_ge (by norm_num : (500 : ℝ) ≤ 1000)
  have hE0 := Real.exp_pos (-(4 / 3) * 1000)
  rw [← sub_pos, ← sum_sub_distrib]
  simp_rw [← mul_sub]
  linarith

/-- The clusters of the gene tree `((a,b),(c,d))` of `grouped_tree_gap_neg`. -/
def f1Clusters : Finset (Finset (Fin 4)) := {univ, {0, 1}, {2, 3}, {0}, {1}, {2}, {3}}

/-- Its lengths: `1000` on the pendant edges of `c` and `d`, `10⁻⁶` on the others. -/
def f1Len : Finset (Fin 4) → ℝ := fun A => if A = {2} ∨ A = {3} then 1000 else 1 / 10 ^ 6

/-- **Proposition 2 fails for the grouped rule** (`supp:switch`). On the gene tree `((a,b),(c,d))`
with the lengths `f1Len`, the expected grouped weight of `ac|bd` is larger than that of `ab|cd`
(JC69, two sites evolving independently on the tree). -/
theorem grouped_tree_gap_neg :
    IsBinaryHierarchy f1Clusters ∧ (∀ A ∈ f1Clusters, A ≠ univ → 0 < f1Len A) ∧
      ∑ x, treePairProb f1Clusters f1Len uniformFreq jc69Rate x *
          groupedWeight uniformFreq x (x 0) (x 1) (x 2) (x 3) <
        ∑ x, treePairProb f1Clusters f1Len uniformFreq jc69Rate x *
          groupedWeight uniformFreq x (x 0) (x 2) (x 1) (x 3) := by
  have hH : IsBinaryHierarchy f1Clusters := by
    unfold f1Clusters IsBinaryHierarchy IsHierarchy
    decide +kernel
  have hlen : ∀ A, 0 < f1Len A := fun A => by unfold f1Len; split_ifs <;> norm_num
  refine ⟨hH, fun A _ _ => hlen A, ?_⟩
  have hf : ∀ m : Fin 4 → Nucleotide × Nucleotide, |groupedGap m| ≤ 12 := fun m => by
    have h1 := groupedWeight_abs_le m (m 0) (m 2) (m 1) (m 3)
    have h2 := groupedWeight_abs_le m (m 0) (m 1) (m 2) (m 3)
    unfold groupedGap
    rw [abs_le] at *
    constructor <;> linarith
  have key := treePair_expect_ge hH.1 (fun A _ _ => (hlen A).le) (by decide : (0 : Fin 4) ≠ 1)
    (fun y _ _ => hlen {y}) _ hf
  rw [degExpect_grouped] at key
  have hS : univ.filter (fun y : Fin 4 => y ≠ 0 ∧ y ≠ 1) = {2, 3} := by decide
  have hP : pathEdges f1Clusters 0 1 = {{0}, {1}} := by
    unfold pathEdges f1Clusters
    decide
  have l1 : ∀ y : Fin 4, y = 2 ∨ y = 3 → f1Len {y} = 1000 := fun y hy => by
    unfold f1Len
    rw [ite_eq_left]
    rcases hy with rfl | rfl <;> simp
  have l0 : ∀ A ∈ ({{0}, {1}} : Finset (Finset (Fin 4))), f1Len A = 1 / 10 ^ 6 := fun A hA => by
    unfold f1Len
    rw [ite_eq_right]
    revert A
    decide
  rw [hS, hP, sum_insert (by decide), sum_singleton, sum_insert (by decide), sum_singleton,
    l1 2 (by simp), l1 3 (by simp), l0 {0} (by decide), l0 {1} (by decide)] at key
  have hE := exp_le_of_ge (by norm_num : (500 : ℝ) ≤ 1000)
  have hE0 := Real.exp_pos (-(4 / 3) * 1000)
  rw [← sub_pos, ← sum_sub_distrib]
  simp_rw [← mul_sub]
  unfold groupedGap at key
  linarith

/-! ### Four species: the grouped rule -/

/-- The clusters of the species tree `((a,b),(c,d))`. -/
def sw4Clusters : Finset (Finset (Fin 4)) := {univ, {0, 1}, {2, 3}, {0}, {1}, {2}, {3}}

/-- The species tree `((a,b),(c,d))`, every branch of length one coalescent unit. -/
def sw4Species : SpeciesTree (Fin 4) where
  clusters := sw4Clusters
  univ_mem := by decide
  singleton_mem := by decide
  nonempty_of_mem := by decide
  laminar := by decide
  length := fun _ => 1
  length_pos := fun _ _ _ => one_pos

/-- The clusters of the rival tree `((a,c),(b,d))`. -/
def sw4RivalClusters : Finset (Finset (Fin 4)) := {univ, {0, 2}, {1, 3}, {0}, {1}, {2}, {3}}

/-- The rival tree `((a,c),(b,d))`, unrooted. -/
def sw4Rival : Finset (Finset (Fin 4)) := unroot sw4RivalClusters

/-- The rates: `1000` on the pendant branches of `c` and `d`, `10⁻⁶ / (1 + h²)` elsewhere. -/
def sw4Rate : Unit → MSCRateField (Fin 4) := fun _ D h =>
  if D = {2} ∨ D = {3} then 1000 else 1 / (10 ^ 6 * (1 + h ^ 2))

theorem sw4Rate_continuous (D : Finset (Fin 4)) : Continuous (sw4Rate () D) := by
  unfold sw4Rate
  split_ifs
  · exact continuous_const
  · exact continuous_const.div (by fun_prop) fun h => by positivity

/-- The rates `sw4Rate` satisfy the conditions of Remark 2. -/
theorem isRateLaw_sw4 : IsRateLaw (Measure.dirac ()) sw4Rate where
  probability := inferInstance
  measurable D := (sw4Rate_continuous D).measurable.comp measurable_snd
  pos _ D h := by unfold sw4Rate; split_ifs <;> positivity
  intervalIntegrable _ D a b := (sw4Rate_continuous D).intervalIntegrable a b

/-- Along the lineages of `a` and `b` the rate is `10⁻⁶ / (1 + h²)`. -/
theorem sw4Rate_lineage {x : Fin 4} (hx : x = 0 ∨ x = 1) (h : ℝ) :
    sw4Rate () (mscBranchAt sw4Species {x} h) h = 1 / 10 ^ 6 * (1 + h ^ 2)⁻¹ := by
  have hD : ¬ (mscBranchAt sw4Species {x} h = {2} ∨ mscBranchAt sw4Species {x} h = {3}) := by
    rcases mscBranchAt_singleton_cases sw4Species x h with h0 | hmem
    · rw [h0]
      decide
    · intro hc
      rcases hc with e | e <;> rw [e] at hmem <;> rcases hx with rfl | rfl <;> simp at hmem
  simp only [sw4Rate, hD, ite_false]
  field_simp

theorem sw4_isBinaryTree_rival : IsBinaryTree sw4Rival :=
  ⟨sw4RivalClusters, by unfold sw4RivalClusters IsHierarchy; decide +kernel, rfl,
    by unfold sw4RivalClusters; decide +kernel⟩

theorem sw4_isBinaryTree_species : IsBinaryTree (unroot sw4Species.clusters) :=
  ⟨sw4Clusters, by unfold sw4Clusters IsHierarchy; decide +kernel, rfl,
    by unfold sw4Clusters; decide +kernel⟩

open scoped Classical in
/-- The rival and the species tree differ on the only quartet: the difference of their quartet
supports under symmetric weights is the difference of the weights of `ac|bd` and `ab|cd`. -/
theorem sw4_support_sub
    (W : (Nucleotide → ℝ) → (Fin 4 → Nucleotide × Nucleotide) → Nucleotide × Nucleotide →
      Nucleotide × Nucleotide → Nucleotide × Nucleotide → Nucleotide × Nucleotide → ℝ)
    (hW : ∀ m, IsQuartetSymmetric (W uniformFreq m)) (m : Fin 4 → Nucleotide × Nucleotide) :
    quartetSupport (fun q => quartetWeight (W uniformFreq m) q m) sw4Rival -
        quartetSupport (fun q => quartetWeight (W uniformFreq m) q m)
          (unroot sw4Species.clusters) =
      W uniformFreq m (m 0) (m 2) (m 1) (m 3) - W uniformFreq m (m 0) (m 1) (m 2) (m 3) := by
  set w := fun q => quartetWeight (W uniformFreq m) q m
  set S := unroot sw4Species.clusters
  let qACBD : QuartetTree (Fin 4) := ⟨{{0, 2}, {1, 3}}, by unfold IsQuartetTree; decide⟩
  let qABCD : QuartetTree (Fin 4) := ⟨{{0, 1}, {2, 3}}, by unfold IsQuartetTree; decide⟩
  have e1 : ∑ s ∈ treesOn {0, 1, 2, 3}, (if Displays sw4Rival s then w s else 0) = w qACBD :=
    sum_treesOn_displays sw4_isBinaryTree_rival w (by decide)
      (by unfold Displays sw4Rival sw4RivalClusters; decide)
  have e2 : ∑ s ∈ treesOn {0, 1, 2, 3}, (if Displays S s then w s else 0) = w qABCD :=
    sum_treesOn_displays sw4_isBinaryTree_species w (by decide)
      (by unfold Displays; decide +kernel)
  rw [quartetSupport_eq_sum_sets, quartetSupport_eq_sum_sets, ← sum_sub_distrib,
    show (univ : Finset (Fin 4)).powersetCard 4 = {{0, 1, 2, 3}} by decide, sum_singleton, e1, e2]
  simp only [w, quartetWeight_eq (hW m) (show ({0, 2} : Finset (Fin 4)) ∈ qACBD.val by decide)
      (show ({1, 3} : Finset (Fin 4)) ∈ qACBD.val by decide) (by decide),
    quartetWeight_eq (hW m) (show ({0, 1} : Finset (Fin 4)) ∈ qABCD.val by decide)
      (show ({2, 3} : Finset (Fin 4)) ∈ qABCD.val by decide) (by decide)]

/-- **The gap on every gene tree** (four species): on the gene tree of every draw of the
coalescent, the expected difference of the grouped weights of `ac|bd` and `ab|cd` is at least
`1/32`. -/
theorem sw4_gap (ω : MSCSources (Fin 4)) (hw : ∀ A n, 0 ≤ ω.wait A n) :
    1 / 32 ≤ ∑ m, pairPatternProb (mscVariableGeneTree sw4Species sw4Rate (ω, ())) uniformFreq
      jc69Rate m * groupedGap m := by
  have hr0 : ∀ D h, 0 ≤ sw4Rate () D h := fun D h => (isRateLaw_sw4.pos () D h).le
  have hrm : ∀ D, Measurable (sw4Rate () D) := fun D => (sw4Rate_continuous D).measurable
  have hri : ∀ D a b, IntervalIntegrable (sw4Rate () D) volume a b := fun D a b =>
    (sw4Rate_continuous D).intervalIntegrable a b
  obtain ⟨hH, hlen⟩ := gene_binary_len sw4Species hw hr0
  set G := mscGeneTree sw4Species ω
  set len := mscSuLength sw4Species (sw4Rate ()) G
  have hsat : ∀ y : Fin 4, y ≠ 0 → y ≠ 1 → 500 ≤ len {y} := by
    intro y h0 h1
    have hy : y = 2 ∨ y = 3 := by revert y; decide
    have hbu : ({y} : Finset (Fin 4)) ≠ univ := fun h => by
      have := congrArg Finset.card h
      simp at this
    have hR : ∀ h, sw4Rate () {y} h = 1000 := fun h => by
      rcases hy with rfl | rfl <;> simp [sw4Rate]
    have := mscSuLength_singleton_ge sw4Species hw hr0 hrm hri hbu hR
    rw [show sw4Species.length {y} = 1 from rfl] at this
    linarith
  have hbound : ∀ m, |groupedGap m| ≤ 12 := fun m => by
    have h1 := groupedWeight_abs_le m (m 0) (m 2) (m 1) (m 3)
    have h2 := groupedWeight_abs_le m (m 0) (m 1) (m 2) (m 3)
    unfold groupedGap
    rw [abs_le] at *
    constructor <;> linarith
  have key := treePair_expect_ge hH.1 hlen (by decide : (0 : Fin 4) ≠ 1)
    (fun y h0 h1 => by linarith [hsat y h0 h1]) groupedGap hbound
  rw [degExpect_grouped,
    show univ.filter (fun y : Fin 4 => y ≠ 0 ∧ y ≠ 1) = {2, 3} by decide,
    sum_insert (by decide), sum_singleton] at key
  have e2 := exp_le_of_ge (hsat 2 (by decide) (by decide))
  have e3 := exp_le_of_ge (hsat 3 (by decide) (by decide))
  have hpath : ∑ C ∈ pathEdges G.tree.clusters 0 1, len C ≤ 2 * Real.pi * (1 / 10 ^ 6) := by
    have h := sum_pathEdges_eq_pairLength (mscSuGeneTree sw4Species (sw4Rate ()) G)
      (mscGeneTree_spec sw4Species hw).2.1 (by decide : (0 : Fin 4) ≠ 1)
    have h' := pairLength_le_of_rate sw4Species hw hrm hri (by decide : (0 : Fin 4) ≠ 1)
      (by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 6) (sw4Rate_lineage (Or.inl rfl))
      (sw4Rate_lineage (Or.inr rfl))
    exact h ▸ h'
  have hpi := Real.pi_lt_d2
  change 1 / 32 ≤ ∑ m, treePairProb G.tree.clusters len uniformFreq jc69Rate m * groupedGap m
  linarith

/-- **The grouped rule is not consistent** (`supp:switch`). On the species tree `((a,b),(c,d))`
with the rates `sw4Rate`, under JC69 with one pair of sites per gene drawn from the multispecies
coalescent, the probability that the rival tree `((a,c),(b,d))` has a larger score than the
species tree under the grouped weights `groupedWeight` tends to one. The paper groups the sites by
their number of letters only for `n ≥ 20` species (supplementary p. S11), so this refutes the
grouped rule as a method, not the claim of p. S12 at four species. -/
theorem grouped_not_consistent :
    sw4Species.IsBinary ∧ IsRateLaw (Measure.dirac ()) sw4Rate ∧ IsPairSchemeLaw jcPairScheme ∧
      (∀ ω D h, sw4Rate ω D h ≤ 1000) ∧ IsBinaryTree sw4Rival ∧
      sw4Rival ≠ unroot sw4Species.clusters ∧
      Tendsto (fun k => Measure.infinitePi
          (fun _ : ℕ => pairGeneLaw sw4Species (Measure.dirac ()) sw4Rate jcPairScheme)
          {g | columnScore groupedWeight jcPairScheme k g (unroot sw4Species.clusters) <
            columnScore groupedWeight jcPairScheme k g sw4Rival}) atTop (𝓝 1) := by
  refine ⟨by unfold SpeciesTree.IsBinary sw4Species sw4Clusters; decide +kernel, isRateLaw_sw4,
    isPairSchemeLaw_jc, fun _ D h => ?_, sw4_isBinaryTree_rival,
    by unfold sw4Rival sw4RivalClusters sw4Species sw4Clusters; decide +kernel, ?_⟩
  · unfold sw4Rate
    split_ifs
    · exact le_rfl
    · rw [div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg h]
  · refine switch_tendsto sw4Species isRateLaw_sw4 groupedWeight sw4Rival groupedGap (K := 12)
      (fun m => ?_) (fun m => ?_) (by norm_num : (0 : ℝ) < 1 / 32) sw4_gap
    · have h1 := groupedWeight_abs_le m (m 0) (m 2) (m 1) (m 3)
      have h2 := groupedWeight_abs_le m (m 0) (m 1) (m 2) (m 3)
      unfold groupedGap
      rw [abs_le] at *
      constructor <;> linarith
    · rw [sw4_support_sub groupedWeight (fun m => isQuartetSymmetric_groupedWeight _ m) m]
      rfl

end Caster
