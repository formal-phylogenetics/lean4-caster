module

public import Phylogenetics.Tree.AstralDP
public import Phylogenetics.Tree.Splits
public import Phylogenetics.Hierarchy.SpeciesTree
public import Wastral.Algorithm.DP
public import PhyloAstral.Placement
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.StrongLaw
public import Mathlib.Probability.Independence.InfinitePi
public import Astral.Approach.Theorem2
public import Wastral.Length.MSCTimes.VariableLaw

/-!
# The law of large numbers for quartet scores, and the gene trees on four taxa

Zhang, Nielsen, Mirarab (2025), supplementary "Proof of Theorem 1", eq. S14-S15, as an argument on
any finite set of species `L`.

The data come in independent, identically distributed units (genes) with law `μ`; unit `e` gives
each quartet tree `q` a weight `w e q`, bounded and measurable in `e`. The score of a rooted binary
tree `R` on `L` after `k` units is the sum, over the units and over the quartet trees on `L` that
`R` displays, of the weights (`quartetSupport` of `PhyloAstral.restrictWeight L`).

* `cons_existsUnique_displays`: a rooted binary tree on `L` displays exactly one quartet tree on
  each set of four of its species.
* `consistent_of_quartetGaps` (`thm1`, eq. S14-S15): if every quartet tree on `L` displayed by the
  tree `S` has a larger expected weight than each of its alternatives (premise 3), then with
  probability tending to one `S` has a larger score than every rooted binary tree on `L` that
  displays other quartet trees. The difference of the scores of `S` and `R` for one unit is the
  sum, over the quartets on which they differ, of the differences of the weights (eq. S14); it is
  bounded (premise 2), its expectation is positive (premise 3), and the units are independent and
  identically distributed (premise 1), so by the strong law of large numbers the summed difference
  is eventually positive almost surely (eq. S15).
* `cons_tendsto_isUniqueMax`: the same on all the species, for the unrooted species tree of a
  binary species tree among the binary unrooted trees: two distinct binary trees display distinct
  quartet trees (`cons_exists_rooted_of_ne`, by `Phylogenetics.subset_of_forall_displays`).

The gene trees of a four-taxon species tree (lean4-wastral's `QuartetSpeciesTree.geneTree`), for
the pairing argument of Proposition 1, with the cherry lengths `S₁, S₂, S₃` of the quartet trees
`ab|cd`, `ac|bd`, `ad|bc` in the input gene tree of any rate field, computed case by case on the
explicit gene trees:

* `cons_cherries_catSwapBC`, `cons_cherries_balSwapBC`: on deep coalescence, exchanging the roles
  of `b` and `c` in the choices of the coalescing pairs exchanges `S₁` and `S₂` and keeps `S₃`;
* `cons_cherries_catSwapAB`, `cons_cherries_balSwapAB`: exchanging the roles of `a` and `b` keeps
  `S₁` and exchanges `S₂` and `S₃`;
* `cons_cherries_cat_shallow`, `cons_cherries_bal_shallow`: without deep coalescence and with
  positive rates, `S₁ < S₂ = S₃` (the topology `ab|cd` with a positive internal branch);
* `cons_cat_shallow_iff_geneTree`, `cons_bal_deep_iff_geneTree`, `cons_bal_shallow_geneTree`: the
  event of deep coalescence in terms of the waiting times;
* `cons_isBinaryHierarchy_geneTree`: the gene tree is a rooted binary tree on the four taxa.

The strong law and the passage from "almost surely for all large `k`" to "with probability tending
to one" (`Astral.tendsto_measure_of_ae_eventually`) are those of lean4-astral's Theorem 2; the
structure follows `Aster.isQuartetConsistent_of_iid`, adapted from Aster/Framework/Consistency.lean
of lean4-aster (commit 8aff3af, Apache-2.0).
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory Filter Topology Phylogenetics Wastral
open PhyloAstral (restrictWeight)
open scoped Classical ENNReal

namespace Caster

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### Displayed quartet trees of a rooted binary tree -/

omit [Fintype X] in
/-- A rooted binary tree on `C` has, for every set `T` of at least two of its species, a cluster
meeting `T` in exactly two species. -/
theorem cons_exists_card_inter_eq_two {𝒞 : Finset (Finset X)} {C : Finset X}
    {R : Finset (Finset X)} (h : IsBinaryClusterTree 𝒞 C R) :
    ∀ T ⊆ C, 2 ≤ T.card → ∃ D ∈ R, (D ∩ T).card = 2 := by
  induction h with
  | leaf x =>
    intro T hT h2
    have := card_le_card hT
    rw [card_singleton] at this
    omega
  | @node A B RA RB _ _ hAB hRA hRB ihA ihB =>
    intro T hT h2
    by_cases hA : 2 ≤ (T ∩ A).card
    · obtain ⟨D, hD, hD2⟩ := ihA (T ∩ A) inter_subset_right hA
      refine ⟨D, mem_insert_of_mem (mem_union_left _ hD), ?_⟩
      rwa [← inter_assoc, inter_eq_left.2 (inter_subset_left.trans (hRA.subset D hD))] at hD2
    · by_cases hB : 2 ≤ (T ∩ B).card
      · obtain ⟨D, hD, hD2⟩ := ihB (T ∩ B) inter_subset_right hB
        refine ⟨D, mem_insert_of_mem (mem_union_right _ hD), ?_⟩
        rwa [← inter_assoc, inter_eq_left.2 (inter_subset_left.trans (hRB.subset D hD))] at hD2
      · refine ⟨A ∪ B, mem_insert_self _ _, ?_⟩
        rw [inter_eq_right.2 hT]
        have hT' : T = (T ∩ A) ∪ (T ∩ B) := by
          rw [← inter_union_distrib_left, inter_eq_left.2 hT]
        have hc := card_union_le (T ∩ A) (T ∩ B)
        rw [← hT'] at hc
        omega

/-- A rooted binary tree on `C` displays a quartet tree on every set of four of its species. -/
theorem cons_exists_displays {𝒞 : Finset (Finset X)} {C : Finset X} {R : Finset (Finset X)}
    (h : IsBinaryClusterTree 𝒞 C R) {Q : Finset X} (hQ : Q ⊆ C) (hQ4 : Q.card = 4) :
    ∃ s ∈ treesOn Q, Displays R s := by
  obtain ⟨D, hD, hD2⟩ := cons_exists_card_inter_eq_two h Q hQ (by omega)
  refine ⟨quartetOfCherry Q (D ∩ Q) hQ4 inter_subset_right hD2, ?_, D, hD, ?_⟩
  · rw [mem_treesOn, quartetOfCherry_taxa]
  · rw [quartetOfCherry_taxa, quartetOfCherry_val]
    exact mem_insert_self _ _

omit [Fintype X] in
/-- A laminar family of clusters displays at most one quartet tree on each set of four
species. -/
theorem cons_displays_unique {R : Finset (Finset X)}
    (hR : ∀ U ∈ R, ∀ V ∈ R, U ⊆ V ∨ V ⊆ U ∨ Disjoint U V) {s s' : QuartetTree X}
    (hs : Displays R s) (hs' : Displays R s') (h : s.taxa = s'.taxa) : s = s' := by
  obtain ⟨A, hA, hAs⟩ := hs
  obtain ⟨A', hA', hAs'⟩ := hs'
  rw [← h] at hAs'
  have hc := s.card_of_mem hAs
  have hc' := s'.card_of_mem hAs'
  have hq := s.card_taxa
  rcases hR A hA A' hA' with hsub | hsub | hdis
  · have : A ∩ s.taxa = A' ∩ s.taxa :=
      eq_of_subset_of_card_le (inter_subset_inter_right hsub) (by omega)
    exact QuartetTree.eq_of_taxa_eq_of_mem h hAs (this ▸ hAs')
  · have : A' ∩ s.taxa = A ∩ s.taxa :=
      eq_of_subset_of_card_le (inter_subset_inter_right hsub) (by omega)
    exact QuartetTree.eq_of_taxa_eq_of_mem h (this ▸ hAs) hAs'
  · have hsd := s.sdiff_mem hAs
    have : A' ∩ s.taxa = s.taxa \ (A ∩ s.taxa) := by
      refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
      · rw [Finset.mem_sdiff]
        exact ⟨(mem_inter.1 hx).2, fun hx' =>
          disjoint_left.1 hdis (mem_inter.1 hx').1 (mem_inter.1 hx).1⟩
      · rw [card_sdiff_of_subset inter_subset_right]
        omega
    exact QuartetTree.eq_of_taxa_eq_of_mem h hsd (this ▸ hAs')

/-- **A rooted binary tree on `L` displays exactly one quartet tree on each set of four of its
species** (`eq:1`). -/
theorem cons_existsUnique_displays {𝒞 : Finset (Finset X)} {L : Finset X}
    {R : Finset (Finset X)} (h : IsBinaryClusterTree 𝒞 L R) {Q : Finset X} (hQ : Q ⊆ L)
    (hQ4 : Q.card = 4) : ∃! s, s ∈ treesOn Q ∧ Displays R s := by
  obtain ⟨s, hs, hD⟩ := cons_exists_displays h hQ hQ4
  refine ⟨s, ⟨hs, hD⟩, fun s' ⟨hs', hD'⟩ => ?_⟩
  rw [mem_treesOn] at hs hs'
  exact cons_displays_unique h.laminar hD' hD (hs'.trans hs.symm)

/-! ### The expected difference of the scores -/

/-- **The expected difference of the scores is positive** (eq. S14 and premise 3). For weights
`m` such that every quartet tree on `L` displayed by `S` outweighs its alternatives, `S` has a
larger score on `L` than every rooted binary tree on `L` that displays other quartet trees: the
difference is the sum, over the sets of four species on which the two trees differ, of the
differences of the weights. -/
theorem cons_quartetSupport_lt {𝒞 : Finset (Finset X)} {L : Finset X}
    {S R : Finset (Finset X)} (hS : IsBinaryClusterTree 𝒞 L S) (hR : IsBinaryClusterTree 𝒞 L R)
    {m : QuartetTree X → ℝ}
    (hgap : ∀ q : QuartetTree X, q.taxa ⊆ L → Displays S q → ∀ r ∈ q.alternatives, m r < m q)
    (hdiff : ∃ q : QuartetTree X, q.taxa ⊆ L ∧ (Displays R q ↔ ¬ Displays S q)) :
    quartetSupport (restrictWeight L m) R < quartetSupport (restrictWeight L m) S := by
  unfold quartetSupport
  rw [← Finset.sum_fiberwise univ QuartetTree.taxa, ← Finset.sum_fiberwise univ QuartetTree.taxa]
  -- on each set of four species, the weight of the tree each displays
  have hval : ∀ T, IsBinaryClusterTree 𝒞 L T → ∀ Q, Q ⊆ L → ∀ t ∈ treesOn Q, Displays T t →
      (∑ s ∈ univ with s.taxa = Q, if Displays T s then restrictWeight L m s else 0) = m t := by
    intro T hT Q hQ t ht hDt
    have hQ4 : Q.card = 4 := (mem_treesOn.1 ht) ▸ t.card_taxa
    rw [Finset.sum_eq_single t]
    · rw [ite_eq_left hDt, restrictWeight, ite_eq_left ((mem_treesOn.1 ht).symm ▸ hQ)]
    · intro s hs hst
      rw [ite_eq_right]
      intro hD
      have hu := cons_existsUnique_displays hT hQ hQ4
      exact hst (hu.unique ⟨mem_treesOn.2 (mem_filter.1 hs).2, hD⟩ ⟨ht, hDt⟩)
    · intro ht'
      exact absurd (mem_filter.2 ⟨mem_univ t, mem_treesOn.1 ht⟩) ht'
  have hzero : ∀ T, ∀ Q : Finset X, ¬ (Q ⊆ L ∧ Q.card = 4) →
      (∑ s ∈ univ with s.taxa = Q, if Displays T s then restrictWeight L m s else 0) = 0 := by
    intro T Q hQ
    refine Finset.sum_eq_zero fun s hs => ?_
    have hsQ := (mem_filter.1 hs).2
    have hsL : ¬ s.taxa ⊆ L := fun hsL => hQ ⟨hsQ ▸ hsL, hsQ ▸ s.card_taxa⟩
    simp [restrictWeight, hsL]
  -- the tree displayed by `S` outweighs the one displayed by `R` on each set of four species
  have hle : ∀ Q, Q ⊆ L → ∀ r ∈ treesOn Q, Displays R r → ∀ t ∈ treesOn Q, Displays S t →
      r = t ∨ m r < m t := by
    intro Q hQ r hr hDr t ht hDt
    by_cases hrt : r = t
    · exact Or.inl hrt
    · refine Or.inr (hgap t ((mem_treesOn.1 ht).symm ▸ hQ) hDt r ?_)
      rw [QuartetTree.mem_alternatives]
      exact ⟨(mem_treesOn.1 hr).trans (mem_treesOn.1 ht).symm, hrt⟩
  obtain ⟨q, hqL, hq⟩ := hdiff
  refine Finset.sum_lt_sum (fun Q _ => ?_) ⟨q.taxa, mem_univ _, ?_⟩
  · by_cases hQ : Q ⊆ L ∧ Q.card = 4
    · obtain ⟨r, hr, hDr⟩ := cons_exists_displays hR hQ.1 hQ.2
      obtain ⟨t, ht, hDt⟩ := cons_exists_displays hS hQ.1 hQ.2
      rw [hval R hR Q hQ.1 r hr hDr, hval S hS Q hQ.1 t ht hDt]
      rcases hle Q hQ.1 r hr hDr t ht hDt with h' | h'
      · rw [h']
      · exact h'.le
    · rw [hzero R Q hQ, hzero S Q hQ]
  · obtain ⟨r, hr, hDr⟩ := cons_exists_displays hR hqL q.card_taxa
    obtain ⟨t, ht, hDt⟩ := cons_exists_displays hS hqL q.card_taxa
    rw [hval R hR _ hqL r hr hDr, hval S hS _ hqL t ht hDt]
    rcases hle _ hqL r hr hDr t ht hDt with h' | h'
    · exfalso
      subst h'
      have huR := cons_existsUnique_displays hR hqL q.card_taxa
      by_cases hRq : Displays R q
      · have : q = r := huR.unique ⟨mem_treesOn.2 rfl, hRq⟩ ⟨hr, hDr⟩
        exact hq.1 hRq (this ▸ hDt)
      · have hSq : Displays S q := by
          by_contra hSq
          exact hRq (hq.2 hSq)
        have huS := cons_existsUnique_displays hS hqL q.card_taxa
        have : q = r := huS.unique ⟨mem_treesOn.2 rfl, hSq⟩ ⟨ht, hDt⟩
        exact hRq (this ▸ hDr)
    · exact h'

/-! ### The law of large numbers -/

/-- **Consistency from the expected quartet gaps** (`thm1`, eq. S14-S15), on the species `L`.
Let the units of data be independent with law `μ`, unit `e` weighting the quartet tree `q` by
`w e q`, measurable in `e` and bounded. If every quartet tree on `L` displayed by the rooted binary
tree `S` on `L` has a larger expected weight than each of its alternatives, then the probability
that, after `k` units, `S` has a larger score than every rooted binary tree on `L` displaying other
quartet trees on `L` tends to one. -/
theorem consistent_of_quartetGaps {E : Type*} [MeasurableSpace E] {μ : Measure E}
    [IsProbabilityMeasure μ] {w : E → QuartetTree X → ℝ} (hw : ∀ q, Measurable fun e => w e q)
    {C : ℝ} (hC : ∀ e q, |w e q| ≤ C) {L : Finset X} {S : Finset (Finset X)}
    (hS : IsBinaryClusterTree univ L S)
    (hgap : ∀ q : QuartetTree X, q.taxa ⊆ L → Displays S q → ∀ r ∈ q.alternatives,
      ∫ e, w e r ∂μ < ∫ e, w e q ∂μ) :
    Tendsto (fun k => Measure.infinitePi (fun _ : ℕ => μ)
      {g | ∀ R, IsBinaryClusterTree univ L R →
        (∃ q : QuartetTree X, q.taxa ⊆ L ∧ (Displays R q ↔ ¬ Displays S q)) →
        ∑ i ∈ range k, quartetSupport (restrictWeight L (w (g i))) R <
          ∑ i ∈ range k, quartetSupport (restrictWeight L (w (g i))) S}) atTop (𝓝 1) := by
  set P := Measure.infinitePi (fun _ : ℕ => μ)
  -- the score of a tree for one unit, and its expectation
  have hint : ∀ q, Integrable (fun e => w e q) μ := fun q =>
    Integrable.of_bound (hw q).aestronglyMeasurable C
      (ae_of_all _ fun e => by rw [Real.norm_eq_abs]; exact hC e q)
  have hscore_int : ∀ T, Integrable (fun e => quartetSupport (restrictWeight L (w e)) T) μ := by
    intro T
    unfold quartetSupport restrictWeight
    refine integrable_finsetSum _ fun s _ => ?_
    by_cases hD : Displays T s <;> by_cases hL : s.taxa ⊆ L <;> simp [hD, hL, hint s]
  have hscore_meas : ∀ T, Measurable fun e => quartetSupport (restrictWeight L (w e)) T := by
    intro T
    unfold quartetSupport restrictWeight
    refine Finset.measurable_sum _ fun s _ => ?_
    by_cases hD : Displays T s <;> by_cases hL : s.taxa ⊆ L <;> simp [hD, hL, hw s]
  have hscore_mean : ∀ T, ∫ e, quartetSupport (restrictWeight L (w e)) T ∂μ =
      quartetSupport (restrictWeight L fun q => ∫ e, w e q ∂μ) T := by
    intro T
    unfold quartetSupport restrictWeight
    rw [integral_finsetSum _ fun s _ => ?_]
    · refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hD : Displays T s <;> by_cases hL : s.taxa ⊆ L <;> simp [hD, hL]
    · by_cases hD : Displays T s <;> by_cases hL : s.taxa ⊆ L <;> simp [hD, hL, hint s]
  -- the difference of the scores of `S` and `R` for one unit (eq. S14)
  set F : Finset (Finset X) → E → ℝ := fun R e =>
    quartetSupport (restrictWeight L (w e)) S - quartetSupport (restrictWeight L (w e)) R
    with hF
  have hFm : ∀ R, Measurable (F R) := fun R => (hscore_meas S).sub (hscore_meas R)
  have hFi : ∀ R, Integrable (F R) μ := fun R => (hscore_int S).sub (hscore_int R)
  have hpos : ∀ R, IsBinaryClusterTree univ L R →
      (∃ q : QuartetTree X, q.taxa ⊆ L ∧ (Displays R q ↔ ¬ Displays S q)) →
      0 < ∫ e, F R e ∂μ := by
    intro R hR hdiff
    rw [hF, integral_sub (hscore_int S) (hscore_int R), hscore_mean, hscore_mean, sub_pos]
    exact cons_quartetSupport_lt hS hR (fun q hq hD r hr => hgap q hq hD r hr) hdiff
  -- the strong law of large numbers for the units (eq. S15)
  have hslln : ∀ R, ∀ᵐ g ∂P, Tendsto (fun n : ℕ => (∑ i ∈ range n, F R (g i)) / n) atTop
      (𝓝 (∫ e, F R e ∂μ)) := by
    intro R
    have hind : iIndepFun (fun i (g : ℕ → E) => F R (g i)) P :=
      iIndepFun_infinitePi (P := fun _ : ℕ => μ) (X := fun _ => F R) fun _ => hFm R
    have hmp : ∀ i, MeasurePreserving (fun g : ℕ → E => g i) P μ := fun i =>
      measurePreserving_eval_infinitePi (fun _ : ℕ => μ) i
    have hident : ∀ i, IdentDistrib (fun g : ℕ → E => F R (g i)) (fun g => F R (g 0)) P P := by
      intro i
      refine ⟨((hFm R).comp (hmp i).measurable).aemeasurable,
        ((hFm R).comp (hmp 0).measurable).aemeasurable, ?_⟩
      change Measure.map (F R ∘ fun g : ℕ → E => g i) P = Measure.map (F R ∘ fun g => g 0) P
      rw [← Measure.map_map (hFm R) (hmp i).measurable, ← Measure.map_map (hFm R)
        (hmp 0).measurable, (hmp i).map_eq, (hmp 0).map_eq]
    have hint0 : Integrable (fun g : ℕ → E => F R (g 0)) P :=
      (hmp 0).integrable_comp_of_integrable (hFi R)
    have := strong_law_ae_real (fun i (g : ℕ → E) => F R (g i)) hint0
      (fun i j hij => hind.indepFun hij) hident
    have hmean : ∫ g, F R (g 0) ∂P = ∫ e, F R e ∂μ := by
      rw [← integral_map (hmp 0).measurable.aemeasurable (hFm R).aestronglyMeasurable,
        (hmp 0).map_eq]
    filter_upwards [this] with g hg
    rw [← hmean]
    exact hg
  refine Astral.tendsto_measure_of_ae_eventually ?_
  filter_upwards [ae_all_iff.2 hslln] with g hg
  set 𝓡 := univ.filter fun R : Finset (Finset X) => IsBinaryClusterTree univ L R ∧
    ∃ q : QuartetTree X, q.taxa ⊆ L ∧ (Displays R q ↔ ¬ Displays S q)
  have hev : ∀ R ∈ 𝓡, ∀ᶠ k in atTop,
      ∑ i ∈ range k, quartetSupport (restrictWeight L (w (g i))) R <
        ∑ i ∈ range k, quartetSupport (restrictWeight L (w (g i))) S := by
    intro R hR
    obtain ⟨hR1, hR2⟩ := (mem_filter.1 hR).2
    filter_upwards [(hg R).eventually (lt_mem_nhds (hpos R hR1 hR2)),
      eventually_gt_atTop 0] with k hk hk0
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk0
    have h1 : 0 < ∑ i ∈ range k, F R (g i) := (div_pos_iff_of_pos_right hkpos).1 hk
    simp only [hF, Finset.sum_sub_distrib] at h1
    linarith
  filter_upwards [(Filter.eventually_all_finset 𝓡).2 hev] with k hk R hR1 hR2
  exact hk R (mem_filter.2 ⟨mem_univ _, hR1, hR2⟩)

/-- The clusters of a binary species tree form a rooted binary tree on all the species. -/
theorem cons_isBinaryClusterTree_species {σ : SpeciesTree X} (hσ : σ.IsBinary) :
    IsBinaryClusterTree univ univ σ.clusters :=
  isBinaryClusterTree_univ_iff.2
    ⟨σ.isHierarchy, (σ.isBinary_iff_card_childClusters).1 hσ, fun _ _ _ => mem_univ _⟩

/-- The quartet support on all the species of a rooted tree is that of its unrooted tree. -/
theorem cons_quartetSupport_restrictWeight_univ (v : QuartetTree X → ℝ) (H : Finset (Finset X)) :
    quartetSupport (restrictWeight univ v) H = quartetSupport v (unroot H) := by
  unfold quartetSupport restrictWeight
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [subset_univ, ite_true, Phylogenetics.displays_unroot_iff]

/-- A binary tree other than the unrooted tree of the species tree `σ` is the unrooted tree of a
rooted binary tree on all the species that displays, on some set of four species, another quartet
tree than `σ`: two unrooted trees that display the same quartet trees are equal
(`Phylogenetics.subset_of_forall_displays`). -/
theorem cons_exists_rooted_of_ne {σ : SpeciesTree X} {T : Finset (Finset X)} (hT : IsBinaryTree T)
    (hne : T ≠ unroot σ.clusters) :
    ∃ R, IsBinaryClusterTree univ univ R ∧ unroot R = T ∧
      ∃ q : QuartetTree X, q.taxa ⊆ univ ∧ (Displays R q ↔ ¬ Displays σ.clusters q) := by
  obtain ⟨R, hR, rfl⟩ := hT.exists_isBinaryClusterTree (𝒞 := univ) (subset_univ _)
  refine ⟨R, hR, rfl, ?_⟩
  by_contra hno
  push Not at hno
  have hiff : ∀ q, Displays (unroot R) q ↔ Displays (unroot σ.clusters) q := by
    intro q
    rw [Phylogenetics.displays_unroot_iff, Phylogenetics.displays_unroot_iff]
    rcases hno q (subset_univ _) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact iff_of_true h1 h2
    · exact iff_of_false h1 h2
  have hu1 : IsUnrootedTree (unroot R) := ⟨R, hR.isHierarchy, rfl⟩
  have hu2 : IsUnrootedTree (unroot σ.clusters) := ⟨σ.clusters, σ.isHierarchy, rfl⟩
  exact hne (subset_antisymm (subset_of_forall_displays hu2 hu1 fun q hq => (hiff q).1 hq)
    (subset_of_forall_displays hu1 hu2 fun q hq => (hiff q).2 hq))

/-- **Consistency among the unrooted trees** (`thm1`, eq. S14-S15). If every quartet tree
displayed by the unrooted tree of the binary species tree `σ` has a larger expected weight than
each of its alternatives, then the probability that it is the only binary unrooted tree of largest
score after `k` units tends to one. -/
theorem cons_tendsto_isUniqueMax {E : Type*} [MeasurableSpace E] {μ : Measure E}
    [IsProbabilityMeasure μ] {w : E → QuartetTree X → ℝ} (hw : ∀ q, Measurable fun e => w e q)
    {C : ℝ} (hC : ∀ e q, |w e q| ≤ C) {σ : SpeciesTree X} (hσ : σ.IsBinary)
    (hgap : ∀ q : QuartetTree X, Displays (unroot σ.clusters) q → ∀ r ∈ q.alternatives,
      ∫ e, w e r ∂μ < ∫ e, w e q ∂μ) :
    Tendsto (fun k => Measure.infinitePi (fun _ : ℕ => μ)
      {g | ∀ T, IsBinaryTree T → T ≠ unroot σ.clusters →
        ∑ i ∈ range k, quartetSupport (w (g i)) T <
          ∑ i ∈ range k, quartetSupport (w (g i)) (unroot σ.clusters)}) atTop (𝓝 1) := by
  have h := consistent_of_quartetGaps hw hC (cons_isBinaryClusterTree_species hσ)
    (fun q _ hq r hr => hgap q (Phylogenetics.displays_unroot_iff.2 hq) r hr)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
    (fun k => measure_mono fun g hg T hT hTS => ?_) (fun _ => prob_le_one)
  obtain ⟨R, hR, rfl, hdiff⟩ := cons_exists_rooted_of_ne hT hTS
  have := hg R hR hdiff
  simp only [cons_quartetSupport_restrictWeight_univ] at this
  exact this

end Caster

/-! ### The gene trees of a four-taxon species tree -/

namespace Wastral.QuartetSpeciesTree

open TimedTree in
/-- Computes, in one case of the construction of the gene tree of the caterpillar, the SU lengths
of the cherries of the three quartet trees (`cherryLength`), and compares them. -/
macro "cons_cat_cherry" hr:ident hy:ident "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    all_goals simp only [geneTree, Sources.coalescePopulation_pair,
      Sources.coalescePopulation_triple, Sources.coalescePopulation_quad,
      Sources.coalescePopulation_single, WithTop.coe_lt_coe,
      WithTop.coe_lt_top, zero_add, add_assoc, add_lt_add_iff_left, ite_true, ite_false,
      List.cons_append, List.nil_append, List.headD_cons, swap01, swap12, swapBC4, swapAB4,
      merge3_zero, merge3_one, merge3_two, merge4_zero, merge4_one, merge4_two, merge4_three,
      merge4_four, merge4_five, Fin.isValue, Fin.reduceEq, $hs,*]
    all_goals simp only [GeneTreeData.cherryLength, quartetABCD_val,
      quartetACBD_val, quartetADBC_val]
    all_goals repeat rw [Finset.sum_pair (by decide)]
    all_goals repeat (first | rw [pairLength_suGeneTree_join] | rw [pairLength_suGeneTree_leaf])
    all_goals try (simp only [tree_join, tree_leaf, GeneTree.leafSet_node,
      GeneTree.leafSet_leaf]; decide)
    all_goals try (simp only [rootHeight_join, rootHeight_leaf]; linarith)
    all_goals try (exact Finset.insert_nonempty _ _)
    all_goals simp only [tree_join, tree_leaf, GeneTree.leafSet_node, GeneTree.leafSet_leaf,
      rootHeight_join, rootHeight_leaf]
    all_goals try simp +decide only [ite_true, ite_false, zero_add, add_zero]
    all_goals simp only [integral_eq_catPrim $hr, catPrim_leaf_a, catPrim_leaf_b, catPrim_leaf_c,
      catPrim_leaf_d, catPrim_low]
    all_goals repeat rw [catPrim_upper $hy]
    all_goals try decide
    all_goals try linarith
    all_goals try (intro; linarith)
    all_goals try (intro h; exfalso; revert h; decide)
    all_goals try ring_nf))

open TimedTree in
/-- The same for the balanced tree. -/
macro "cons_bal_cherry" hr:ident "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    all_goals simp only [geneTree, Sources.coalescePopulation_pair,
      Sources.coalescePopulation_triple, Sources.coalescePopulation_quad,
      Sources.coalescePopulation_single, WithTop.coe_lt_coe,
      WithTop.coe_lt_top, zero_add, sub_add_lt_self_iff, ite_true, ite_false,
      List.cons_append, List.nil_append, List.headD_cons, swap01, swap12, swapBC4, swapAB4,
      merge3_zero, merge3_one, merge3_two, merge4_zero, merge4_one, merge4_two, merge4_three,
      merge4_four, merge4_five, Fin.isValue, Fin.reduceEq, $hs,*]
    all_goals simp only [GeneTreeData.cherryLength, quartetABCD_val,
      quartetACBD_val, quartetADBC_val]
    all_goals repeat rw [Finset.sum_pair (by decide)]
    all_goals repeat (first | rw [pairLength_suGeneTree_join] | rw [pairLength_suGeneTree_leaf])
    all_goals try (simp only [tree_join, tree_leaf, GeneTree.leafSet_node,
      GeneTree.leafSet_leaf]; decide)
    all_goals try (simp only [rootHeight_join, rootHeight_leaf]; linarith)
    all_goals try (exact Finset.insert_nonempty _ _)
    all_goals simp only [tree_join, tree_leaf, GeneTree.leafSet_node, GeneTree.leafSet_leaf,
      rootHeight_join, rootHeight_leaf]
    all_goals try simp +decide only [ite_true, ite_false, zero_add, add_zero]
    all_goals simp only [integral_eq_balPrim $hr, balPrim_leaf_a, balPrim_leaf_b, balPrim_leaf_c,
      balPrim_leaf_d, balPrim_low_p, balPrim_low_q]
    all_goals repeat rw [balPrim_upper]
    all_goals try linarith
    all_goals try ring_nf))

end Wastral.QuartetSpeciesTree

namespace Caster

open Wastral.QuartetSpeciesTree

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option maxHeartbeats 8000000 in
/-- **Exchanging `b` and `c` on deep coalescence, caterpillar.** When `a` and `b` do not coalesce
below `q`, the lineages of `a`, `b`, `c` are exchangeable above `q`: exchanging the roles of `b`
and `c` in the choices of the pairs (`Wastral.catSwapBC`) exchanges the cherry lengths of `ab|cd`
and `ac|bd` and keeps that of `ad|bc`, under any rate field. -/
theorem cons_cherries_catSwapBC {f y₀ la lb lc ld : ℝ}
    (hv : (caterpillar f y₀ la lb lc ld).IsValid) {r : RateField}
    (hr : CatIntegrable f y₀ la lb lc ld r) (ω : Sources) (hc : ∀ P k, 0 ≤ ω.clock P k)
    (h0 : ¬ ω.clock 0 0 < f) :
    ((caterpillar f y₀ la lb lc ld).suGeneTree r ((caterpillar f y₀ la lb lc ld).geneTree
      (catSwapBC f y₀ ω))).cherryLength quartetABCD =
      ((caterpillar f y₀ la lb lc ld).suGeneTree r ((caterpillar f y₀ la lb lc ld).geneTree
        ω)).cherryLength quartetACBD ∧
    ((caterpillar f y₀ la lb lc ld).suGeneTree r ((caterpillar f y₀ la lb lc ld).geneTree
      (catSwapBC f y₀ ω))).cherryLength quartetACBD =
      ((caterpillar f y₀ la lb lc ld).suGeneTree r ((caterpillar f y₀ la lb lc ld).geneTree
        ω)).cherryLength quartetABCD ∧
    ((caterpillar f y₀ la lb lc ld).suGeneTree r ((caterpillar f y₀ la lb lc ld).geneTree
      (catSwapBC f y₀ ω))).cherryLength quartetADBC =
      ((caterpillar f y₀ la lb lc ld).suGeneTree r ((caterpillar f y₀ la lb lc ld).geneTree
        ω)).cherryLength quartetADBC := by
  obtain ⟨hf, hy, hla, hlb, hlc, hld⟩ := hv
  have c00 := hc 0 0; have c10 := hc 1 0; have c11 := hc 1 1; have c20 := hc 2 0
  have c21 := hc 2 1; have c22 := hc 2 2
  generalize hm1 : ω.pick3 1 = m1
  generalize hm2 : ω.pick3 2 = m2
  generalize hm4 : ω.pick4 2 = m4
  have hτ1 : (catSwapBC f y₀ ω).pick3 1 = swap01 m1 := by rw [catSwapBC_pick3_one, hm1]
  have hτ2 := catSwapBC_pick3_two f y₀ ω
  have hτ4 : (catSwapBC f y₀ ω).pick4 2 = swapBC4 m4 := by rw [catSwapBC_pick4_two, hm4]
  rw [hm2, hm4] at hτ2
  simp only [h0, not_false_eq_true, true_and] at hτ2
  by_cases h1 : ω.clock 1 1 < y₀
  · simp only [h1, not_true_eq_false, false_and, ite_false] at hτ2
    by_cases h2 : ω.clock 1 1 + ω.clock 1 0 < y₀
    · rcases fin3_cases m1 with rfl | rfl | rfl
      all_goals (refine ⟨?_, ?_, ?_⟩ <;>
        cons_cat_cherry hr hy [catSwapBC_clock, hτ1, hτ2, hτ4, hm1, hm2, hm4, h0, h1, h2])
    · rcases fin3_cases m1 with rfl | rfl | rfl <;> rcases fin3_cases m2 with rfl | rfl | rfl
      all_goals (refine ⟨?_, ?_, ?_⟩ <;>
        cons_cat_cherry hr hy [catSwapBC_clock, hτ1, hτ2, hτ4, hm1, hm2, hm4, h0, h1, h2])
  · simp only [h1, not_false_eq_true, true_and] at hτ2
    rcases fin6_cases m4 with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases fin3_cases m2 with rfl | rfl | rfl
    all_goals (try simp +decide only [swap12, ite_true, ite_false] at hτ2)
    all_goals (refine ⟨?_, ?_, ?_⟩ <;>
      cons_cat_cherry hr hy [catSwapBC_clock, hτ1, hτ2, hτ4, hm1, hm2, hm4, h0, h1])

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option maxHeartbeats 8000000 in
/-- **Exchanging `a` and `b`, caterpillar.** Exchanging the roles of `a` and `b` in the choices of
the pairs (`Wastral.catSwapAB`) keeps the cherry length of `ab|cd` and exchanges those of `ac|bd`
and `ad|bc`, under any rate field. -/
theorem cons_cherries_catSwapAB {f y₀ la lb lc ld : ℝ}
    (hv : (caterpillar f y₀ la lb lc ld).IsValid) {r : RateField}
    (hr : CatIntegrable f y₀ la lb lc ld r) (ω : Sources) (hc : ∀ P k, 0 ≤ ω.clock P k) :
    ((caterpillar f y₀ la lb lc ld).suGeneTree r ((caterpillar f y₀ la lb lc ld).geneTree
      (catSwapAB f y₀ ω))).cherryLength quartetABCD =
      ((caterpillar f y₀ la lb lc ld).suGeneTree r ((caterpillar f y₀ la lb lc ld).geneTree
        ω)).cherryLength quartetABCD ∧
    ((caterpillar f y₀ la lb lc ld).suGeneTree r ((caterpillar f y₀ la lb lc ld).geneTree
      (catSwapAB f y₀ ω))).cherryLength quartetACBD =
      ((caterpillar f y₀ la lb lc ld).suGeneTree r ((caterpillar f y₀ la lb lc ld).geneTree
        ω)).cherryLength quartetADBC ∧
    ((caterpillar f y₀ la lb lc ld).suGeneTree r ((caterpillar f y₀ la lb lc ld).geneTree
      (catSwapAB f y₀ ω))).cherryLength quartetADBC =
      ((caterpillar f y₀ la lb lc ld).suGeneTree r ((caterpillar f y₀ la lb lc ld).geneTree
        ω)).cherryLength quartetACBD := by
  obtain ⟨hf, hy, hla, hlb, hlc, hld⟩ := hv
  have c00 := hc 0 0; have c10 := hc 1 0; have c11 := hc 1 1; have c20 := hc 2 0
  have c21 := hc 2 1; have c22 := hc 2 2
  generalize hm1 : ω.pick3 1 = m1
  generalize hm2 : ω.pick3 2 = m2
  generalize hm4 : ω.pick4 2 = m4
  have hτ1 : (catSwapAB f y₀ ω).pick3 1 = swap12 m1 := by rw [catSwapAB_pick3_one, hm1]
  have hτ2 := catSwapAB_pick3_two f y₀ ω
  have hτ4 : (catSwapAB f y₀ ω).pick4 2 = swapAB4 m4 := by rw [catSwapAB_pick4_two, hm4]
  rw [hm2, hm4] at hτ2
  by_cases h0 : ω.clock 0 0 < f
  · simp only [h0, not_true_eq_false, false_and, ite_false] at hτ2
    by_cases hq : ω.clock 1 0 < y₀
    · (refine ⟨?_, ?_, ?_⟩ <;>
        cons_cat_cherry hr hy [catSwapAB_clock, hτ1, hτ2, hτ4, hm1, hm2, hm4, h0, hq])
    · rcases fin3_cases m2 with rfl | rfl | rfl
      all_goals (refine ⟨?_, ?_, ?_⟩ <;>
        cons_cat_cherry hr hy [catSwapAB_clock, hτ1, hτ2, hτ4, hm1, hm2, hm4, h0, hq])
  · simp only [h0, not_false_eq_true, true_and] at hτ2
    by_cases h1 : ω.clock 1 1 < y₀
    · simp only [h1, not_true_eq_false, false_and, ite_false] at hτ2
      by_cases h2 : ω.clock 1 1 + ω.clock 1 0 < y₀
      · rcases fin3_cases m1 with rfl | rfl | rfl
        all_goals (refine ⟨?_, ?_, ?_⟩ <;>
          cons_cat_cherry hr hy [catSwapAB_clock, hτ1, hτ2, hτ4, hm1, hm2, hm4, h0, h1, h2])
      · rcases fin3_cases m1 with rfl | rfl | rfl <;> rcases fin3_cases m2 with rfl | rfl | rfl
        all_goals (refine ⟨?_, ?_, ?_⟩ <;>
          cons_cat_cherry hr hy [catSwapAB_clock, hτ1, hτ2, hτ4, hm1, hm2, hm4, h0, h1, h2])
    · simp only [h1, not_false_eq_true, true_and] at hτ2
      rcases fin6_cases m4 with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases fin3_cases m2 with rfl | rfl | rfl
      all_goals (try simp +decide only [swap12, ite_true, ite_false] at hτ2)
      all_goals (refine ⟨?_, ?_, ?_⟩ <;>
        cons_cat_cherry hr hy [catSwapAB_clock, hτ1, hτ2, hτ4, hm1, hm2, hm4, h0, h1])

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option maxHeartbeats 8000000 in
/-- **Exchanging `b` and `c` on deep coalescence, balanced tree.** When neither `a, b` nor `c, d`
coalesce below the root, the four lineages are exchangeable above it: exchanging the roles of `b`
and `c` in the choices of the pairs (`Wastral.balSwapBC`) exchanges the cherry lengths of `ab|cd`
and `ac|bd` and keeps that of `ad|bc`, under any rate field. -/
theorem cons_cherries_balSwapBC {x₀ y₀ la lb lc ld : ℝ}
    (hv : (balanced x₀ y₀ la lb lc ld).IsValid) {r : RateField}
    (hr : RateIntegrable (balanced x₀ y₀ la lb lc ld) r) (ω : Sources)
    (hc : ∀ P k, 0 ≤ ω.clock P k) (h0 : ¬ ω.clock 0 0 < x₀) (h1 : ¬ ω.clock 1 0 < y₀) :
    ((balanced x₀ y₀ la lb lc ld).suGeneTree r ((balanced x₀ y₀ la lb lc ld).geneTree
      (balSwapBC x₀ y₀ ω))).cherryLength quartetABCD =
      ((balanced x₀ y₀ la lb lc ld).suGeneTree r ((balanced x₀ y₀ la lb lc ld).geneTree
        ω)).cherryLength quartetACBD ∧
    ((balanced x₀ y₀ la lb lc ld).suGeneTree r ((balanced x₀ y₀ la lb lc ld).geneTree
      (balSwapBC x₀ y₀ ω))).cherryLength quartetACBD =
      ((balanced x₀ y₀ la lb lc ld).suGeneTree r ((balanced x₀ y₀ la lb lc ld).geneTree
        ω)).cherryLength quartetABCD ∧
    ((balanced x₀ y₀ la lb lc ld).suGeneTree r ((balanced x₀ y₀ la lb lc ld).geneTree
      (balSwapBC x₀ y₀ ω))).cherryLength quartetADBC =
      ((balanced x₀ y₀ la lb lc ld).suGeneTree r ((balanced x₀ y₀ la lb lc ld).geneTree
        ω)).cherryLength quartetADBC := by
  obtain ⟨hx, hy, hla, hlb, hlc, hld⟩ := hv
  have c00 := hc 0 0; have c10 := hc 1 0; have c20 := hc 2 0
  have c21 := hc 2 1; have c22 := hc 2 2
  generalize hm2 : ω.pick3 2 = m2
  generalize hm4 : ω.pick4 2 = m4
  have hτ2 := balSwapBC_pick3_two x₀ y₀ ω
  have hτ4 : (balSwapBC x₀ y₀ ω).pick4 2 = swapBC4 m4 := by rw [balSwapBC_pick4_two, hm4]
  rw [hm2, hm4] at hτ2
  simp only [h0, not_false_eq_true, true_and, h1] at hτ2
  rcases fin6_cases m4 with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases fin3_cases m2 with rfl | rfl | rfl
  all_goals (try simp +decide only [swap12, ite_true, ite_false] at hτ2)
  all_goals (refine ⟨?_, ?_, ?_⟩ <;>
    cons_bal_cherry hr [balSwapBC_clock, hτ2, hτ4, hm2, hm4, h0, h1])

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option maxHeartbeats 8000000 in
/-- **Exchanging `a` and `b`, balanced tree.** Exchanging the roles of `a` and `b` in the choices
of the pairs (`Wastral.balSwapAB`) keeps the cherry length of `ab|cd` and exchanges those of
`ac|bd` and `ad|bc`, under any rate field. -/
theorem cons_cherries_balSwapAB {x₀ y₀ la lb lc ld : ℝ}
    (hv : (balanced x₀ y₀ la lb lc ld).IsValid) {r : RateField}
    (hr : RateIntegrable (balanced x₀ y₀ la lb lc ld) r) (ω : Sources)
    (hc : ∀ P k, 0 ≤ ω.clock P k) :
    ((balanced x₀ y₀ la lb lc ld).suGeneTree r ((balanced x₀ y₀ la lb lc ld).geneTree
      (balSwapAB x₀ y₀ ω))).cherryLength quartetABCD =
      ((balanced x₀ y₀ la lb lc ld).suGeneTree r ((balanced x₀ y₀ la lb lc ld).geneTree
        ω)).cherryLength quartetABCD ∧
    ((balanced x₀ y₀ la lb lc ld).suGeneTree r ((balanced x₀ y₀ la lb lc ld).geneTree
      (balSwapAB x₀ y₀ ω))).cherryLength quartetACBD =
      ((balanced x₀ y₀ la lb lc ld).suGeneTree r ((balanced x₀ y₀ la lb lc ld).geneTree
        ω)).cherryLength quartetADBC ∧
    ((balanced x₀ y₀ la lb lc ld).suGeneTree r ((balanced x₀ y₀ la lb lc ld).geneTree
      (balSwapAB x₀ y₀ ω))).cherryLength quartetADBC =
      ((balanced x₀ y₀ la lb lc ld).suGeneTree r ((balanced x₀ y₀ la lb lc ld).geneTree
        ω)).cherryLength quartetACBD := by
  obtain ⟨hx, hy, hla, hlb, hlc, hld⟩ := hv
  have c00 := hc 0 0; have c10 := hc 1 0; have c20 := hc 2 0
  have c21 := hc 2 1; have c22 := hc 2 2
  generalize hm2 : ω.pick3 2 = m2
  generalize hm4 : ω.pick4 2 = m4
  have hτ2 := balSwapAB_pick3_two x₀ y₀ ω
  have hτ4 : (balSwapAB x₀ y₀ ω).pick4 2 = swapAB4 m4 := by rw [balSwapAB_pick4_two, hm4]
  rw [hm2, hm4] at hτ2
  by_cases h0 : ω.clock 0 0 < x₀
  · simp only [h0, not_true_eq_false, false_and, ite_false] at hτ2
    by_cases h1 : ω.clock 1 0 < y₀
    · (refine ⟨?_, ?_, ?_⟩ <;> cons_bal_cherry hr [balSwapAB_clock, hτ2, hτ4, hm2, hm4, h0, h1])
    · rcases fin3_cases m2 with rfl | rfl | rfl
      all_goals (refine ⟨?_, ?_, ?_⟩ <;>
        cons_bal_cherry hr [balSwapAB_clock, hτ2, hτ4, hm2, hm4, h0, h1])
  · simp only [h0, not_false_eq_true, true_and] at hτ2
    by_cases h1 : ω.clock 1 0 < y₀
    · simp only [h1, true_or, ite_true] at hτ2
      rcases fin3_cases m2 with rfl | rfl | rfl
      all_goals (refine ⟨?_, ?_, ?_⟩ <;>
        cons_bal_cherry hr [balSwapAB_clock, hτ2, hτ4, hm2, hm4, h0, h1])
    · simp only [h1, false_or, not_false_eq_true, true_and] at hτ2
      rcases fin6_cases m4 with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases fin3_cases m2 with rfl | rfl | rfl
      all_goals (try simp +decide only [swap12, ite_true, ite_false] at hτ2)
      all_goals (refine ⟨?_, ?_, ?_⟩ <;>
        cons_bal_cherry hr [balSwapAB_clock, hτ2, hτ4, hm2, hm4, h0, h1])

/-! ### Shallow coalescence: the topology of the species tree -/

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option maxHeartbeats 8000000 in
/-- **Without deep coalescence, caterpillar.** When `a` and `b` coalesce below `q`, the gene tree
has the topology `ab|cd` with a positive internal branch: the cherry length of `ab|cd` is smaller
than those of `ac|bd` and `ad|bc`, which are equal. The hypotheses `hK` and `hmono` are the
positivity of the rates, along the lineage of `a, b` and above `q`. -/
theorem cons_cherries_cat_shallow {f y₀ la lb lc ld : ℝ}
    (hv : (caterpillar f y₀ la lb lc ld).IsValid) {r : RateField}
    (hr : CatIntegrable f y₀ la lb lc ld r) (ω : Sources) (hc : ∀ P k, 0 ≤ ω.clock P k)
    (h0 : ω.clock 0 0 < f)
    (hK : ∀ t, f ≤ t → catLow f y₀ la lb lc ld r ({0} ∪ {1}) (ω.clock 0 0) <
      catK f y₀ la lb lc ld r t)
    (hmono : ∀ s t, s ≤ t → catK f y₀ la lb lc ld r s ≤ catK f y₀ la lb lc ld r t) :
    ((caterpillar f y₀ la lb lc ld).suGeneTree r ((caterpillar f y₀ la lb lc ld).geneTree
      ω)).cherryLength quartetABCD <
      ((caterpillar f y₀ la lb lc ld).suGeneTree r ((caterpillar f y₀ la lb lc ld).geneTree
        ω)).cherryLength quartetACBD ∧
    ((caterpillar f y₀ la lb lc ld).suGeneTree r ((caterpillar f y₀ la lb lc ld).geneTree
      ω)).cherryLength quartetACBD =
      ((caterpillar f y₀ la lb lc ld).suGeneTree r ((caterpillar f y₀ la lb lc ld).geneTree
        ω)).cherryLength quartetADBC := by
  obtain ⟨hf, hy, hla, hlb, hlc, hld⟩ := hv
  have c00 := hc 0 0; have c10 := hc 1 0; have c11 := hc 1 1; have c20 := hc 2 0
  have c21 := hc 2 1; have c22 := hc 2 2
  have k1 := hK (f + ω.clock 1 0) (by linarith)
  have k2 := hK (f + y₀ + ω.clock 2 1) (by linarith)
  have k3 := hK (f + y₀ + ω.clock 2 1 + ω.clock 2 0) (by linarith)
  have k4 := hmono (f + y₀ + ω.clock 2 1) (f + y₀ + ω.clock 2 1 + ω.clock 2 0) (by linarith)
  generalize hm2 : ω.pick3 2 = m2
  by_cases hq : ω.clock 1 0 < y₀
  · refine ⟨?_, ?_⟩ <;> cons_cat_cherry hr hy [h0, hq, hm2]
    all_goals linarith
  · rcases fin3_cases m2 with rfl | rfl | rfl
    all_goals (refine ⟨?_, ?_⟩ <;> cons_cat_cherry hr hy [h0, hq, hm2])
    all_goals linarith

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option maxHeartbeats 8000000 in
/-- **Without deep coalescence, balanced tree.** When `a, b` coalesce below the root or `c, d`
do, the gene tree has the topology `ab|cd` with a positive internal branch. -/
theorem cons_cherries_bal_shallow {x₀ y₀ la lb lc ld : ℝ}
    (hv : (balanced x₀ y₀ la lb lc ld).IsValid) {r : RateField}
    (hr : RateIntegrable (balanced x₀ y₀ la lb lc ld) r) (ω : Sources)
    (hc : ∀ P k, 0 ≤ ω.clock P k) (hD : ω.clock 0 0 < x₀ ∨ ω.clock 1 0 < y₀)
    (hK01 : ω.clock 0 0 < x₀ → ∀ t, x₀ ≤ t →
      balLow x₀ y₀ la lb lc ld r ({0} ∪ {1}) (ω.clock 0 0) < balK x₀ y₀ la lb lc ld r t)
    (hK23 : ω.clock 1 0 < y₀ → ∀ t, x₀ ≤ t →
      balLow x₀ y₀ la lb lc ld r ({2} ∪ {3}) (x₀ - y₀ + ω.clock 1 0) <
        balK x₀ y₀ la lb lc ld r t)
    (hmono : ∀ s t, s ≤ t → balK x₀ y₀ la lb lc ld r s ≤ balK x₀ y₀ la lb lc ld r t) :
    ((balanced x₀ y₀ la lb lc ld).suGeneTree r ((balanced x₀ y₀ la lb lc ld).geneTree
      ω)).cherryLength quartetABCD <
      ((balanced x₀ y₀ la lb lc ld).suGeneTree r ((balanced x₀ y₀ la lb lc ld).geneTree
        ω)).cherryLength quartetACBD ∧
    ((balanced x₀ y₀ la lb lc ld).suGeneTree r ((balanced x₀ y₀ la lb lc ld).geneTree
      ω)).cherryLength quartetACBD =
      ((balanced x₀ y₀ la lb lc ld).suGeneTree r ((balanced x₀ y₀ la lb lc ld).geneTree
        ω)).cherryLength quartetADBC := by
  obtain ⟨hx, hy, hla, hlb, hlc, hld⟩ := hv
  have c00 := hc 0 0; have c10 := hc 1 0; have c20 := hc 2 0
  have c21 := hc 2 1; have c22 := hc 2 2
  generalize hm2 : ω.pick3 2 = m2
  have k5 := hmono (x₀ + ω.clock 2 1) (x₀ + ω.clock 2 1 + ω.clock 2 0) (by linarith)
  by_cases h0 : ω.clock 0 0 < x₀
  · have k1 := hK01 h0 (x₀ + ω.clock 2 0) (by linarith)
    have k2 := hK01 h0 (x₀ + ω.clock 2 1) (by linarith)
    have k3 := hK01 h0 (x₀ + ω.clock 2 1 + ω.clock 2 0) (by linarith)
    by_cases h1 : ω.clock 1 0 < y₀
    · have k4 := hK23 h1 (x₀ + ω.clock 2 0) (by linarith)
      refine ⟨?_, ?_⟩ <;> cons_bal_cherry hr [h0, h1, hm2]
      all_goals linarith
    · rcases fin3_cases m2 with rfl | rfl | rfl
      all_goals (refine ⟨?_, ?_⟩ <;> cons_bal_cherry hr [h0, h1, hm2])
      all_goals linarith
  · have h1 : ω.clock 1 0 < y₀ := hD.resolve_left h0
    have k2 := hK23 h1 (x₀ + ω.clock 2 1) (by linarith)
    have k3 := hK23 h1 (x₀ + ω.clock 2 1 + ω.clock 2 0) (by linarith)
    rcases fin3_cases m2 with rfl | rfl | rfl
    all_goals (refine ⟨?_, ?_⟩ <;> cons_bal_cherry hr [h0, h1, hm2])
    all_goals linarith

/-- Above `q`, the SU length along the lineages of the caterpillar grows with the height. -/
theorem cons_catK_mono {f y₀ la lb lc ld : ℝ} {r : RateField}
    (hr : CatIntegrable f y₀ la lb lc ld r) (hpos : ∀ D h, 0 ≤ r D h) (s t : ℝ) (hst : s ≤ t) :
    catK f y₀ la lb lc ld r s ≤ catK f y₀ la lb lc ld r t := by
  have h := integral_eq_catPrim hr {0, 1, 2} s t
  have : 0 ≤ ∫ h in s..t, r ((caterpillar f y₀ la lb lc ld).branchAt {0, 1, 2} h) h :=
    intervalIntegral.integral_nonneg hst fun u _ => hpos _ _
  unfold catK
  linarith

/-- With positive rates, the SU length of the lineage of `a, b` from a coalescence below `q` to
any height above `q` is positive. -/
theorem cons_catK_gt {f y₀ la lb lc ld : ℝ} (hy : 0 ≤ y₀) {r : RateField}
    (hr : CatIntegrable f y₀ la lb lc ld r) (hpos : ∀ D h, 0 < r D h) {a : ℝ} (ha : a < f)
    (t : ℝ) (ht : f ≤ t) :
    catLow f y₀ la lb lc ld r ({0} ∪ {1}) a < catK f y₀ la lb lc ld r t := by
  rw [← catPrim_upper hy (C := {0} ∪ {1}) (by decide) ht
    (fun h3 => absurd h3 (by decide))]
  have h := integral_eq_catPrim hr ({0} ∪ {1}) a t
  have : 0 < ∫ h in a..t, r ((caterpillar f y₀ la lb lc ld).branchAt ({0} ∪ {1}) h) h :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (hr _ _ _) (fun _ _ => hpos _ _)
      (ha.trans_le ht)
  unfold catLow
  linarith

/-- Above the root, the SU length along the lineages of the balanced tree grows with the
height. -/
theorem cons_balK_mono {x₀ y₀ la lb lc ld : ℝ} {r : RateField}
    (hr : RateIntegrable (balanced x₀ y₀ la lb lc ld) r) (hpos : ∀ D h, 0 ≤ r D h) (s t : ℝ)
    (hst : s ≤ t) : balK x₀ y₀ la lb lc ld r s ≤ balK x₀ y₀ la lb lc ld r t := by
  have h := integral_eq_balPrim hr univ s t
  have : 0 ≤ ∫ h in s..t, r ((balanced x₀ y₀ la lb lc ld).branchAt univ h) h :=
    intervalIntegral.integral_nonneg hst fun u _ => hpos _ _
  unfold balK
  linarith

/-- With positive rates, the SU length of a lineage from a height below the root to a height above
it is positive. -/
theorem cons_balK_gt {x₀ y₀ la lb lc ld : ℝ} {r : RateField}
    (hr : RateIntegrable (balanced x₀ y₀ la lb lc ld) r) (hpos : ∀ D h, 0 < r D h)
    (C : Finset (Fin 4)) {a : ℝ} (ha : a < x₀) (t : ℝ) (ht : x₀ ≤ t) :
    balLow x₀ y₀ la lb lc ld r C a < balK x₀ y₀ la lb lc ld r t := by
  rw [← balPrim_upper (C := C) ht]
  have h := integral_eq_balPrim hr C a t
  have : 0 < ∫ h in a..t, r ((balanced x₀ y₀ la lb lc ld).branchAt C h) h :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (hr _ _ _) (fun _ _ => hpos _ _)
      (ha.trans_le ht)
  unfold balLow
  linarith

/-! ### The event of deep coalescence on the explicit gene trees -/

open HTree

/-- The clusters of a well-timed term form a rooted binary tree on its taxa. -/
theorem cons_isBinaryClusterTree_clusters {h : Fin 4 → ℝ} {T : HTree} (hT : T.WellTimed h) :
    IsBinaryClusterTree univ T.leafs T.clusters := by
  induction T with
  | leaf x => exact IsBinaryClusterTree.leaf x
  | node l r t ihl ihr =>
    obtain ⟨hl, hr, hd, -, -⟩ := hT
    exact IsBinaryClusterTree.node (mem_univ _) (mem_univ _) hd (ihl hl) (ihr hr)

/-- The gene tree of a four-taxon species tree is a rooted binary tree on the four taxa, almost
surely (when the waiting times are positive). -/
theorem cons_isBinaryHierarchy_geneTree {S : QuartetSpeciesTree} (hS : S.IsValid) {ω : Sources}
    (hω : PosClocks ω) : IsBinaryHierarchy (S.geneTree ω).tree.clusters := by
  rw [S.geneTree_eq_term ω, HTree.clusters_toTimed]
  have h := cons_isBinaryClusterTree_clusters (S.term_wellTimed hS hω)
  rw [S.term_leafs ω] at h
  exact isBinaryHierarchy_iff_card_childClusters.2 ⟨h.isHierarchy, h.binary⟩

section Caterpillar

variable {f y₀ la lb lc ld : ℝ} {a b c d e g : ℝ} (i j : Fin 3) (k : Fin 6)

local macro "cons_cat_eval" : tactic => `(tactic|
  (simp +decide [catHTree, rootThree, mergeThree, rootFour, mergeFour, catLeafHeight, *] <;>
    case_close))

/-- On the explicit gene tree of the caterpillar, `a` and `b` coalesce below `q` exactly when
their waiting time in `p–q` is shorter than `f`. -/
theorem cons_cat_shallow_iff (hy : 0 ≤ y₀) (hc : 0 < c) (he : 0 < e) (hg : 0 < g) :
    ({0, 1} ∈ (catHTree f y₀ a b c d e g i j k).clusters ∧
        (catHTree f y₀ a b c d e g i j k).mrca (catLeafHeight f y₀ la lb lc ld) {0, 1} < f) ↔
      a < f := by
  cat_cases => cons_cat_eval

end Caterpillar

section Balanced

variable {x₀ y₀ la lb lc ld : ℝ} {a b d e g : ℝ} (j : Fin 3) (k : Fin 6)

local macro "cons_bal_eval" : tactic => `(tactic|
  (simp +decide [balHTree, rootThree, mergeThree, rootFour, mergeFour, balLeafHeight,
    Finset.forall_mem_insert, *] <;>
    first | case_close | (constructorm* _ ∧ _ <;> linarith)))

/-- On the explicit gene tree of the balanced tree, every node is at or above the root of the
species tree exactly when neither `a, b` nor `c, d` coalesce below it. -/
theorem cons_bal_deep_iff (hd : 0 < d) (he : 0 < e) (hg : 0 < g) :
    (∀ C ∈ (balHTree x₀ y₀ a b d e g j k).clusters, 2 ≤ C.card →
        x₀ ≤ (balHTree x₀ y₀ a b d e g j k).mrca (balLeafHeight x₀ y₀ la lb lc ld) C) ↔
      (¬ a < x₀ ∧ ¬ b < y₀) := by
  bal_cases => cons_bal_eval

/-- On the explicit gene tree of the balanced tree, when `a, b` or `c, d` coalesce below the root,
one of `{a, b}`, `{c, d}` is a cluster. -/
theorem cons_bal_shallow (hab : a < x₀ ∨ b < y₀) :
    {0, 1} ∈ (balHTree x₀ y₀ a b d e g j k).clusters ∨
      {2, 3} ∈ (balHTree x₀ y₀ a b d e g j k).clusters := by
  unfold balHTree
  split_ifs with h1 h2 h2
  · simp
  · fin_cases j <;> simp +decide [rootThree, mergeThree]
  · fin_cases j <;> simp +decide [rootThree, mergeThree]
  · exact absurd hab (by simp [h1, h2])

end Balanced

/-- **Shallow coalescence on the caterpillar**: almost surely (positive waiting times), `a` and `b`
coalesce below the height `f` exactly when their waiting time in `p–q` is shorter than `f`. -/
theorem cons_cat_shallow_iff_geneTree {f y₀ la lb lc ld : ℝ}
    (hS : (caterpillar f y₀ la lb lc ld).IsValid) {ω : Sources} (hω : PosClocks ω) :
    ({0, 1} ∈ ((caterpillar f y₀ la lb lc ld).geneTree ω).tree.clusters ∧
        ((caterpillar f y₀ la lb lc ld).geneTree ω).height {0, 1} < f) ↔ ω.clock 0 0 < f := by
  have hT := (caterpillar f y₀ la lb lc ld).term_wellTimed hS hω
  have hG := (caterpillar f y₀ la lb lc ld).geneTree_eq_term ω
  obtain ⟨-, -, h3, -, h5, h6⟩ := hω
  have key := cons_cat_shallow_iff (f := f) (y₀ := y₀) (la := la) (lb := lb) (lc := lc)
    (ld := ld) (a := ω.clock 0 0) (b := ω.clock 1 0) (c := ω.clock 1 1) (d := ω.clock 2 0)
    (e := ω.clock 2 1) (g := ω.clock 2 2) (ω.pick3 1) (ω.pick3 2) (ω.pick4 2) hS.2.1 h3 h5 h6
  refine Iff.trans ?_ key
  rw [hG, HTree.clusters_toTimed]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, (hT.height_eq_mrca h1) ▸ h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, (hT.height_eq_mrca h1).symm ▸ h2⟩

/-- **Deep coalescence on the balanced tree**: almost surely, every node of the gene tree is at or
above the root of the species tree exactly when neither `a, b` nor `c, d` coalesce below it. -/
theorem cons_bal_deep_iff_geneTree {x₀ y₀ la lb lc ld : ℝ}
    (hS : (balanced x₀ y₀ la lb lc ld).IsValid) {ω : Sources} (hω : PosClocks ω) :
    (∀ C ∈ ((balanced x₀ y₀ la lb lc ld).geneTree ω).tree.clusters, 2 ≤ C.card →
        x₀ ≤ ((balanced x₀ y₀ la lb lc ld).geneTree ω).height C) ↔
      (¬ ω.clock 0 0 < x₀ ∧ ¬ ω.clock 1 0 < y₀) := by
  have hT := (balanced x₀ y₀ la lb lc ld).term_wellTimed hS hω
  have hG := (balanced x₀ y₀ la lb lc ld).geneTree_eq_term ω
  obtain ⟨-, -, -, h4, h5, h6⟩ := hω
  have key := cons_bal_deep_iff (x₀ := x₀) (y₀ := y₀) (la := la) (lb := lb) (lc := lc)
    (ld := ld) (a := ω.clock 0 0) (b := ω.clock 1 0) (d := ω.clock 2 0) (e := ω.clock 2 1)
    (g := ω.clock 2 2) (ω.pick3 2) (ω.pick4 2) h4 h5 h6
  refine Iff.trans ?_ key
  rw [hG, HTree.clusters_toTimed]
  refine forall₂_congr fun C hC => ?_
  rw [hT.height_eq_mrca hC]
  rfl

/-- On the balanced tree, when `a, b` or `c, d` coalesce below the root, the gene tree has the
topology `ab|cd`. -/
theorem cons_bal_shallow_geneTree {x₀ y₀ la lb lc ld : ℝ} (ω : Sources)
    (hD : ω.clock 0 0 < x₀ ∨ ω.clock 1 0 < y₀) :
    {0, 1} ∈ ((balanced x₀ y₀ la lb lc ld).geneTree ω).tree.clusters ∨
      {2, 3} ∈ ((balanced x₀ y₀ la lb lc ld).geneTree ω).tree.clusters := by
  rw [(balanced x₀ y₀ la lb lc ld).geneTree_eq_term ω, HTree.clusters_toTimed]
  exact cons_bal_shallow (x₀ := x₀) (y₀ := y₀) (a := ω.clock 0 0) (b := ω.clock 1 0)
    (d := ω.clock 2 0) (e := ω.clock 2 1) (g := ω.clock 2 2) (ω.pick3 2) (ω.pick4 2) hD

end Caster
