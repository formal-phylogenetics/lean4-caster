module

public import Caster.Weights
public import Phylogenetics.Tree.AstralDP
public import Wastral.Algorithm.NaivePlacement
public import Phylogenetics.Hierarchy.Counts
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.StrongLaw
public import Mathlib.Probability.Independence.InfinitePi
public import Astral.Approach.Theorem2

/-!
# CASTER's search: the facts on trees and scores that it uses

General facts behind `Caster.Search`: the score of a tree as the quartet score of the weights
summed over the columns, the tripartitions that `WeightRecursion` records (their parts are
disjoint and there are fewer than `5 |L_S|` of them), a rooted binary tree on all species but `a`
joined to `a` at the root, the rooting of a binary tree at a leaf, the quartet trees on four given
species, the measurability and the bounds that Theorem 1 (`Caster.consistent_of_quartetGaps`)
needs, the measurability of its event, the intersection of finitely many events of probability
tending to one, and a binary tree restricted to a set of species.
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory Filter Topology Phylogenetics Wastral
open scoped Classical

namespace Caster

variable {X : Type*} [Fintype X] [DecidableEq X] {α : Type*}

/-! ### Scores -/

/-- The quartet score is additive in the weights. -/
theorem search_sum_quartetSupport {ι : Type*} [Fintype ι] (f : ι → QuartetTree X → ℝ)
    (T : Finset (Finset X)) :
    ∑ j, quartetSupport (f j) T = quartetSupport (fun s => ∑ j, f j s) T := by
  unfold quartetSupport
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  split_ifs <;> simp

omit [Fintype X] in
/-- Restricting the weights to the quartet trees on `L` commutes with summing them. -/
theorem search_restrictWeight_sum {ι : Type*} [Fintype ι] (f : ι → QuartetTree X → ℝ)
    (L : Finset X) :
    (fun s => ∑ j, restrictWeight L (f j) s) = restrictWeight L (fun s => ∑ j, f j s) := by
  funext s
  unfold restrictWeight
  split_ifs <;> simp

/-- The weights restricted to all the species are the weights. -/
theorem search_restrictWeight_univ (w : QuartetTree X → ℝ) : restrictWeight univ w = w := by
  funext s
  simp [restrictWeight]

/-- CASTER's score is the quartet score of the weights summed over the columns. -/
theorem search_casterScore_eq {ι : Type*} [Fintype ι] (w : ι → α → α → α → α → ℝ)
    (M : ι → X → α) (T : Finset (Finset X)) :
    casterScore w M T = quartetSupport (fun s => ∑ j, quartetWeight (w j) s (M j)) T :=
  search_sum_quartetSupport _ T

/-! ### The tripartitions of a placement -/

/-- The parts of a tripartition that `WeightRecursion` records for placing `a` on a rooted binary
tree on `L_S` are pairwise disjoint subsets of `L_S ∪ {a}`. -/
theorem search_placeEntries_disjoint {R : Finset (Finset X)} {LS : Finset X}
    (hR : IsBinaryClusterTree univ LS R) {a : X} (ha : a ∉ LS) {t : Tripartition X}
    (ht : t ∈ placeEntries R LS {a}) :
    Disjoint t.1 t.2.1 ∧ Disjoint t.1 t.2.2 ∧ Disjoint t.2.1 t.2.2 ∧
      t.1 ∪ t.2.1 ∪ t.2.2 ⊆ LS ∪ {a} := by
  obtain ⟨w, hw, c, hc, rfl⟩ := mem_placeEntries_iff.1 ht
  have hsub := (nodeCalls_subset hR hw hc).2.2
  have hwL := hR.subset w hw
  have haw : a ∉ w := fun h => ha (hwL h)
  have hsd : ∀ {B : Finset X}, B ⊆ w → Disjoint B (LS \ w) := fun h =>
    Disjoint.mono_left h disjoint_sdiff
  have hsda : ∀ {B : Finset X}, B ⊆ w → Disjoint B ({a} ∪ (LS \ w)) := fun h =>
    disjoint_union_right.2 ⟨disjoint_singleton_right.2 fun h' => haw (h h'), hsd h⟩
  have haLw : Disjoint ({a} : Finset X) (LS \ w) :=
    disjoint_singleton_left.2 fun h => ha (mem_sdiff.1 h).1
  by_cases h : HasChildPair R w
  · obtain ⟨hu, hv, huv, hw'⟩ := isChildPair_union hR hw (childPair_spec h)
    have huw : (childPair R w).1 ⊆ w := subset_union_left.trans hw'.le
    have hvw : (childPair R w).2 ⊆ w := subset_union_right.trans hw'.le
    have hau : Disjoint ({a} : Finset X) (childPair R w).1 :=
      disjoint_singleton_left.2 fun h => haw (huw h)
    have hav : Disjoint ({a} : Finset X) (childPair R w).2 :=
      disjoint_singleton_left.2 fun h => haw (hvw h)
    rw [nodeCalls_of_hasChildPair h] at hc
    simp only [mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact ⟨disjoint_union_right.2 ⟨hau.symm, huv⟩, hsd huw,
        disjoint_union_left.2 ⟨haLw, hsd hvw⟩, hsub⟩
    · exact ⟨disjoint_union_left.2 ⟨hav, huv⟩, disjoint_union_left.2 ⟨haLw, hsd huw⟩,
        hsd hvw, hsub⟩
    · exact ⟨huv, hsda huw, hsda hvw, hsub⟩
    · exact ⟨disjoint_singleton_right.2 haw, hsd subset_rfl, haLw, hsub⟩
  · rw [nodeCalls_of_not_hasChildPair h, mem_singleton] at hc
    subst hc
    exact ⟨disjoint_singleton_right.2 haw, hsd subset_rfl, haLw, hsub⟩

omit [Fintype X] in
/-- The number of tripartitions that `WeightRecursion` records on a rooted binary tree on `C`,
four at each internal node and one at each leaf, is `5 |C| - 4`. -/
theorem search_sum_card_entries {𝒞 R : Finset (Finset X)} {C : Finset X}
    (h : IsBinaryClusterTree 𝒞 C R) :
    ∑ w ∈ R, (if 2 ≤ w.card then 4 else 1) + 4 = 5 * C.card := by
  induction h with
  | leaf x => simp
  | @node A B RA RB _ _ hAB hRA hRB ihA ihB =>
    have hAne := hRA.nonempty A hRA.self_mem
    have hBne := hRB.nonempty B hRB.self_mem
    have hdisj : Disjoint RA RB := disjoint_left.2 fun U hUA hUB => by
      obtain ⟨x, hx⟩ := hRA.nonempty U hUA
      exact disjoint_left.1 hAB (hRA.subset U hUA hx) (hRB.subset U hUB hx)
    have hnot : A ∪ B ∉ RA ∪ RB := by
      intro hm
      rcases mem_union.1 hm with hm | hm
      · obtain ⟨y, hy⟩ := hBne
        exact disjoint_left.1 hAB (hRA.subset _ hm (mem_union_right _ hy)) hy
      · obtain ⟨y, hy⟩ := hAne
        exact disjoint_left.1 hAB hy (hRB.subset _ hm (mem_union_left _ hy))
    have h2 : 2 ≤ (A ∪ B).card := by
      rw [card_union_of_disjoint hAB]
      have := card_pos.2 hAne
      have := card_pos.2 hBne
      omega
    rw [sum_insert hnot, sum_union hdisj, ite_eq_left h2, card_union_of_disjoint hAB]
    omega

/-- **The number of tripartitions of a placement**: at most `5 |L_S|`. -/
theorem search_card_placeEntries_le {R : Finset (Finset X)} {LS : Finset X}
    (hR : IsBinaryClusterTree univ LS R) (I : Finset X) :
    (placeEntries R LS I).card ≤ 5 * LS.card := by
  have hle : ∀ w ∈ R, (if HasChildPair R w then
      ({((childPair R w).1, I ∪ (childPair R w).2, LS \ w),
        (I ∪ (childPair R w).1, (childPair R w).2, LS \ w),
        ((childPair R w).1, (childPair R w).2, I ∪ (LS \ w)),
        (w, I, LS \ w)} : Finset (Tripartition X))
      else {(w, I, LS \ w)}).card ≤ if 2 ≤ w.card then 4 else 1 := by
    intro w hw
    by_cases h : HasChildPair R w
    · obtain ⟨hu, hv, huv, hw'⟩ := isChildPair_union hR hw (childPair_spec h)
      have h2 : 2 ≤ w.card := by
        rw [← hw', card_union_of_disjoint huv]
        have := card_pos.2 (hR.nonempty _ hu)
        have := card_pos.2 (hR.nonempty _ hv)
        omega
      rw [ite_eq_left h, ite_eq_left h2]
      exact card_le_four
    · rw [ite_eq_right h, card_singleton]
      split_ifs <;> omega
  calc (placeEntries R LS I).card
      ≤ ∑ w ∈ R, (if HasChildPair R w then
          ({((childPair R w).1, I ∪ (childPair R w).2, LS \ w),
            (I ∪ (childPair R w).1, (childPair R w).2, LS \ w),
            ((childPair R w).1, (childPair R w).2, I ∪ (LS \ w)),
            (w, I, LS \ w)} : Finset (Tripartition X))
          else {(w, I, LS \ w)}).card := card_biUnion_le
    _ ≤ ∑ w ∈ R, (if 2 ≤ w.card then 4 else 1) := sum_le_sum hle
    _ ≤ 5 * LS.card := by
      have := search_sum_card_entries hR
      omega

/-! ### Rooting at a leaf -/

/-- A rooted binary tree on all the species but `a`, joined to `a` at a new root, is a rooted
binary tree on all the species. -/
theorem search_isBinaryClusterTree_join {a : X} {O : Finset (Finset X)}
    (hO : IsBinaryClusterTree univ (univ.erase a) O) :
    IsBinaryClusterTree univ univ (insert univ (insert {a} O)) := by
  have h := IsBinaryClusterTree.node (mem_univ (univ.erase a)) (mem_univ {a})
    (disjoint_singleton_right.2 (notMem_erase a univ)) hO (.leaf a)
  have e : univ.erase a ∪ {a} = univ := by
    rw [union_comm, ← insert_eq, insert_erase (mem_univ a)]
  rw [e, union_comm, ← insert_eq] at h
  exact h

/-- **The anchor identity for a tree rooted at a leaf**: twice the quartet score of the unrooted
tree of a rooted binary tree `O` on all the species but `a`, joined to `a`, is the sum of the
weights of the nodes of `O`. -/
theorem search_two_mul_quartetSupport_join (c : QuartetTree X → ℝ) {a : X}
    {O : Finset (Finset X)} (hO : IsBinaryClusterTree univ (univ.erase a) O) :
    2 * quartetSupport c (unroot (insert univ (insert {a} O))) = treeWeight c O := by
  rw [(search_isBinaryClusterTree_join hO).two_mul_quartetSupport c]
  have h := IsBinaryClusterTree.treeWeight_node c hO (.leaf a)
    (disjoint_singleton_right.2 (notMem_erase a univ)) (𝒞 := univ)
  have e : univ.erase a ∪ {a} = univ := by
    rw [union_comm, ← insert_eq, insert_erase (mem_univ a)]
  rw [e, union_comm O, ← insert_eq, compl_univ, tripartitionWeight_empty,
    IsBinaryClusterTree.treeWeight_leaf] at h
  rw [h, add_zero, add_zero]

/-- **A binary tree rooted at a leaf `a`** (on at least two species): the sides of its splits that
avoid `a` form a rooted binary tree `O` on the other species, and the tree is the unrooted tree of
`O` joined to `a`. -/
theorem search_exists_rootedAt {T : Finset (Finset X)} (hT : IsBinaryTree T)
    (hX : 2 ≤ Fintype.card X) (a : X) :
    ∃ O, IsBinaryClusterTree univ (univ.erase a) O ∧ (∀ U ∈ O, U ∈ T) ∧
      T = unroot (insert univ (insert {a} O)) := by
  obtain ⟨H, hH, rfl, hbin⟩ := hT
  have hbh : IsBinaryHierarchy H := isBinaryHierarchy_iff_card_childClusters.2 ⟨hH, hbin⟩
  have hau : ({a} : Finset X) ≠ univ := by
    intro h
    have := congrArg card h
    rw [card_singleton, card_univ] at this
    omega
  have ha : {a} ∈ unroot H := mem_unroot.2 (Or.inl ⟨hH.2.1 a, hau⟩)
  obtain ⟨hHa, hu⟩ := counts_reroot_spec hbh hX ha
  set Ha := counts_reroot (unroot H) {a} with hHa_def
  have hHa' := isBinaryHierarchy_iff_card_childClusters.1 hHa
  have hac : {a}ᶜ ∈ Ha := counts_mem_reroot.2 (Or.inr ⟨compl_mem_unroot.2 ha, Or.inr Subset.rfl⟩)
  have hO := IsBinaryClusterTree.filter_subset (𝒞 := univ) hHa'.1 hHa'.2
    (fun _ _ _ => mem_univ _) hac
  rw [compl_singleton] at hO
  refine ⟨_, hO, fun U hU => ?_, ?_⟩
  · obtain ⟨hU, hUa⟩ := mem_filter.1 hU
    rw [← hu]
    refine mem_unroot.2 (Or.inl ⟨hU, fun h => ?_⟩)
    rw [h] at hUa
    exact notMem_erase a univ (hUa (mem_univ a))
  · have he : insert univ (insert {a} (Ha.filter (· ⊆ univ.erase a))) = Ha := by
      ext C
      simp only [mem_insert, mem_filter]
      constructor
      · rintro (rfl | rfl | ⟨hC, -⟩)
        · exact hHa'.1.1
        · exact hHa'.1.2.1 a
        · exact hC
      · intro hC
        by_cases hCu : C = univ
        · exact Or.inl hCu
        by_cases haC : a ∈ C
        · right; left
          rcases hHa'.1.2.2.2 C hC _ hac with h | h | h
          · exact absurd (h haC) (by simp)
          · exfalso
            refine hCu (eq_univ_iff_forall.2 fun x => ?_)
            by_cases hx : x = a
            · rw [hx]; exact haC
            · exact h (by simpa using hx)
          · refine Subset.antisymm (fun x hx => ?_) (singleton_subset_iff.2 haC)
            by_contra hxa
            exact disjoint_left.1 h hx (by simpa using hxa)
        · right; right
          refine ⟨hC, fun x hx => mem_erase.2 ⟨fun e => haC (e ▸ hx), mem_univ x⟩⟩
    rw [he, hu]

/-! ### Quartet trees on four given species -/

omit [Fintype X] in
/-- The three quartet trees on four species are distinct. -/
theorem search_quartetTree_ne {a b c d : X} (h₁ : ({a, b, c, d} : Finset X).card = 4)
    (h₂ : ({a, c, b, d} : Finset X).card = 4) (h₃ : ({a, d, b, c} : Finset X).card = 4) :
    quartetTree a b c d h₁ ≠ quartetTree a c b d h₂ ∧
      quartetTree a b c d h₁ ≠ quartetTree a d b c h₃ ∧
      quartetTree a c b d h₂ ≠ quartetTree a d b c h₃ := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := ne_of_card_four h₁
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h1 : ({a, b} : Finset X) ∈ (quartetTree a c b d h₂).val := h ▸ (by simp)
    simp only [quartetTree_val, mem_insert, mem_singleton] at h1
    rcases h1 with h1 | h1
    · have : b ∈ ({a, c} : Finset X) := h1 ▸ (by simp)
      simp [Ne.symm hab, hbc] at this
    · have : a ∈ ({b, d} : Finset X) := h1 ▸ (by simp)
      simp [hab, had] at this
  · have h1 : ({a, b} : Finset X) ∈ (quartetTree a d b c h₃).val := h ▸ (by simp)
    simp only [quartetTree_val, mem_insert, mem_singleton] at h1
    rcases h1 with h1 | h1
    · have : b ∈ ({a, d} : Finset X) := h1 ▸ (by simp)
      simp [Ne.symm hab, hbd] at this
    · have : a ∈ ({b, c} : Finset X) := h1 ▸ (by simp)
      simp [hab, hac] at this
  · have h1 : ({a, c} : Finset X) ∈ (quartetTree a d b c h₃).val := h ▸ (by simp)
    simp only [quartetTree_val, mem_insert, mem_singleton] at h1
    rcases h1 with h1 | h1
    · have : c ∈ ({a, d} : Finset X) := h1 ▸ (by simp)
      simp [Ne.symm hac, hcd] at this
    · have : a ∈ ({b, c} : Finset X) := h1 ▸ (by simp)
      simp [hab, hac] at this

/-- The quartet trees on the species `a, b, c, d`: `ab|cd`, `ac|bd` and `ad|bc`. -/
theorem search_treesOn_eq {a b c d : X} (h₁ : ({a, b, c, d} : Finset X).card = 4)
    (h₂ : ({a, c, b, d} : Finset X).card = 4) (h₃ : ({a, d, b, c} : Finset X).card = 4) :
    treesOn ({a, b, c, d} : Finset X) =
      {quartetTree a b c d h₁, quartetTree a c b d h₂, quartetTree a d b c h₃} := by
  obtain ⟨h12, h13, h23⟩ := search_quartetTree_ne h₁ h₂ h₃
  have hsub : ({quartetTree a b c d h₁, quartetTree a c b d h₂, quartetTree a d b c h₃} :
      Finset (QuartetTree X)) ⊆ treesOn {a, b, c, d} := by
    intro r hr
    simp only [mem_insert, mem_singleton] at hr
    rw [mem_treesOn]
    rcases hr with rfl | rfl | rfl <;> rw [quartetTree_taxa] <;> ext x <;> simp <;> tauto
  have hcard : ({quartetTree a b c d h₁, quartetTree a c b d h₂, quartetTree a d b c h₃} :
      Finset (QuartetTree X)).card = 3 := by
    rw [card_insert_of_notMem (by simp [h12, h13]), card_pair h23]
  exact (eq_of_subset_of_card_le hsub (by rw [card_treesOn h₁, hcard])).symm

/-- What a tree contributes on the four species `a, b, c, d`: the weights of the quartet trees
on them that it displays. -/
theorem search_quartetPart_eq (w : QuartetTree X → ℝ) (T : Finset (Finset X)) {a b c d : X}
    (h₁ : ({a, b, c, d} : Finset X).card = 4) (h₂ : ({a, c, b, d} : Finset X).card = 4)
    (h₃ : ({a, d, b, c} : Finset X).card = 4) :
    quartetPart w T {a, b, c, d} =
      (if Displays T (quartetTree a b c d h₁) then w (quartetTree a b c d h₁) else 0) +
      (if Displays T (quartetTree a c b d h₂) then w (quartetTree a c b d h₂) else 0) +
      (if Displays T (quartetTree a d b c h₃) then w (quartetTree a d b c h₃) else 0) := by
  obtain ⟨h12, h13, h23⟩ := search_quartetTree_ne h₁ h₂ h₃
  rw [quartetPart, search_treesOn_eq h₁ h₂ h₃, sum_insert (by simp [h12, h13]),
    sum_pair h23, add_assoc]

/-- A family of clusters displays the quartet tree `ab|cd` exactly when some cluster separates
`a, b` from `c, d` (`Phylogenetics.geneTreeDisplays`). -/
theorem search_displays_quartetTree_iff {T : Finset (Finset X)} {a b c d : X}
    (h : ({a, b, c, d} : Finset X).card = 4) :
    Displays T (quartetTree a b c d h) ↔ geneTreeDisplays T a b c d = true :=
  displays_unroot_iff.symm.trans (displays_unroot_quartetTree_iff h)

/-! ### Weights and the law of large numbers -/

/-- A weight bounded by `B` gives quartet weights bounded by `|X|⁴ B`. -/
theorem search_abs_quartetWeight_le {w : α → α → α → α → ℝ} {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ xa xb xc xd, |w xa xb xc xd| ≤ B) (q : QuartetTree X) (m : X → α) :
    |quartetWeight w q m| ≤ Fintype.card (X × X × X × X) * B := by
  unfold quartetWeight
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
  have h1 : |∑ abcd : X × X × X × X, (if ({abcd.1, abcd.2.1} ∈ q.val ∧
      {abcd.2.2.1, abcd.2.2.2} ∈ q.val ∧ abcd.1 ≠ abcd.2.1 ∧ abcd.2.2.1 ≠ abcd.2.2.2 ∧
      ({abcd.1, abcd.2.1} : Finset X) ≠ {abcd.2.2.1, abcd.2.2.2})
      then w (m abcd.1) (m abcd.2.1) (m abcd.2.2.1) (m abcd.2.2.2) else 0)| ≤
      ∑ _abcd : X × X × X × X, B := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun abcd _ => ?_)
    split_ifs
    · exact hB _ _ _ _
    · simpa using hB0
  rw [sum_const, card_univ, nsmul_eq_mul] at h1
  have h2 : 0 ≤ (Fintype.card (X × X × X × X) : ℝ) * B := mul_nonneg (Nat.cast_nonneg _) hB0
  linarith

/-- The quartet weights of a unit of data `((z, ω), m)` depend measurably on it, when its weights
`w ω` depend measurably on its parameters `ω` and its pattern `m` takes values in a countable set
with measurable points. -/
theorem search_measurable_quartetWeight {Z Ω' β : Type*} [MeasurableSpace Z] [MeasurableSpace Ω']
    [MeasurableSpace β] [Countable β] [MeasurableSingletonClass β] {w : Ω' → β → β → β → β → ℝ}
    (hw : ∀ xa xb xc xd, Measurable fun ω => w ω xa xb xc xd) (q : QuartetTree X) :
    Measurable fun e : (Z × Ω') × (X → β) => quartetWeight (w e.1.2) q e.2 := by
  simp only [quartetWeight]
  refine Measurable.const_mul (Finset.measurable_sum _ fun abcd _ => ?_) _
  have h1 : Measurable fun p : Ω' × (β × β × β × β) => w p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 :=
    measurable_from_prod_countable_left fun y => hw y.1 y.2.1 y.2.2.1 y.2.2.2
  have h2 : Measurable fun e : (Z × Ω') × (X → β) =>
      (e.1.2, e.2 abcd.1, e.2 abcd.2.1, e.2 abcd.2.2.1, e.2 abcd.2.2.2) := by
    fun_prop
  exact Measurable.ite (MeasurableSet.const _) (h1.comp h2) measurable_const

/-- **The event of Theorem 1 on the species `L` is measurable** (the event of
`Caster.consistent_of_quartetGaps`): it is the intersection, over the finitely many families `R`
of clusters, of strict inequalities between finite sums of measurable functions of finitely many
coordinates. -/
theorem search_measurableSet_thm1Event {E : Type*} [MeasurableSpace E]
    {w : E → QuartetTree X → ℝ} (hw : ∀ q, Measurable fun e => w e q) (L : Finset X)
    (S : Finset (Finset X)) (k : ℕ) :
    MeasurableSet {g : ℕ → E | ∀ R, IsBinaryClusterTree univ L R →
      (∃ q : QuartetTree X, q.taxa ⊆ L ∧ (Displays R q ↔ ¬ Displays S q)) →
      ∑ i ∈ range k, quartetSupport (restrictWeight L (w (g i))) R <
        ∑ i ∈ range k, quartetSupport (restrictWeight L (w (g i))) S} := by
  have hm : ∀ T, Measurable fun g : ℕ → E =>
      ∑ i ∈ range k, quartetSupport (restrictWeight L (w (g i))) T := by
    intro T
    refine Finset.measurable_sum _ fun i _ => ?_
    unfold quartetSupport restrictWeight
    refine Finset.measurable_sum _ fun s _ => ?_
    by_cases hD : Displays T s <;> by_cases hL : s.taxa ⊆ L <;> simp only [hD, hL, ↓reduceIte]
    · exact (hw s).comp (measurable_pi_apply i)
    all_goals exact measurable_const
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun R => ?_
  by_cases h : IsBinaryClusterTree univ L R ∧
      ∃ q : QuartetTree X, q.taxa ⊆ L ∧ (Displays R q ↔ ¬ Displays S q)
  · simp only [h.1, h.2, forall_const]
    exact measurableSet_lt (hm R) (hm S)
  · convert MeasurableSet.univ using 1
    exact Set.eq_univ_of_forall fun g hR hq => absurd ⟨hR, hq⟩ h

/-- Finitely many measurable events whose probabilities tend to one have an intersection whose
probability tends to one: the probability of its complement is at most the sum of the
probabilities of the complements. -/
theorem search_tendsto_measure_biInter {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (s : Finset ι) {A : ι → ℕ → Set Ω}
    (hm : ∀ i ∈ s, ∀ k, MeasurableSet (A i k))
    (h : ∀ i ∈ s, Tendsto (fun k => P (A i k)) atTop (𝓝 1)) :
    Tendsto (fun k => P (⋂ i ∈ s, A i k)) atTop (𝓝 1) := by
  have hc : ∀ i ∈ s, Tendsto (fun k => P (A i k)ᶜ) atTop (𝓝 0) := by
    intro i hi
    have := ENNReal.Tendsto.sub tendsto_const_nhds (h i hi) (Or.inl ENNReal.one_ne_top)
    rw [tsub_self] at this
    exact this.congr fun k => (prob_compl_eq_one_sub (hm i hi k)).symm
  have hsum : Tendsto (fun k => ∑ i ∈ s, P (A i k)ᶜ) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum s hc
  have hu : Tendsto (fun k => P (⋃ i ∈ s, (A i k)ᶜ)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
      fun k => measure_biUnion_finset_le s _
  have hmI : ∀ k, MeasurableSet (⋂ i ∈ s, A i k) := fun k =>
    MeasurableSet.biInter s.countable_toSet fun i hi => hm i hi k
  have := ENNReal.Tendsto.sub tendsto_const_nhds hu (Or.inl ENNReal.one_ne_top)
  rw [tsub_zero] at this
  refine this.congr fun k => ?_
  rw [← Set.compl_iInter₂, ← prob_compl_eq_one_sub (hmI k).compl, compl_compl]

/-! ### A binary tree restricted to a set of species -/

/-- On every nonempty set `L` of species there is a rooted binary tree agreeing with the binary
tree `T` on `L`: `T` restricted to `L`, built by placing the species of `L` one by one
(`Wastral.exists_place_agrees`). -/
theorem search_exists_agrees {T : Finset (Finset X)} (hT : IsBinaryTree T) {L : Finset X}
    (hL : L.Nonempty) : ∃ S, IsBinaryClusterTree univ L S ∧ Agrees S L T := by
  refine Finset.Nonempty.cons_induction
    (motive := fun L _ => ∃ S, IsBinaryClusterTree univ L S ∧ Agrees S L T) (fun a => ?_)
    (fun a L ha _ ih => ?_) hL
  · refine ⟨{{a}}, .leaf a, fun s hs => absurd (card_le_card hs) ?_⟩
    rw [s.card_taxa, card_singleton]
    omega
  · obtain ⟨S, hS, hST⟩ := ih
    obtain ⟨U, hU, hag⟩ := exists_place_agrees hT hS ha hST
    rw [cons_eq_insert]
    exact ⟨_, isBinaryClusterTree_place_insert hS hU ha, hag⟩

end Caster
