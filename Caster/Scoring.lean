module

public import Caster.Weights
public import Phylogenetics.Tree.AstralDP
import Mathlib.Data.Nat.Choose.Cast

/-!
# Tripartition scoring (supplementary eq. S5-S10)

Zhang, Nielsen, Mirarab (2025), supplementary "Tripartition scoring". For a tripartition
`(P₁|P₂|P₃)` and a column `m` of the alignment, `W(P₁; P₂, P₃)` sums the weights of the quartet
trees `ad|bc` with `a, d ∈ P₁`, `b ∈ P₂`, `c ∈ P₃` (eq. S5), and `W(P₁|P₂|P₃)` adds the three
choices of the part holding the cherry and sums over the columns (eq. S6). Over the tripartitions of the internal
nodes of a tree, every quartet tree is counted twice (eq. S7). The sums are computed from the
numbers of species of each part with each letter (eq. S8-S10).

* `sideWeight w m P₁ P₂ P₃` (eq. S5), `tripWeight w M P₁ P₂ P₃` (eq. S6).
* `tripWeight_eq_tripartitionWeight`: `tripWeight` is the tripartition weight of
  lean4-phylogenetics (`Phylogenetics.tripartitionWeight`) for the summed quartet weights.
* `eq_S7` (`supp:S7`): twice the score of the unrooted tree of a rooted binary tree is the sum of
  `tripWeight` over its internal nodes other than the root.
* `count P m x`: the number of species of `P` with the letter `x` in the column `m` (the counters
  `Σ_j[i, x]` of eq. S8).
* `eq_S8` (`supp:S8`), `eq_S9` (`supp:S9`), `eq_S10` (`supp:S10`): the closed forms of
  `W(P₁; P₂, P₃)` for JC69, F84 and LM1 from the counters; `eq_S10_lm23`: the same for LM2 and LM3.
-/

@[expose] public noncomputable section

open Finset Phylogenetics Phylogenetics.Nucleotide
open scoped Classical

namespace Caster

variable {X : Type*} [Fintype X] [DecidableEq X] {α : Type*}

/-- **Eq. S5**: `W(P₁; P₂, P₃)`, the total weight on the column `m` of the quartet trees `ad|bc`
with `{a, d} ⊆ P₁` (unordered), `b ∈ P₂` and `c ∈ P₃`. -/
def sideWeight (w : α → α → α → α → ℝ) (m : X → α) (P₁ P₂ P₃ : Finset X) : ℝ :=
  ∑ ad ∈ P₁.powersetCard 2, ∑ b ∈ P₂, ∑ c ∈ P₃,
    (1 / 2) * ∑ a ∈ ad, ∑ d ∈ ad.erase a, w (m a) (m d) (m b) (m c)

/-- **Eq. S6**: `W(P₁|P₂|P₃)`, summed over the columns of the alignment `M`, column `j` with its
weights `w j`. -/
def tripWeight {ι : Type*} [Fintype ι] (w : ι → α → α → α → α → ℝ) (M : ι → X → α)
    (P₁ P₂ P₃ : Finset X) : ℝ :=
  ∑ j, (sideWeight (w j) (M j) P₁ P₂ P₃ + sideWeight (w j) (M j) P₂ P₃ P₁ +
    sideWeight (w j) (M j) P₃ P₁ P₂)

/-! ### The quartet trees around a tripartition -/

omit [Fintype X] in
/-- Two pairs are equal exactly when their elements agree in some order. -/
private theorem scoring_pair_eq_pair {x y u v : X} :
    ({x, y} : Finset X) = {u, v} ↔ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  rw [← Finset.coe_inj, Finset.coe_pair, Finset.coe_pair, Set.pair_eq_pair_iff]

/-- The quartet tree `ad|bc` with the cherry `ad` (two taxa) and the cherry `{b, c}`, for `b ≠ c`
outside `ad`. -/
private def scoring_mk (ad : Finset X) (b c : X) (h : ad.card = 2 ∧ b ∉ ad ∧ c ∉ ad ∧ b ≠ c) :
    QuartetTree X :=
  ⟨{ad, {b, c}}, by
    obtain ⟨h2, hb, hc, hbc⟩ := h
    have hne : ad ≠ {b, c} := fun h' => hb (by rw [h']; exact mem_insert_self b {c})
    have hd : Disjoint ad {b, c} := by
      rw [disjoint_insert_right, disjoint_singleton_right]; exact ⟨hb, hc⟩
    refine ⟨card_pair hne, ?_, ?_⟩
    · intro B hB
      rcases mem_insert.1 hB with hB | hB
      · rw [hB]; exact h2
      · rw [mem_singleton.1 hB, card_pair hbc]
    · intro B hB C hC hBC
      rcases mem_insert.1 hB with hB | hB <;> rcases mem_insert.1 hC with hC | hC
      · exact absurd (hB.trans hC.symm) hBC
      · rw [hB, mem_singleton.1 hC]; exact hd
      · rw [mem_singleton.1 hB, hC]; exact hd.symm
      · exact absurd ((mem_singleton.1 hB).trans (mem_singleton.1 hC).symm) hBC⟩

omit [Fintype X] in
private theorem scoring_mk_taxa (ad : Finset X) (b c : X)
    (h : ad.card = 2 ∧ b ∉ ad ∧ c ∉ ad ∧ b ≠ c) : (scoring_mk ad b c h).taxa = ad ∪ {b, c} := by
  simp [scoring_mk, QuartetTree.taxa]

/-- **The bridge for one choice of the part holding the cherry**: for a symmetric weight and
pairwise disjoint parts, `W(P₁; P₂, P₃)` is the total weight of the quartet trees with a cherry
`{b, c}`, `b ∈ P₂`, `c ∈ P₃`, and the other cherry in `P₁`. Each such tree is `ad|bc` for exactly
one pair `ad ⊆ P₁` and `b, c`, and the two orders of `ad` have the same weight. -/
private theorem scoring_sideWeight_eq_sum {w : α → α → α → α → ℝ} (hw : IsQuartetSymmetric w)
    (m : X → α) {P₁ P₂ P₃ : Finset X} (h₁₂ : Disjoint P₁ P₂) (h₁₃ : Disjoint P₁ P₃)
    (h₂₃ : Disjoint P₂ P₃) :
    sideWeight w m P₁ P₂ P₃ = ∑ s, if IsSplitBy P₂ P₃ P₁ s then quartetWeight w s m else 0 := by
  have hcond : ∀ x ∈ P₁.powersetCard 2 ×ˢ (P₂ ×ˢ P₃),
      x.1.card = 2 ∧ x.2.1 ∉ x.1 ∧ x.2.2 ∉ x.1 ∧ x.2.1 ≠ x.2.2 := by
    intro x hx
    simp only [mem_product, mem_powersetCard] at hx
    obtain ⟨⟨hsub, hcard⟩, hb, hc⟩ := hx
    exact ⟨hcard, fun h => disjoint_left.1 h₁₂ (hsub h) hb,
      fun h => disjoint_left.1 h₁₃ (hsub h) hc, fun h => disjoint_left.1 h₂₃ hb (h ▸ hc)⟩
  rw [← Finset.sum_filter]
  unfold sideWeight
  rw [show (∑ ad ∈ P₁.powersetCard 2, ∑ b ∈ P₂, ∑ c ∈ P₃,
      (1 / 2 : ℝ) * ∑ a ∈ ad, ∑ d ∈ ad.erase a, w (m a) (m d) (m b) (m c)) =
      ∑ x ∈ P₁.powersetCard 2 ×ˢ (P₂ ×ˢ P₃),
        (1 / 2 : ℝ) * ∑ a ∈ x.1, ∑ d ∈ x.1.erase a, w (m a) (m d) (m x.2.1) (m x.2.2) by
    simp only [Finset.sum_product]]
  refine Finset.sum_bij (fun x hx => scoring_mk x.1 x.2.1 x.2.2 (hcond x hx)) ?_ ?_ ?_ ?_
  · rintro ⟨ad, b, c⟩ hx
    simp only [mem_product, mem_powersetCard] at hx
    obtain ⟨⟨hsub, -⟩, hb, hc⟩ := hx
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨b, hb, c, hc, by simp [scoring_mk], ?_⟩
    rw [scoring_mk_taxa, union_sdiff_right]
    exact sdiff_subset.trans hsub
  · rintro ⟨ad, b, c⟩ hx ⟨ad', b', c'⟩ hx' h
    have hv : ({ad, {b, c}} : Finset (Finset X)) = {ad', {b', c'}} := congrArg Subtype.val h
    simp only [mem_product, mem_powersetCard] at hx hx'
    obtain ⟨⟨hsub, -⟩, hb, hc⟩ := hx
    obtain ⟨⟨hsub', -⟩, hb', hc'⟩ := hx'
    have had : ad = ad' := by
      have : ad ∈ ({ad', {b', c'}} : Finset (Finset X)) := hv ▸ mem_insert_self _ _
      rcases mem_insert.1 this with h1 | h1
      · exact h1
      · exact absurd (hsub ((mem_singleton.1 h1) ▸ mem_insert_self b' {c'}))
          (disjoint_right.1 h₁₂ hb')
    have hbc : ({b, c} : Finset X) ∈ ({ad', {b', c'}} : Finset (Finset X)) :=
      hv ▸ mem_insert_of_mem (mem_singleton_self _)
    rcases mem_insert.1 hbc with h1 | h1
    · exact absurd (hsub' (h1 ▸ mem_insert_self b {c})) (disjoint_right.1 h₁₂ hb)
    · rcases scoring_pair_eq_pair.1 (mem_singleton.1 h1) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [had]
      · exact absurd hc' (disjoint_left.1 h₂₃ hb)
  · intro s hs
    simp only [mem_filter, mem_univ, true_and] at hs
    obtain ⟨b, hb, c, hc, hbc, hsub⟩ := hs
    have hcard : (s.taxa \ {b, c}).card = 2 := s.card_of_mem (s.sdiff_mem hbc)
    refine ⟨(s.taxa \ {b, c}, b, c), ?_, ?_⟩
    · simp only [mem_product, mem_powersetCard]
      exact ⟨⟨hsub, hcard⟩, hb, hc⟩
    · apply Subtype.ext
      change ({s.taxa \ {b, c}, {b, c}} : Finset (Finset X)) = s.val
      rw [s.eq_pair_of_mem hbc, pair_comm]
  · rintro ⟨ad, b, c⟩ hx
    obtain ⟨h2, hbad, hcad, hbc⟩ := hcond _ hx
    simp only at h2 hbad hcad hbc ⊢
    obtain ⟨a, d, had, rfl⟩ := card_eq_two.1 h2
    have hnd : [a, d, b, c].Nodup := by
      simp only [mem_insert, mem_singleton, not_or] at hbad hcad
      simp [had, hbc, Ne.symm hbad.1, Ne.symm hbad.2, Ne.symm hcad.1, Ne.symm hcad.2]
    rw [quartetWeight_eq hw (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _)) hnd,
      sum_pair had]
    have hda : ({a, d} : Finset X).erase d = {a} := by
      rw [pair_comm, erase_insert (by simpa using had.symm)]
    rw [erase_insert (by simpa using had), hda, sum_singleton, sum_singleton,
      ← hw.1 (m a) (m d) (m b) (m c)]
    ring

omit [Fintype X] in
/-- The taxa of a quartet tree split by `(A, B, C)`: one in `A`, one in `B`, two in `C`. -/
private theorem scoring_isSplitBy_card {A B C : Finset X} {s : QuartetTree X}
    (h : IsSplitBy A B C s) : 1 ≤ #(s.taxa ∩ A) ∧ 1 ≤ #(s.taxa ∩ B) ∧ 2 ≤ #(s.taxa ∩ C) := by
  obtain ⟨a, ha, b, hb, hab, hsub⟩ := h
  have hst := s.subset_taxa hab
  refine ⟨card_pos.2 ⟨a, mem_inter.2 ⟨hst (by simp), ha⟩⟩,
    card_pos.2 ⟨b, mem_inter.2 ⟨hst (by simp), hb⟩⟩, ?_⟩
  rw [← s.card_of_mem (s.sdiff_mem hab)]
  exact card_le_card (subset_inter sdiff_subset hsub)

omit [Fintype X] in
private theorem scoring_card_inter_le {A B C T : Finset X} (h₁₂ : Disjoint A B)
    (h₁₃ : Disjoint A C) (h₂₃ : Disjoint B C) : #(T ∩ A) + #(T ∩ B) + #(T ∩ C) ≤ #T := by
  rw [← card_union_of_disjoint (h₁₂.mono inter_subset_right inter_subset_right),
    ← card_union_of_disjoint (disjoint_union_left.2
      ⟨h₁₃.mono inter_subset_right inter_subset_right,
        h₂₃.mono inter_subset_right inter_subset_right⟩)]
  exact card_le_card (union_subset (union_subset inter_subset_left inter_subset_left)
    inter_subset_left)

/-- For pairwise disjoint parts, a quartet tree is associated to `(P₁|P₂|P₃)` in at most one way,
so `W(P₁|P₂|P₃)` is the sum of the weights of the three kinds of quartet trees. -/
private theorem scoring_tripartitionWeight_eq (f : QuartetTree X → ℝ) {P₁ P₂ P₃ : Finset X}
    (h₁₂ : Disjoint P₁ P₂) (h₁₃ : Disjoint P₁ P₃) (h₂₃ : Disjoint P₂ P₃) :
    tripartitionWeight f P₁ P₂ P₃ =
      (∑ s, if IsSplitBy P₁ P₂ P₃ s then f s else 0) +
        (∑ s, if IsSplitBy P₂ P₃ P₁ s then f s else 0) +
        ∑ s, if IsSplitBy P₃ P₁ P₂ s then f s else 0 := by
  unfold tripartitionWeight IsAnchoredAt
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  have hle := scoring_card_inter_le (T := s.taxa) h₁₂ h₁₃ h₂₃
  have hs := s.card_taxa
  have e12 : IsSplitBy P₁ P₂ P₃ s → ¬ IsSplitBy P₂ P₃ P₁ s := fun h h' => by
    have := scoring_isSplitBy_card h; have := scoring_isSplitBy_card h'; omega
  have e13 : IsSplitBy P₁ P₂ P₃ s → ¬ IsSplitBy P₃ P₁ P₂ s := fun h h' => by
    have := scoring_isSplitBy_card h; have := scoring_isSplitBy_card h'; omega
  have e23 : IsSplitBy P₂ P₃ P₁ s → ¬ IsSplitBy P₃ P₁ P₂ s := fun h h' => by
    have := scoring_isSplitBy_card h; have := scoring_isSplitBy_card h'; omega
  by_cases h1 : IsSplitBy P₁ P₂ P₃ s
  · simp [h1, e12 h1, e13 h1]
  · by_cases h2 : IsSplitBy P₂ P₃ P₁ s
    · simp [h1, h2, e23 h2]
    · simp [h1, h2]

private theorem scoring_sum_ite_sum {ι : Type*} [Fintype ι] (p : QuartetTree X → Prop)
    [DecidablePred p] (f : ι → QuartetTree X → ℝ) :
    ∑ s, (if p s then ∑ j, f j s else 0) = ∑ j, ∑ s, if p s then f j s else 0 := by
  rw [Finset.sum_comm]
  refine sum_congr rfl fun s _ => ?_
  split_ifs <;> simp

/-- For a symmetric weight and pairwise disjoint parts, `W(P₁|P₂|P₃)` is the tripartition weight of
lean4-phylogenetics for the quartet weights summed over the columns. -/
theorem tripWeight_eq_tripartitionWeight {ι : Type*} [Fintype ι] {w : ι → α → α → α → α → ℝ}
    (hw : ∀ j, IsQuartetSymmetric (w j)) (M : ι → X → α) {P₁ P₂ P₃ : Finset X}
    (h₁₂ : Disjoint P₁ P₂) (h₁₃ : Disjoint P₁ P₃) (h₂₃ : Disjoint P₂ P₃) :
    tripWeight w M P₁ P₂ P₃ =
      tripartitionWeight (fun s => ∑ j, quartetWeight (w j) s (M j)) P₁ P₂ P₃ := by
  have e : ∀ j, sideWeight (w j) (M j) P₁ P₂ P₃ + sideWeight (w j) (M j) P₂ P₃ P₁ +
      sideWeight (w j) (M j) P₃ P₁ P₂ =
        (∑ s, if IsSplitBy P₁ P₂ P₃ s then quartetWeight (w j) s (M j) else 0) +
        (∑ s, if IsSplitBy P₂ P₃ P₁ s then quartetWeight (w j) s (M j) else 0) +
        ∑ s, if IsSplitBy P₃ P₁ P₂ s then quartetWeight (w j) s (M j) else 0 := fun j => by
    rw [scoring_sideWeight_eq_sum (hw j) _ h₁₂ h₁₃ h₂₃,
      scoring_sideWeight_eq_sum (hw j) _ h₂₃ h₁₂.symm h₁₃.symm,
      scoring_sideWeight_eq_sum (hw j) _ h₁₃.symm h₂₃.symm h₁₂]
    ring
  unfold tripWeight
  simp only [e, Finset.sum_add_distrib]
  rw [scoring_tripartitionWeight_eq _ h₁₂ h₁₃ h₂₃, scoring_sum_ite_sum, scoring_sum_ite_sum,
    scoring_sum_ite_sum]

/-- **Eq. S7** (`supp:S7`): "counting all quartets constrained to elements of `P(S*)` covers `T(S*)`
exactly twice". For a rooted binary tree `H` with children `l U`, `r U` at each cluster `U` with at
least two taxa, twice CASTER's score of its unrooted tree is the sum of `W(l U|r U|Uᶜ)` over its
internal nodes other than the root (for any binary rooting; rooted at a leaf, as in Algorithm 1,
they are the internal nodes of the unrooted tree). -/
theorem eq_S7 {ι : Type*} [Fintype ι] {w : ι → α → α → α → α → ℝ}
    (hw : ∀ j, IsQuartetSymmetric (w j)) (M : ι → X → α)
    {H : Finset (Finset X)} (hH : IsHierarchy H) {l r : Finset X → Finset X}
    (hlr : ∀ U ∈ H, 2 ≤ U.card → l U ≠ r U ∧ childClusters H U = {l U, r U}) :
    casterScore w M (unroot H) =
      (1 / 2) * ∑ U ∈ H.filter (fun U => 2 ≤ U.card ∧ U ≠ univ), tripWeight w M (l U) (r U) Uᶜ := by
  have hcs : casterScore w M (unroot H) =
      quartetSupport (fun s => ∑ j, quartetWeight (w j) s (M j)) (unroot H) := by
    unfold casterScore quartetSupport
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs <;> simp
  have h2 := two_mul_quartetSupport_eq_sum_tripartitionWeight hH
    (fun s => ∑ j, quartetWeight (w j) s (M j)) hlr
  calc casterScore w M (unroot H)
      = (1 / 2) * (2 * quartetSupport (fun s => ∑ j, quartetWeight (w j) s (M j)) (unroot H)) := by
        rw [hcs]; ring
    _ = _ := by
        rw [h2]
        congr 1
        refine Finset.sum_congr rfl fun U hU => ?_
        obtain ⟨hUH, hU2, -⟩ := mem_filter.1 hU
        obtain ⟨hne, hch⟩ := hlr U hUH hU2
        have hl : l U ∈ childClusters H U := by rw [hch]; exact mem_insert_self _ _
        have hr : r U ∈ childClusters H U := by
          rw [hch]; exact mem_insert_of_mem (mem_singleton_self _)
        have hlU : l U ⊆ U := (mem_childClusters.1 hl).2.1.subset
        have hrU : r U ⊆ U := (mem_childClusters.1 hr).2.1.subset
        exact (tripWeight_eq_tripartitionWeight hw M
          (hH.disjoint_of_mem_childClusters hl hr hne) (disjoint_compl_right_iff.2 hlU)
          (disjoint_compl_right_iff.2 hrU)).symm

/-- The counter `Σ_j[i, x]`: the number of species of `P` with the letter `x` in the column `m`. -/
def count (P : Finset X) (m : X → α) (x : α) : ℕ := #(P.filter (m · = x))

/-! ### Sums over the species as sums over the letters -/

omit [Fintype X] in
/-- The pairs `{a, d} ⊆ P`, each with its two orders, are the ordered pairs of distinct elements
of `P`. -/
private theorem scoring_sum_pairs {β : Type*} [AddCommMonoid β] (P : Finset X) (g : X → X → β) :
    ∑ ad ∈ P.powersetCard 2, ∑ a ∈ ad, ∑ d ∈ ad.erase a, g a d =
      ∑ a ∈ P, ∑ d ∈ P.erase a, g a d := by
  rw [Finset.sum_comm' (t' := P) (s' := fun a => (P.powersetCard 2).filter (a ∈ ·))]
  · refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.sum_comm' (t' := P.erase a) (s' := fun d => {{a, d}})]
    · exact Finset.sum_congr rfl fun d _ => Finset.sum_singleton _ _
    · intro ad d
      simp only [mem_filter, mem_powersetCard, mem_erase, mem_singleton]
      constructor
      · rintro ⟨⟨⟨hsub, hcard⟩, ha'⟩, hne, hd⟩
        refine ⟨(eq_of_subset_of_card_le ?_ ?_).symm, hne, hsub hd⟩
        · intro x hx
          rcases mem_insert.1 hx with hx | hx
          · rw [hx]; exact ha'
          · rw [mem_singleton.1 hx]; exact hd
        · rw [hcard, card_pair (Ne.symm hne)]
      · rintro ⟨rfl, hne, hd⟩
        refine ⟨⟨⟨?_, card_pair (Ne.symm hne)⟩, mem_insert_self _ _⟩, hne,
          mem_insert_of_mem (mem_singleton_self _)⟩
        intro x hx
        rcases mem_insert.1 hx with hx | hx
        · rw [hx]; exact ha
        · rw [mem_singleton.1 hx]; exact hd
  · intro ad a
    simp only [mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨⟨hsub, hcard⟩, ha⟩
      exact ⟨⟨⟨hsub, hcard⟩, ha⟩, hsub ha⟩
    · rintro ⟨h, -⟩
      exact h

omit [Fintype X] [DecidableEq X] in
/-- The counters regroup a sum over the species of `P` by their letters. -/
private theorem scoring_sum_count {β : Type*} (P : Finset X) (m : X → β) [Fintype β]
    (φ : β → ℝ) : ∑ a ∈ P, φ (m a) = ∑ z, (count P m z : ℝ) * φ z := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := m) (t := univ) (fun _ _ => mem_univ _)]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_congr rfl fun a ha => congrArg φ (mem_filter.1 ha).2, Finset.sum_const,
    nsmul_eq_mul]
  rfl

omit [Fintype X] in
/-- **`W(P₁; P₂, P₃)` from the counters**: with `nⱼ z` the number of species of `Pⱼ` with the
letter `z`, `W(P₁; P₂, P₃) = 1/2 Σ_{u, v} n₂ u n₃ v (Σ_{x, y} n₁ x n₁ y w(x, y, u, v)
- Σ_x n₁ x w(x, x, u, v))`: the ordered pairs `a ≠ d` of `P₁` are all the pairs minus the
diagonal. -/
private theorem scoring_sideWeight_letters {β : Type*} [Fintype β] (w : β → β → β → β → ℝ)
    (m : X → β) (P₁ P₂ P₃ : Finset X) :
    sideWeight w m P₁ P₂ P₃ = (1 / 2) * ∑ u, (count P₂ m u : ℝ) * ∑ v, (count P₃ m v : ℝ) *
      ((∑ x, (count P₁ m x : ℝ) * ∑ y, (count P₁ m y : ℝ) * w x y u v) -
        ∑ x, (count P₁ m x : ℝ) * w x x u v) := by
  calc sideWeight w m P₁ P₂ P₃
      = (1 / 2) * ∑ b ∈ P₂, ∑ c ∈ P₃, ∑ ad ∈ P₁.powersetCard 2, ∑ a ∈ ad, ∑ d ∈ ad.erase a,
          w (m a) (m d) (m b) (m c) := by
        unfold sideWeight
        simp only [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = (1 / 2) * ∑ b ∈ P₂, ∑ c ∈ P₃, ((∑ a ∈ P₁, ∑ d ∈ P₁, w (m a) (m d) (m b) (m c)) -
          ∑ a ∈ P₁, w (m a) (m a) (m b) (m c)) := by
        congr 1
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
        rw [scoring_sum_pairs, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun a ha => Finset.sum_erase_eq_sub ha
    _ = _ := by
        congr 1
        refine (scoring_sum_count P₂ m (fun u => ∑ c ∈ P₃, ((∑ a ∈ P₁, ∑ d ∈ P₁,
          w (m a) (m d) u (m c)) - ∑ a ∈ P₁, w (m a) (m a) u (m c)))).trans ?_
        refine Finset.sum_congr rfl fun u _ => ?_
        congr 1
        refine (scoring_sum_count P₃ m (fun v => ((∑ a ∈ P₁, ∑ d ∈ P₁, w (m a) (m d) u v) -
          ∑ a ∈ P₁, w (m a) (m a) u v))).trans ?_
        refine Finset.sum_congr rfl fun v _ => ?_
        congr 1
        congr 1
        · refine (scoring_sum_count P₁ m (fun x => ∑ d ∈ P₁, w x (m d) u v)).trans ?_
          refine Finset.sum_congr rfl fun x _ => ?_
          congr 1
          exact scoring_sum_count P₁ m (fun y => w x y u v)
        · exact scoring_sum_count P₁ m (fun x => w x x u v)

/-- A sum over the four letters. -/
private theorem scoring_sum_nucleotide (F : Nucleotide → ℝ) : ∑ x, F x = F A + F G + F C + F T := by
  rw [show (univ : Finset Nucleotide) = {A, G, C, T} from rfl, sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_singleton]
  ring

omit [Fintype X] in
/-- **Eq. S8** (`supp:S8`): for JC69, from the counters `cⱼ = count Pⱼ m`,
`W(P₁; P₂, P₃) = Σ_X C(c₁ X, 2) Σ_{Y ≠ X} c₂ Y c₃ Y
  - 1/2 Σ_X C(c₁ X, 2) Σ_{Y ≠ X} Σ_{Z ∉ {X, Y}} c₂ Y c₃ Z
  - 1/2 Σ_X Σ_{{Y, Z} ⊆ Σ - {X}} c₁ Y c₁ Z c₂ X c₃ X`. -/
theorem eq_S8 (m : X → Nucleotide) (P₁ P₂ P₃ : Finset X) :
    sideWeight jcWeight m P₁ P₂ P₃ =
      (∑ x, ((count P₁ m x).choose 2 : ℝ) *
          ∑ y ∈ univ.erase x, (count P₂ m y : ℝ) * count P₃ m y) -
        (1 / 2) * (∑ x, ((count P₁ m x).choose 2 : ℝ) *
          ∑ y ∈ univ.erase x, ∑ z ∈ (univ.erase x).erase y, (count P₂ m y : ℝ) * count P₃ m z) -
        (1 / 2) * (∑ x, ∑ yz ∈ (univ.erase x).powersetCard 2,
          (∏ y ∈ yz, (count P₁ m y : ℝ)) * count P₂ m x * count P₃ m x) := by
  have pA : ∀ F : Finset Nucleotide → ℝ, ∑ yz ∈ ((univ : Finset Nucleotide).erase A).powersetCard 2,
      F yz = F {G, C} + F {G, T} + F {C, T} := fun F => by
    rw [show ((univ : Finset Nucleotide).erase A).powersetCard 2 = {{G, C}, {G, T}, {C, T}} by
      decide, sum_insert (by decide), sum_insert (by decide), sum_singleton, add_assoc]
  have pG : ∀ F : Finset Nucleotide → ℝ, ∑ yz ∈ ((univ : Finset Nucleotide).erase G).powersetCard 2,
      F yz = F {A, C} + F {A, T} + F {C, T} := fun F => by
    rw [show ((univ : Finset Nucleotide).erase G).powersetCard 2 = {{A, C}, {A, T}, {C, T}} by
      decide, sum_insert (by decide), sum_insert (by decide), sum_singleton, add_assoc]
  have pC : ∀ F : Finset Nucleotide → ℝ, ∑ yz ∈ ((univ : Finset Nucleotide).erase C).powersetCard 2,
      F yz = F {A, G} + F {A, T} + F {G, T} := fun F => by
    rw [show ((univ : Finset Nucleotide).erase C).powersetCard 2 = {{A, G}, {A, T}, {G, T}} by
      decide, sum_insert (by decide), sum_insert (by decide), sum_singleton, add_assoc]
  have pT : ∀ F : Finset Nucleotide → ℝ, ∑ yz ∈ ((univ : Finset Nucleotide).erase T).powersetCard 2,
      F yz = F {A, G} + F {A, C} + F {G, C} := fun F => by
    rw [show ((univ : Finset Nucleotide).erase T).powersetCard 2 = {{A, G}, {A, C}, {G, C}} by
      decide, sum_insert (by decide), sum_insert (by decide), sum_singleton, add_assoc]
  rw [scoring_sideWeight_letters]
  simp only [scoring_sum_nucleotide, Nat.cast_choose_two, pA, pG, pC, pT, Finset.sum_erase_eq_sub,
    Finset.erase_idem, Finset.mem_univ, Finset.mem_erase, ne_eq, reduceCtorEq, not_false_eq_true,
    and_self, and_true, Finset.prod_insert, Finset.mem_singleton, Finset.prod_singleton, jcWeight,
    not_true_eq_false, true_and, and_false, false_and, or_false, false_or, ↓reduceIte]
  ring

omit [Fintype X] in
/-- **Eq. S9** (`supp:S9`): for F84, `W(P₁; P₂, P₃)` is
`(2 π_A π_G (C(c₁A, 2) + C(c₁G, 2)) - (π_A² + π_G²) c₁A c₁G)
   × (2 π_C π_T (c₂C c₃C + c₂T c₃T) - (π_C² + π_T²)(c₂C c₃T + c₂T c₃C))`
plus the same with purines and pyrimidines exchanged. -/
theorem eq_S9 (π : Nucleotide → ℝ) (m : X → Nucleotide) (P₁ P₂ P₃ : Finset X) :
    let c := fun (P : Finset X) (x : Nucleotide) => (count P m x : ℝ)
    let ch := fun (P : Finset X) (x : Nucleotide) => ((count P m x).choose 2 : ℝ)
    sideWeight (f84Weight π) m P₁ P₂ P₃ =
      (2 * π A * π G * (ch P₁ A + ch P₁ G) - (π A ^ 2 + π G ^ 2) * c P₁ A * c P₁ G) *
          (2 * π C * π T * (c P₂ C * c P₃ C + c P₂ T * c P₃ T) -
            (π C ^ 2 + π T ^ 2) * (c P₂ C * c P₃ T + c P₂ T * c P₃ C)) +
        (2 * π C * π T * (ch P₁ C + ch P₁ T) - (π C ^ 2 + π T ^ 2) * c P₁ C * c P₁ T) *
          (2 * π A * π G * (c P₂ A * c P₃ A + c P₂ G * c P₃ G) -
            (π A ^ 2 + π G ^ 2) * (c P₂ A * c P₃ G + c P₂ G * c P₃ A)) := by
  intro c ch
  simp only [c, ch]
  rw [scoring_sideWeight_letters]
  simp only [f84Weight_eq_phi, scoring_sum_nucleotide, Nat.cast_choose_two, phiR, phiY, isR, isY,
    Nucleotide.IsPurine, reduceCtorEq, and_self, and_true, and_false, ↓reduceIte,
    Bool.true_eq_false, Bool.false_eq_true]
  ring

/-- The counters of eq. S10 for the classes `κ`: the number of species of `P` whose first site is in
the class `c₁` (when `c₁ = some _`) and whose second site is in the class `c₂`; `none` stands for
`N`, any letter (so that `RN = classCount κ P m (some true) none`, `NN = |P|`). -/
def classCount (κ : Nucleotide → Bool) (P : Finset X) (m : X → Nucleotide × Nucleotide)
    (c₁ c₂ : Option Bool) : ℕ :=
  #(P.filter fun v => (c₁.all fun c => κ (m v).1 = c) ∧ (c₂.all fun c => κ (m v).2 = c))

omit [Fintype X] [DecidableEq X] in
/-- The counters of eq. S10 from the numbers of species of each pair of classes. -/
private theorem scoring_classCount (κ : Nucleotide → Bool) (P : Finset X)
    (m : X → Nucleotide × Nucleotide) (c₁ c₂ : Option Bool) :
    (classCount κ P m c₁ c₂ : ℝ) = ∑ z : Bool × Bool,
      if (c₁.all fun c => z.1 = c) = true ∧ (c₂.all fun c => z.2 = c) = true then
        (count P (fun v => (κ (m v).1, κ (m v).2)) z : ℝ) else 0 := by
  unfold classCount
  rw [card_eq_sum_card_fiberwise (f := fun v => (κ (m v).1, κ (m v).2)) (t := univ)
    (fun _ _ => mem_univ _)]
  push_cast
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs with h
  · unfold count
    congr 2
    ext v
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨hv, -⟩, hz⟩
      exact ⟨hv, hz⟩
    · rintro ⟨hv, rfl⟩
      exact ⟨⟨hv, h⟩, rfl⟩
  · rw [Nat.cast_eq_zero, card_eq_zero, eq_empty_iff_forall_notMem]
    intro v hv
    simp only [mem_filter] at hv
    obtain ⟨⟨-, hp⟩, rfl⟩ := hv
    exact h hp

omit [Fintype X] [DecidableEq X] in
/-- The number of species of `P` from the numbers of species of each pair of classes. -/
private theorem scoring_card_eq_sum (κ : Nucleotide → Bool) (P : Finset X)
    (m : X → Nucleotide × Nucleotide) :
    (P.card : ℝ) = ∑ z : Bool × Bool, (count P (fun v => (κ (m v).1, κ (m v).2)) z : ℝ) := by
  rw [card_eq_sum_card_fiberwise (f := fun v => (κ (m v).1, κ (m v).2)) (t := univ)
    (fun _ _ => mem_univ _)]
  push_cast
  refine Finset.sum_congr rfl fun z _ => ?_
  unfold count
  congr 2
  ext v
  simp only [mem_filter]

omit [Fintype X] in
/-- **Eq. S10 for any two classes `κ`** and any `p`: the LM weights depend on the pairs of sites
only through the classes of their sites, and `W(P₁; P₂, P₃)` is the closed form of eq. S10 in the
counters of the classes. -/
private theorem scoring_eq_S10 (κ : Nucleotide → Bool) (p : ℝ) (m : X → Nucleotide × Nucleotide)
    (P₁ P₂ P₃ : Finset X) :
    let n := fun (P : Finset X) (c₁ c₂ : Option Bool) => (classCount κ P m c₁ c₂ : ℝ)
    sideWeight (lmWeight κ p) m P₁ P₂ P₃ =
      n P₁ (some true) none * n P₁ (some false) none *
          (n P₂ none (some true) * n P₃ none (some false) +
            n P₂ none (some false) * n P₃ none (some true)) +
        n P₁ none (some true) * n P₁ none (some false) *
          (n P₂ (some true) none * n P₃ (some false) none +
            n P₂ (some false) none * n P₃ (some true) none) -
        4 * p * n P₁ (some true) none * n P₁ (some false) none * n P₂ none none * n P₃ none none -
        4 * p * ((P₁.card.choose 2 : ℕ) : ℝ) *
          (n P₂ (some true) none * n P₃ (some false) none +
            n P₂ (some false) none * n P₃ (some true) none) := by
  intro n
  simp only [n]
  have hred : sideWeight (lmWeight κ p) m P₁ P₂ P₃ =
      sideWeight (lmWeight id p) (fun v => (κ (m v).1, κ (m v).2)) P₁ P₂ P₃ := rfl
  rw [hred, scoring_sideWeight_letters, Nat.cast_choose_two, scoring_card_eq_sum κ P₁ m]
  simp only [scoring_classCount, Fintype.sum_prod_type, Fintype.sum_bool, lmWeight, differFst,
    differSnd, id, Option.all_some, Option.all_none, decide_true, decide_false, ne_eq,
    Bool.true_eq_false, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, and_self,
    and_true, true_and, ↓reduceIte]
  ring

omit [Fintype X] in
/-- **Eq. S10** (`supp:S10`): for LM1 (`R`, `Y`), with `RN_j, YN_j, NR_j, NY_j, NN_j` the counters
of part `j`, `W(P₁; P₂, P₃)` is
`RN₁ YN₁ (NR₂ NY₃ + NY₂ NR₃) + NR₁ NY₁ (RN₂ YN₃ + YN₂ RN₃) - 4 π_R π_Y RN₁ YN₁ NN₂ NN₃
 - 4 π_R π_Y C(NN₁, 2) (RN₂ YN₃ + YN₂ RN₃)`. -/
theorem eq_S10 (π : Nucleotide → ℝ) (m : X → Nucleotide × Nucleotide) (P₁ P₂ P₃ : Finset X) :
    let n := fun (P : Finset X) (c₁ c₂ : Option Bool) => (classCount classRY P m c₁ c₂ : ℝ)
    let p := piR π * piY π
    sideWeight (lm1Weight π) m P₁ P₂ P₃ =
      n P₁ (some true) none * n P₁ (some false) none *
          (n P₂ none (some true) * n P₃ none (some false) +
            n P₂ none (some false) * n P₃ none (some true)) +
        n P₁ none (some true) * n P₁ none (some false) *
          (n P₂ (some true) none * n P₃ (some false) none +
            n P₂ (some false) none * n P₃ (some true) none) -
        4 * p * n P₁ (some true) none * n P₁ (some false) none * n P₂ none none * n P₃ none none -
        4 * p * ((P₁.card.choose 2 : ℕ) : ℝ) *
          (n P₂ (some true) none * n P₃ (some false) none +
            n P₂ (some false) none * n P₃ (some true) none) :=
  scoring_eq_S10 classRY _ m P₁ P₂ P₃

omit [Fintype X] in
/-- **Eq. S10 for LM2 and LM3** (`supp:S10`, "can be similarly computed"): the same formula with
the classes `W, S` and `M, K`. -/
theorem eq_S10_lm23 (π : Nucleotide → ℝ) (m : X → Nucleotide × Nucleotide)
    (P₁ P₂ P₃ : Finset X) :
    (let n := fun (P : Finset X) (c₁ c₂ : Option Bool) => (classCount classWS P m c₁ c₂ : ℝ)
     let p := (π A + π T) * (π C + π G)
     sideWeight (lm2Weight π) m P₁ P₂ P₃ =
      n P₁ (some true) none * n P₁ (some false) none *
          (n P₂ none (some true) * n P₃ none (some false) +
            n P₂ none (some false) * n P₃ none (some true)) +
        n P₁ none (some true) * n P₁ none (some false) *
          (n P₂ (some true) none * n P₃ (some false) none +
            n P₂ (some false) none * n P₃ (some true) none) -
        4 * p * n P₁ (some true) none * n P₁ (some false) none * n P₂ none none * n P₃ none none -
        4 * p * ((P₁.card.choose 2 : ℕ) : ℝ) *
          (n P₂ (some true) none * n P₃ (some false) none +
            n P₂ (some false) none * n P₃ (some true) none)) ∧
    (let n := fun (P : Finset X) (c₁ c₂ : Option Bool) => (classCount classMK P m c₁ c₂ : ℝ)
     let p := (π A + π C) * (π G + π T)
     sideWeight (lm3Weight π) m P₁ P₂ P₃ =
      n P₁ (some true) none * n P₁ (some false) none *
          (n P₂ none (some true) * n P₃ none (some false) +
            n P₂ none (some false) * n P₃ none (some true)) +
        n P₁ none (some true) * n P₁ none (some false) *
          (n P₂ (some true) none * n P₃ (some false) none +
            n P₂ (some false) none * n P₃ (some true) none) -
        4 * p * n P₁ (some true) none * n P₁ (some false) none * n P₂ none none * n P₃ none none -
        4 * p * ((P₁.card.choose 2 : ℕ) : ℝ) *
          (n P₂ (some true) none * n P₃ (some false) none +
            n P₂ (some false) none * n P₃ (some true) none)) :=
  ⟨scoring_eq_S10 classWS _ m P₁ P₂ P₃, scoring_eq_S10 classMK _ m P₁ P₂ P₃⟩

end Caster
