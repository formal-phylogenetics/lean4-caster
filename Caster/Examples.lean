module

public import Caster.Weights
import Phylogenetics.Tree.Splits

/-!
# The worked examples of Fig. 1

Zhang, Nielsen, Mirarab (2025), Fig. 1B and 1C.

* `fig1c` (`fig1c:example`): the seven-column alignment of Fig. 1C scores `+1/2` for `ab|cd`, `+1`
  for `ac|bd` and `-1/2` for `ad|bc` under the JC69 weights.
* `fig1b` (`fig1b:example`): the column `A, G, C, C, A, T, A` of Fig. 1B on the seven species
  `a, …, g` and the candidate topology of the figure: of its 35 quartet trees, 3 have weight `+1`,
  9 have weight `-1/2` and 23 have weight `0`, for a total of `-3/2`.
* `fig1b_ae_cd`, `fig1b_ae_bc` (`fig1b:ae-cd`, `fig1b:ae-bc`): the column supports `ae|cd` with
  weight `+1`, and gives `ae|bc` the weight `-1/2` ("1/2 unit evidence against putting `a` and `e`
  together versus `b` and `c`").
-/

@[expose] public noncomputable section

open Finset Phylogenetics Phylogenetics.Nucleotide
open scoped Classical

namespace Caster

/-! ### Fig. 1C -/

/-- The alignment of Fig. 1C: seven columns on the species `a, b, c, d = 0, 1, 2, 3`. -/
def fig1cAlignment : Fin 7 → Fin 4 → Nucleotide :=
  ![![A, A, C, C], ![G, G, A, T], ![C, C, T, C], ![A, T, A, T], ![A, C, G, T], ![T, T, T, T],
    ![A, C, C, T]]

/-- **Fig. 1C** (`fig1c:example`): the sums over the columns of the JC69 weights of `ab|cd`,
`ac|bd` and `ad|bc` are `1/2`, `1` and `-1/2`. -/
theorem fig1c :
    (∑ j, jcWeight (fig1cAlignment j 0) (fig1cAlignment j 1) (fig1cAlignment j 2)
        (fig1cAlignment j 3)) = 1 / 2 ∧
    (∑ j, toACBD jcWeight (fig1cAlignment j 0) (fig1cAlignment j 1) (fig1cAlignment j 2)
        (fig1cAlignment j 3)) = 1 ∧
    (∑ j, toADBC jcWeight (fig1cAlignment j 0) (fig1cAlignment j 1) (fig1cAlignment j 2)
        (fig1cAlignment j 3)) = -1 / 2 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, fig1cAlignment, toACBD, toADBC, jcWeight]
  norm_num

/-! ### Fig. 1B -/

/-- The candidate topology of Fig. 1B on the species `a, …, g = 0, …, 6`, by the sides of its
splits: `fg | abcde`, `afg | bcde`, `abfg | cde`, `abefg | cd`, and the pendant edges. -/
def fig1bTree : Finset (Finset (Fin 7)) :=
  (univ.image fun x => ({x} : Finset (Fin 7))) ∪ (univ.image fun x => ({x}ᶜ : Finset (Fin 7))) ∪
    {{5, 6}, {5, 6}ᶜ, {0, 5, 6}, {0, 5, 6}ᶜ, {0, 1, 5, 6}, {0, 1, 5, 6}ᶜ, {2, 3}, {2, 3}ᶜ}

/-- The highlighted column of Fig. 1B: `a: A, b: G, c: C, d: C, e: A, f: T, g: A`. -/
def fig1bColumn : Fin 7 → Nucleotide := ![A, G, C, C, A, T, A]

/-- A rooting of the candidate topology of Fig. 1B on its edge `afg | bcde`: the clusters
`abcdefg`, `afg`, `fg`, `bcde`, `cde`, `cd` and the leaves. -/
private def examples_fig1bRooted : Finset (Finset (Fin 7)) :=
  (univ.image fun x => ({x} : Finset (Fin 7))) ∪
    {univ, {0, 5, 6}, {5, 6}, {1, 2, 3, 4}, {2, 3, 4}, {2, 3}}

theorem fig1bTree_isBinaryTree : IsBinaryTree fig1bTree := by
  refine ⟨examples_fig1bRooted, ?_, ?_, ?_⟩
  · unfold IsHierarchy
    decide +kernel
  · decide +kernel
  · decide +kernel

/-! ### The weights of the quartet trees, computed from their letters -/

/-- The JC69 weight of a pattern with the letters `S₁` on one cherry and `S₂` on the other, as a
code: `1` for `+1` (one letter on each cherry, two different letters), `2` for `-1/2` (one letter on
one cherry and two others on the other cherry), `0` otherwise. -/
private def examples_code (S₁ S₂ : Finset Nucleotide) : ℕ :=
  if S₁.card = 1 ∧ S₂.card = 1 ∧ S₁ ≠ S₂ then 1
  else if Disjoint S₁ S₂ ∧ ((S₁.card = 1 ∧ S₂.card = 2) ∨ (S₁.card = 2 ∧ S₂.card = 1)) then 2
  else 0

/-- The weight of a code. -/
private def examples_val (k : ℕ) : ℝ := if k = 1 then 1 else if k = 2 then -1 / 2 else 0

/-- The case analysis of `jcWeight`, with codes for its values. -/
private def examples_jcCode (xa xb xc xd : Nucleotide) : ℕ :=
  if xa = xb ∧ xc = xd ∧ xa ≠ xc then 1
  else if (xa = xb ∧ xc ≠ xd ∧ xc ≠ xa ∧ xd ≠ xa) ∨ (xc = xd ∧ xa ≠ xb ∧ xa ≠ xc ∧ xb ≠ xc) then 2
  else 0

private theorem examples_jcCode_eq : ∀ xa xb xc xd : Nucleotide,
    examples_jcCode xa xb xc xd = examples_code {xa, xb} {xc, xd} := by
  decide +kernel

/-- The JC69 weight of a pattern depends only on the letters of each cherry. -/
private theorem examples_jcWeight_eq (xa xb xc xd : Nucleotide) :
    jcWeight xa xb xc xd = examples_val (examples_code {xa, xb} {xc, xd}) := by
  rw [← examples_jcCode_eq]
  unfold jcWeight examples_jcCode examples_val
  split_ifs <;> simp_all

/-- The weight of a quartet tree on a column, from one of its cherries `B`: the value of the code
of the letters of `B` and of the other cherry. -/
private theorem examples_quartetWeight {X : Type*} [Fintype X] [DecidableEq X]
    (col : X → Nucleotide) (s : QuartetTree X) {B : Finset X} (hB : B ∈ s.val) :
    quartetWeight jcWeight s col =
      examples_val (examples_code (B.image col) ((s.taxa \ B).image col)) := by
  have hC := s.sdiff_mem hB
  have hdisj : Disjoint B (s.taxa \ B) := disjoint_sdiff
  obtain ⟨a, b, hab, hBeq⟩ := card_eq_two.1 (s.card_of_mem hB)
  obtain ⟨c, d, hcd, hCeq⟩ := card_eq_two.1 (s.card_of_mem hC)
  rw [hCeq] at hC hdisj ⊢
  subst hBeq
  have ha := disjoint_left.1 hdisj (mem_insert_self a {b})
  have hb := disjoint_left.1 hdisj (mem_insert_of_mem (mem_singleton_self b))
  simp only [mem_insert, mem_singleton, not_or] at ha hb
  have hnd : [a, b, c, d].Nodup := by simp [hab, hcd, ha.1, ha.2, hb.1, hb.2]
  rw [quartetWeight_eq isQuartetSymmetric_jcWeight hB hC hnd, examples_jcWeight_eq]
  simp [Finset.image_insert, Finset.image_singleton]

private theorem examples_val_eq_one (k : ℕ) : examples_val k = 1 ↔ k = 1 := by
  unfold examples_val
  split_ifs <;> norm_num <;> omega

private theorem examples_val_eq_half (k : ℕ) : examples_val k = -1 / 2 ↔ k = 2 := by
  unfold examples_val
  split_ifs <;> norm_num <;> omega

private theorem examples_val_eq_zero (k : ℕ) : examples_val k = 0 ↔ k ≠ 1 ∧ k ≠ 2 := by
  unfold examples_val
  split_ifs <;> norm_num <;> omega

/-- **The displayed quartet trees, by their sets of taxa.** The candidate topology displays one
quartet tree on each four-element set `q`, with a cherry `A ∩ q` for a split `A` of the tree meeting
`q` in two taxa; so the displayed quartet trees of weight `r` are counted by the sets `q` with such
a split whose cherry has a code of weight `r`. -/
private theorem examples_card (r : ℝ) :
    #(univ.filter fun s : QuartetTree (Fin 7) =>
        Displays fig1bTree s ∧ quartetWeight jcWeight s fig1bColumn = r) =
      #(((univ : Finset (Fin 7)).powersetCard 4).filter fun q => ∃ A ∈ fig1bTree,
        (A ∩ q).card = 2 ∧ examples_val (examples_code ((A ∩ q).image fig1bColumn)
          ((q \ (A ∩ q)).image fig1bColumn)) = r) := by
  obtain ⟨H, hH, hHT, -⟩ := fig1bTree_isBinaryTree
  have hT : IsUnrootedTree fig1bTree := ⟨H, hH, hHT⟩
  refine Finset.card_bij (fun s _ => s.taxa) ?_ ?_ ?_
  · intro s hs
    simp only [mem_filter, mem_univ, true_and] at hs
    obtain ⟨⟨A, hA, hAs⟩, hr⟩ := hs
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
    refine ⟨s.card_taxa, A, hA, s.card_of_mem hAs, ?_⟩
    rw [← examples_quartetWeight fig1bColumn s hAs]
    exact hr
  · intro s hs s' hs' h
    simp only [mem_filter, mem_univ, true_and] at hs hs'
    exact hT.displays_unique hs.1 hs'.1 h
  · intro q hq
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and] at hq
    obtain ⟨hq4, A, hA, h2, hr⟩ := hq
    refine ⟨quartetOfCherry q (A ∩ q) hq4 inter_subset_right h2, ?_,
      quartetOfCherry_taxa _ _ _ _ _⟩
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨displays_quartetOfCherry hA hq4 h2, ?_⟩
    rw [examples_quartetWeight fig1bColumn _ (B := A ∩ q) (by simp), quartetOfCherry_taxa]
    exact hr

/-- The counts of Fig. 1B over the four-element sets, by evaluation. -/
private theorem examples_count_one :
    #(((univ : Finset (Fin 7)).powersetCard 4).filter fun q => ∃ A ∈ fig1bTree,
      (A ∩ q).card = 2 ∧ examples_code ((A ∩ q).image fig1bColumn)
        ((q \ (A ∩ q)).image fig1bColumn) = 1) = 3 := by
  decide +kernel

private theorem examples_count_half :
    #(((univ : Finset (Fin 7)).powersetCard 4).filter fun q => ∃ A ∈ fig1bTree,
      (A ∩ q).card = 2 ∧ examples_code ((A ∩ q).image fig1bColumn)
        ((q \ (A ∩ q)).image fig1bColumn) = 2) = 9 := by
  decide +kernel

private theorem examples_count_zero :
    #(((univ : Finset (Fin 7)).powersetCard 4).filter fun q => ∃ A ∈ fig1bTree,
      (A ∩ q).card = 2 ∧ (examples_code ((A ∩ q).image fig1bColumn)
        ((q \ (A ∩ q)).image fig1bColumn) ≠ 1 ∧ examples_code ((A ∩ q).image fig1bColumn)
        ((q \ (A ∩ q)).image fig1bColumn) ≠ 2)) = 23 := by
  decide +kernel

/-- **Fig. 1B** (`fig1b:example`): of the quartet trees of the candidate topology, 3 have weight
`+1`, 9 have weight `-1/2` and 23 have weight `0` on the highlighted column; their total is
`-3/2`. -/
theorem fig1b :
    #(univ.filter fun s : QuartetTree (Fin 7) =>
        Displays fig1bTree s ∧ quartetWeight jcWeight s fig1bColumn = 1) = 3 ∧
    #(univ.filter fun s : QuartetTree (Fin 7) =>
        Displays fig1bTree s ∧ quartetWeight jcWeight s fig1bColumn = -1 / 2) = 9 ∧
    #(univ.filter fun s : QuartetTree (Fin 7) =>
        Displays fig1bTree s ∧ quartetWeight jcWeight s fig1bColumn = 0) = 23 ∧
    quartetSupport (fun s => quartetWeight jcWeight s fig1bColumn) fig1bTree = -3 / 2 := by
  have h1 : #(univ.filter fun s : QuartetTree (Fin 7) =>
      Displays fig1bTree s ∧ quartetWeight jcWeight s fig1bColumn = 1) = 3 := by
    rw [examples_card, ← examples_count_one]
    congr 1
    exact Finset.filter_congr fun q _ => by simp only [examples_val_eq_one]
  have h2 : #(univ.filter fun s : QuartetTree (Fin 7) =>
      Displays fig1bTree s ∧ quartetWeight jcWeight s fig1bColumn = -1 / 2) = 9 := by
    rw [examples_card, ← examples_count_half]
    congr 1
    exact Finset.filter_congr fun q _ => by simp only [examples_val_eq_half]
  have h3 : #(univ.filter fun s : QuartetTree (Fin 7) =>
      Displays fig1bTree s ∧ quartetWeight jcWeight s fig1bColumn = 0) = 23 := by
    rw [examples_card, ← examples_count_zero]
    congr 1
    exact Finset.filter_congr fun q _ => by simp only [examples_val_eq_zero]
  refine ⟨h1, h2, h3, ?_⟩
  -- every quartet tree has weight `1`, `-1/2` or `0`
  have hval : ∀ s : QuartetTree (Fin 7), quartetWeight jcWeight s fig1bColumn = 1 ∨
      quartetWeight jcWeight s fig1bColumn = -1 / 2 ∨ quartetWeight jcWeight s fig1bColumn = 0 := by
    intro s
    obtain ⟨B, C, hs, -⟩ := s.exists_eq_pair
    rw [examples_quartetWeight fig1bColumn s (B := B) (by rw [hs]; exact mem_insert_self _ _)]
    unfold examples_val
    split_ifs <;> simp
  unfold quartetSupport
  calc (∑ s : QuartetTree (Fin 7), if Displays fig1bTree s then
        quartetWeight jcWeight s fig1bColumn else 0)
      = ∑ s : QuartetTree (Fin 7),
          ((if Displays fig1bTree s ∧ quartetWeight jcWeight s fig1bColumn = 1 then 1 else 0) +
          (if Displays fig1bTree s ∧ quartetWeight jcWeight s fig1bColumn = -1 / 2 then -1 / 2
            else 0)) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        by_cases hD : Displays fig1bTree s
        · rcases hval s with h | h | h <;> simp [hD, h] <;> norm_num
        · simp [hD]
    _ = -3 / 2 := by
        rw [sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const, h1, h2]
        norm_num

/-- **Fig. 1B, caption** (`fig1b:ae-cd`, `fig1b:ae-bc`): the column gives `ae|cd` the weight `+1`
and `ae|bc` the weight `-1/2`. -/
theorem fig1b_caption :
    jcWeight (fig1bColumn 0) (fig1bColumn 4) (fig1bColumn 2) (fig1bColumn 3) = 1 ∧
      jcWeight (fig1bColumn 0) (fig1bColumn 4) (fig1bColumn 1) (fig1bColumn 2) = -1 / 2 := by
  simp only [fig1bColumn, jcWeight]
  norm_num

end Caster
