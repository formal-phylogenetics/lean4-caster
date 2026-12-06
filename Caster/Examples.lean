module

public import Caster.Weights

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

theorem fig1bTree_isBinaryTree : IsBinaryTree fig1bTree := by
  sorry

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
  sorry

/-- **Fig. 1B, caption** (`fig1b:ae-cd`, `fig1b:ae-bc`): the column gives `ae|cd` the weight `+1`
and `ae|bc` the weight `-1/2`. -/
theorem fig1b_caption :
    jcWeight (fig1bColumn 0) (fig1bColumn 4) (fig1bColumn 2) (fig1bColumn 3) = 1 ∧
      jcWeight (fig1bColumn 0) (fig1bColumn 4) (fig1bColumn 1) (fig1bColumn 2) = -1 / 2 := by
  simp only [fig1bColumn, jcWeight]
  norm_num

end Caster
