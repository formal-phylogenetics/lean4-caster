module

public import Caster.Consistency

/-!
# The weights of CASTER-pair read on whole columns

Zhang, Nielsen, Mirarab (2025), supplementary "Site pairing and model heterogeneity" (p. S11-S12):
CASTER-pair weights a pair of sites with the LM1 weights when both sites have four distinct letters
over all the species, and with the sum of the LM1, LM2 and LM3 weights otherwise; for large
alignments (`n ≥ 20`) it first groups the sites by their number of distinct letters and pairs
neighbouring sites of a group. Both rules read the whole columns, not only the letters of the four
species of a quartet, so their weights are not the weights of a `PairScheme`.

* `numLetters m`: the number of distinct letters of the column `m`.
* `summedWeight π`: `LM1 + LM2 + LM3`.
* `nodropWeight π m`: the weights of a pair of columns `m` without grouping: LM1 when both columns
  have four distinct letters, the summed weights otherwise.
* `groupedWeight π m`: the weights of a pair of columns when sites are paired within the groups of
  equal numbers of letters: the pair counts only when its two columns have the same number of
  letters, with LM1 when that number is four and the summed weights otherwise.
* `columnScore W s k g T`: CASTER's score (Eq. 1) of the tree `T` after the first `k` genes of the
  data `g`, each gene weighting the quartet trees with `W` of its frequencies on its pair of
  columns.
-/

@[expose] public noncomputable section

open Finset Phylogenetics Phylogenetics.Nucleotide Wastral

namespace Caster

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The number of distinct letters of a column. -/
def numLetters (m : X → Nucleotide) : ℕ := (univ.image m).card

/-- The summed weights `LM1 + LM2 + LM3` of a pair of sites (supplementary p. S11). -/
def summedWeight (π : Nucleotide → ℝ) (xa xb xc xd : Nucleotide × Nucleotide) : ℝ :=
  lm1Weight π xa xb xc xd + lm2Weight π xa xb xc xd + lm3Weight π xa xb xc xd

/-- **The weights of CASTER-pair without grouping** (supplementary p. S11): on the pair of columns
`m` (the first and the second site of each species), the LM1 weights when both columns have four
distinct letters, the summed weights otherwise. -/
def nodropWeight (π : Nucleotide → ℝ) (m : X → Nucleotide × Nucleotide) :
    Nucleotide × Nucleotide → Nucleotide × Nucleotide → Nucleotide × Nucleotide →
      Nucleotide × Nucleotide → ℝ :=
  if numLetters (fun x => (m x).1) = 4 ∧ numLetters (fun x => (m x).2) = 4 then lm1Weight π
  else summedWeight π

/-- **The weights of CASTER-pair with grouping** (supplementary p. S11, for `n ≥ 20`): sites are
paired within the groups of equal numbers of distinct letters, so a pair of columns counts only
when both have the same number of letters; it then gets the LM1 weights when that number is four
and the summed weights otherwise. -/
def groupedWeight (π : Nucleotide → ℝ) (m : X → Nucleotide × Nucleotide) :
    Nucleotide × Nucleotide → Nucleotide × Nucleotide → Nucleotide × Nucleotide →
      Nucleotide × Nucleotide → ℝ :=
  if numLetters (fun x => (m x).1) = numLetters (fun x => (m x).2) then
    (if numLetters (fun x => (m x).1) = 4 then lm1Weight π else summedWeight π)
  else fun _ _ _ _ => 0

/-- **CASTER's score with weights read on whole columns** (Eq. 1): the sum, over the first `k`
genes of the data `g` and over the quartet trees of `T`, of the weights `W π m` of the frequencies
`π` of the gene on its pair of columns `m`. -/
def columnScore {Ω' : Type*}
    (W : (Nucleotide → ℝ) → (X → Nucleotide × Nucleotide) → Nucleotide × Nucleotide →
      Nucleotide × Nucleotide → Nucleotide × Nucleotide → Nucleotide × Nucleotide → ℝ)
    (s : Ω' → PairScheme) (k : ℕ) (g : ℕ → (MSCSources X × Ω') × (X → Nucleotide × Nucleotide))
    (T : Finset (Finset X)) : ℝ :=
  ∑ i ∈ range k, quartetSupport (fun q => quartetWeight (W (s (g i).1.2).π (g i).2) q (g i).2) T

end Caster
