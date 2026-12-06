module

public import Caster.Defs
public import Caster.Weights

/-! # The Challenge's definitions agree with those of the library

The Challenge states its theorems with the definitions of `Caster.Defs`, which import only Mathlib,
in the namespace `CasterChallenge`; the library states them with its own. This module proves that
the two agree, so that the Solution can apply the library's theorems to the Challenge's statements.

* **Nucleotides.** `nucEquiv` sends each base of the Challenge to the base of the library with the
  same name; it preserves purines. `toLibMatrix` reindexes a matrix along it, and commutes with the
  matrix exponential.
* **Models and weights.** The rate matrices and the weights of the Challenge are those of the
  library, read through `nucEquiv`.
-/

@[expose] public noncomputable section

open Finset

namespace Caster.Bridge

/-- The bases of the Challenge are those of the library. -/
def nucEquiv : CasterChallenge.Nucleotide ≃ Phylogenetics.Nucleotide where
  toFun
    | .A => .A
    | .G => .G
    | .C => .C
    | .T => .T
  invFun
    | .A => .A
    | .G => .G
    | .C => .C
    | .T => .T
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

theorem isPurine_nucEquiv (x : CasterChallenge.Nucleotide) :
    (nucEquiv x).IsPurine = x.IsPurine := by
  cases x <;> rfl

/-- Frequencies of the Challenge, read in the library. -/
def toLibFreq (π : CasterChallenge.Nucleotide → ℝ) : Phylogenetics.Nucleotide → ℝ :=
  π ∘ nucEquiv.symm

/-- A matrix of the Challenge, reindexed for the library. -/
def toLibMatrix (M : Matrix CasterChallenge.Nucleotide CasterChallenge.Nucleotide ℝ) :
    Matrix Phylogenetics.Nucleotide Phylogenetics.Nucleotide ℝ :=
  Matrix.reindex nucEquiv nucEquiv M

theorem toLibMatrix_apply (M : Matrix CasterChallenge.Nucleotide CasterChallenge.Nucleotide ℝ)
    (x y : CasterChallenge.Nucleotide) : toLibMatrix M (nucEquiv x) (nucEquiv y) = M x y := by
  simp [toLibMatrix]

/-- Equality of matrices on the library's bases, checked at the images of the Challenge's. -/
theorem matrix_ext_nucEquiv {M N : Matrix Phylogenetics.Nucleotide Phylogenetics.Nucleotide ℝ}
    (h : ∀ x y : CasterChallenge.Nucleotide, M (nucEquiv x) (nucEquiv y) = N (nucEquiv x) (nucEquiv y)) :
    M = N := by
  ext x y
  simpa using h (nucEquiv.symm x) (nucEquiv.symm y)

theorem jc69Rate_eq : toLibMatrix CasterChallenge.jc69Rate = Phylogenetics.jc69Rate := by
  refine matrix_ext_nucEquiv fun x y => ?_
  rw [toLibMatrix_apply]
  cases x <;> cases y <;> rfl

theorem f84Rate_eq (π : CasterChallenge.Nucleotide → ℝ) (κ : ℝ) :
    toLibMatrix (CasterChallenge.f84Rate π κ) = Phylogenetics.f84Rate (toLibFreq π) κ := by
  sorry

theorem lm1Rate_eq (π : CasterChallenge.Nucleotide → ℝ) (α β γ δ : ℝ) :
    toLibMatrix (CasterChallenge.lm1Rate π α β γ δ) = Caster.lm1Rate (toLibFreq π) α β γ δ := by
  sorry

theorem lm2Rate_eq (π : CasterChallenge.Nucleotide → ℝ) (α β γ δ : ℝ) :
    toLibMatrix (CasterChallenge.lm2Rate π α β γ δ) = Caster.lm2Rate (toLibFreq π) α β γ δ := by
  sorry

theorem lm3Rate_eq (π : CasterChallenge.Nucleotide → ℝ) (α β γ δ : ℝ) :
    toLibMatrix (CasterChallenge.lm3Rate π α β γ δ) = Caster.lm3Rate (toLibFreq π) α β γ δ := by
  sorry

/-- Reindexing commutes with the matrix exponential. -/
theorem toLibMatrix_exp (M : Matrix CasterChallenge.Nucleotide CasterChallenge.Nucleotide ℝ)
    (ℓ : ℝ) : toLibMatrix (NormedSpace.exp (ℓ • M)) = NormedSpace.exp (ℓ • toLibMatrix M) := by
  sorry

theorem jcWeight_eq (xa xb xc xd : CasterChallenge.Nucleotide) :
    CasterChallenge.jcWeight xa xb xc xd =
      Caster.jcWeight (nucEquiv xa) (nucEquiv xb) (nucEquiv xc) (nucEquiv xd) := by
  simp only [CasterChallenge.jcWeight, Caster.jcWeight, nucEquiv.injective.eq_iff, ne_eq]

theorem f84Weight_eq (π : CasterChallenge.Nucleotide → ℝ) (xa xb xc xd : CasterChallenge.Nucleotide) :
    CasterChallenge.f84Weight π xa xb xc xd =
      Caster.f84Weight (toLibFreq π) (nucEquiv xa) (nucEquiv xb) (nucEquiv xc) (nucEquiv xd) := by
  sorry

theorem f84PrintedWeight_eq (π : CasterChallenge.Nucleotide → ℝ)
    (xa xb xc xd : CasterChallenge.Nucleotide) :
    CasterChallenge.f84PrintedWeight π xa xb xc xd =
      Caster.f84PrintedWeight (toLibFreq π) (nucEquiv xa) (nucEquiv xb) (nucEquiv xc)
        (nucEquiv xd) := by
  sorry

end Caster.Bridge
