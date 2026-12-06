module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed

/-!
# Exponentials of matrices: characterizations and transport

Facts about `NormedSpace.exp (t • Q)` for a real square matrix `Q`, the transition matrices of a
continuous-time Markov chain with generator `Q`.

* `Matrix.exp_smul_eq_of_hasDerivAt`: a matrix-valued function `P` with `P 0 = 1` and
  `P' t = P t * Q` is `t ↦ exp (t • Q)` (uniqueness for the forward equation).
* `Matrix.exp_smul_mul_eq_mul_exp_smul`: if `Q * V = V * Q'` for a rectangular `V`, then
  `exp (t • Q) * V = V * exp (t • Q')` (transport of exponentials along an intertwiner).
* `Matrix.exp_add_smul`: `exp ((s + t) • Q) = exp (s • Q) * exp (t • Q)`.
* `Matrix.exp_smul_mulVec_one`: if the rows of `Q` sum to zero, so do those of `exp (t • Q)` to one.
* `Matrix.vecMul_exp_smul_of_vecMul_eq_zero`: a vector `π` with `π ᵥ* Q = 0` is fixed by
  `exp (t • Q)`.
* `Matrix.exp_smul_detailed_balance`: detailed balance `π x Q x y = π y Q y x` passes to
  `exp (t • Q)`.
* `Matrix.exp_smul_nonneg`: the exponential of `t • Q`, `t ≥ 0`, of a matrix with nonnegative
  off-diagonal entries has nonnegative entries.
-/

@[expose] public noncomputable section

open NormedSpace

namespace Matrix

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- **Uniqueness for the forward equation.** A matrix-valued function `P` with `P 0 = 1` whose
derivative is `P t * Q` at every `t` is `t ↦ exp (t • Q)`: the derivative of
`t ↦ P t * exp (t • -Q)` is `P t * Q * exp (t • -Q) - P t * Q * exp (t • -Q) = 0`, so this function
is constantly `P 0 = 1`. -/
theorem exp_smul_eq_of_hasDerivAt {Q : Matrix n n ℝ} {P : ℝ → Matrix n n ℝ} (h0 : P 0 = 1)
    (hP : ∀ t, HasDerivAt P (P t * Q) t) (t : ℝ) : P t = exp (t • Q) := by
  open scoped Matrix.Norms.Operator in
  focus
    have hd : ∀ s, HasDerivAt (fun s => P s * exp (s • -Q)) 0 s := by
      intro s
      have := (hP s).fun_mul (hasDerivAt_exp_smul_const' (-Q) s)
      exact this.congr_deriv (by simp [Matrix.mul_assoc])
    have hc : P t * exp (t • -Q) = 1 := by
      have := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
        (fun s => (hd s).deriv) t 0
      rw [this, h0, zero_smul, exp_zero, Matrix.one_mul]
    have hinv : exp (t • -Q) * exp (t • Q) = 1 := by
      rw [← Matrix.exp_add_of_commute _ _ ((Commute.refl Q).neg_left.smul_left _ |>.smul_right _)]
      simp
    calc P t = P t * (exp (t • -Q) * exp (t • Q)) := by rw [hinv, Matrix.mul_one]
      _ = exp (t • Q) := by rw [← Matrix.mul_assoc, hc, Matrix.one_mul]

/-- Powers of intertwined matrices are intertwined: `Q * V = V * Q'` gives
`Q ^ k * V = V * Q' ^ k`. -/
private theorem pow_mul_eq_mul_pow_of_mul_eq {Q : Matrix n n ℝ} {Q' : Matrix m m ℝ}
    {V : Matrix n m ℝ} (h : Q * V = V * Q') (k : ℕ) : Q ^ k * V = V * Q' ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]

/-- **Transport along an intertwiner.** If `Q * V = V * Q'`, then
`exp (t • Q) * V = V * exp (t • Q')`: the two exponential series agree term by term, since
`Q ^ k * V = V * Q' ^ k`. -/
theorem exp_smul_mul_eq_mul_exp_smul {Q : Matrix n n ℝ} {Q' : Matrix m m ℝ} {V : Matrix n m ℝ}
    (h : Q * V = V * Q') (t : ℝ) : exp (t • Q) * V = V * exp (t • Q') := by
  let mulV : Matrix n n ℝ →+ Matrix n m ℝ :=
    { toFun := fun A => A * V, map_zero' := Matrix.zero_mul V,
      map_add' := fun A B => Matrix.add_mul A B V }
  let Vmul : Matrix m m ℝ →+ Matrix n m ℝ :=
    { toFun := fun A => V * A, map_zero' := Matrix.mul_zero V,
      map_add' := fun A B => Matrix.mul_add V A B }
  open scoped Matrix.Norms.Operator in
  focus
    have h1 := (exp_series_hasSum_exp' (𝕂 := ℝ) (t • Q)).map mulV
      (continuous_id.matrix_mul continuous_const)
    have h2 := (exp_series_hasSum_exp' (𝕂 := ℝ) (t • Q')).map Vmul
      (continuous_const.matrix_mul continuous_id)
    refine h1.unique (h2.congr_fun fun k => ?_)
    simp only [Function.comp_apply, mulV, Vmul, AddMonoidHom.coe_mk, ZeroHom.coe_mk, smul_pow,
      Matrix.smul_mul, Matrix.mul_smul, pow_mul_eq_mul_pow_of_mul_eq h]

/-- The semigroup property of the transition matrices. -/
theorem exp_add_smul (Q : Matrix n n ℝ) (s t : ℝ) :
    exp ((s + t) • Q) = exp (s • Q) * exp (t • Q) := by
  rw [add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl Q).smul_left s).smul_right t)

/-- If the rows of `Q` sum to zero, the rows of `exp (t • Q)` sum to one: the column of ones
intertwines `Q` with the zero matrix on one point. -/
theorem exp_smul_mulVec_one {Q : Matrix n n ℝ} (hQ : Q *ᵥ (fun _ => 1) = 0) (t : ℝ) :
    exp (t • Q) *ᵥ (fun _ => 1) = fun _ => 1 := by
  let V : Matrix n Unit ℝ := Matrix.of fun _ _ => 1
  have hV : Q * V = V * (0 : Matrix Unit Unit ℝ) := by
    ext i u
    have := congrFun hQ i
    simpa [V, Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
  have hE := exp_smul_mul_eq_mul_exp_smul hV t
  rw [smul_zero, exp_zero, Matrix.mul_one] at hE
  funext i
  have := congrFun (congrFun hE i) ()
  simpa [V, Matrix.mul_apply, Matrix.mulVec, dotProduct] using this

/-- A vector annihilated by `Q` on the left is fixed by `exp (t • Q)`: the row `π` intertwines
the zero matrix on one point with `Q`. -/
theorem vecMul_exp_smul_of_vecMul_eq_zero {Q : Matrix n n ℝ} {π : n → ℝ} (hQ : π ᵥ* Q = 0)
    (t : ℝ) : π ᵥ* exp (t • Q) = π := by
  let V : Matrix Unit n ℝ := Matrix.of fun _ j => π j
  have hV : (0 : Matrix Unit Unit ℝ) * V = V * Q := by
    ext u j
    have := congrFun hQ j
    simpa [V, Matrix.mul_apply, Matrix.vecMul, dotProduct] using this.symm
  have hE := exp_smul_mul_eq_mul_exp_smul hV t
  rw [smul_zero, exp_zero, Matrix.one_mul] at hE
  funext j
  have := congrFun (congrFun hE ()) j
  simpa [V, Matrix.mul_apply, Matrix.vecMul, dotProduct] using this.symm

/-- **Detailed balance passes to the exponential.** Detailed balance says that the diagonal
matrix of `π` intertwines `Qᵀ` with `Q`, so it intertwines `exp (t • Q)ᵀ` with `exp (t • Q)`. -/
theorem exp_smul_detailed_balance {Q : Matrix n n ℝ} {π : n → ℝ}
    (hQ : ∀ x y, π x * Q x y = π y * Q y x) (t : ℝ) (x y : n) :
    π x * exp (t • Q) x y = π y * exp (t • Q) y x := by
  have hV : Qᵀ * diagonal π = diagonal π * Q := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply, hQ i j, mul_comm]
  have hE := exp_smul_mul_eq_mul_exp_smul hV t
  rw [← Matrix.transpose_smul, Matrix.exp_transpose] at hE
  have := congrFun (congrFun hE x) y
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply] at this
  rw [← this, mul_comm]

/-- The exponential of `t • Q`, for `t ≥ 0` and `Q` with nonnegative off-diagonal entries, has
nonnegative entries. For `c ≥ |Q x x|` for every `x`, the matrix `A = t • (Q + c • 1)` has
nonnegative entries, hence so do its powers and its exponential series, and
`exp (t • Q) = exp (-(t * c)) • exp A`. -/
theorem exp_smul_nonneg {Q : Matrix n n ℝ} (hQ : ∀ x y, x ≠ y → 0 ≤ Q x y) {t : ℝ} (ht : 0 ≤ t)
    (x y : n) : 0 ≤ exp (t • Q) x y := by
  set c : ℝ := ∑ z, |Q z z|
  set A : Matrix n n ℝ := t • (Q + c • 1) with hA_def
  have hA : ∀ i j, 0 ≤ A i j := by
    intro i j
    simp only [A, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
    apply mul_nonneg ht
    by_cases hij : i = j
    · subst hij
      have : |Q i i| ≤ c :=
        Finset.single_le_sum (fun z _ => abs_nonneg (Q z z)) (Finset.mem_univ i)
      simp only [ite_true, mul_one]
      linarith [neg_abs_le (Q i i)]
    · simp only [hij, ite_false, mul_zero, add_zero]
      exact hQ i j hij
  have hpow : ∀ k : ℕ, ∀ i j, 0 ≤ (A ^ k) i j := by
    intro k
    induction k with
    | zero =>
      intro i j
      rw [pow_zero, Matrix.one_apply]
      split_ifs <;> norm_num
    | succ k ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun l _ => mul_nonneg (ih i l) (hA l j)
  have hsplit : t • Q = A + algebraMap ℝ (Matrix n n ℝ) (-(t * c)) := by
    rw [Algebra.algebraMap_eq_smul_one, hA_def, smul_add, smul_smul, add_assoc, ← add_smul]
    simp
  open scoped Matrix.Norms.Operator in
  focus
    have hexpA : 0 ≤ exp A x y := by
      have hs := exp_series_hasSum_exp' (𝕂 := ℝ) A
      have hxy := Pi.hasSum.mp (Pi.hasSum.mp hs x) y
      refine hxy.nonneg fun k => ?_
      simp only [Matrix.smul_apply, smul_eq_mul]
      exact mul_nonneg (by positivity) (hpow k x y)
    have he : exp (algebraMap ℝ (Matrix n n ℝ) (-(t * c))) =
        algebraMap ℝ (Matrix n n ℝ) (exp (-(t * c))) :=
      (algebraMap_exp_comm _).symm
    rw [hsplit, Matrix.exp_add_of_commute _ _ (Algebra.commute_algebraMap_right _ _), he,
      Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_apply, smul_eq_mul, ← Real.exp_eq_exp_ℝ]
    exact mul_nonneg (Real.exp_pos _).le hexpA

end Matrix
