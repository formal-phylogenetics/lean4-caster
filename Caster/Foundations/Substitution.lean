module

public import Caster.Basic.MatrixExp
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed

/-!
# Substitution models: continuous-time Markov chains on nucleotides

A site evolves along a branch as a continuous-time Markov chain with a rate matrix `Q`; after a
branch of length `ℓ` (in the units of `Q`) its transition matrix is `exp (ℓ • Q)`. A rate that
varies along the branch, `μ(t) Q`, gives the transition matrix `exp ((∫ μ) • Q)`, so that a branch
is described by its length in substitution units (`transition_of_rate`).

* `Nucleotide`: `A`, `G`, `C`, `T`, in the order of the rate matrices of Zhang, Nielsen, Mirarab
  (2025, supplementary eq. S1); `Nucleotide.IsPurine`.
* `IsRateMatrix Q`, `transition Q ℓ`, `IsDistribution π`, `IsStationary π Q`, `IsReversible π Q`.
* The models: `jc69Rate` (Jukes, Cantor 1969), `f81Rate` (Felsenstein 1981), `f84Rate`
  (Felsenstein, Churchill 1996), `tn93Rate` (Tamura, Nei 1993), `k81Rate` (Kimura 1981), `gtrRate`
  (Tavaré 1986), and the predicates `IsJC69`, `IsF81`, `IsF84`, `IsTN93`, `IsK81`, `IsGTR`.

These definitions belong to the collection's foundation of sequence models (lean4-phylogenetics,
`collection/foundations.toml`, `sequence-models`) and are stated in its namespace, ready to move up.
-/

@[expose] public noncomputable section

open Finset NormedSpace

namespace Phylogenetics

/-- The four nucleotides. -/
inductive Nucleotide
  | A
  | G
  | C
  | T
  deriving DecidableEq, Fintype, Repr

namespace Nucleotide

/-- The purines are `A` and `G`; the pyrimidines `C` and `T`. -/
def IsPurine : Nucleotide → Bool
  | A => true
  | G => true
  | C => false
  | T => false

end Nucleotide

section Markov

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A rate matrix: nonnegative off-diagonal entries, rows summing to zero. -/
structure IsRateMatrix (Q : Matrix α α ℝ) : Prop where
  nonneg : ∀ x y, x ≠ y → 0 ≤ Q x y
  row_sum : ∀ x, ∑ y, Q x y = 0

/-- The transition matrix along a branch of length `ℓ`: `exp (ℓ • Q)`. -/
def transition (Q : Matrix α α ℝ) (ℓ : ℝ) : Matrix α α ℝ := exp (ℓ • Q)

/-- A probability distribution on a finite set. -/
def IsDistribution (π : α → ℝ) : Prop := (∀ x, 0 ≤ π x) ∧ ∑ x, π x = 1

/-- `π` is stationary for `Q`: `π Q = 0`. -/
def IsStationary (π : α → ℝ) (Q : Matrix α α ℝ) : Prop := ∀ y, ∑ x, π x * Q x y = 0

/-- `Q` is reversible with respect to `π`: detailed balance. -/
def IsReversible (π : α → ℝ) (Q : Matrix α α ℝ) : Prop := ∀ x y, π x * Q x y = π y * Q y x

/-- The expected number of substitutions per unit length of a stationary chain:
`-∑ π_x Q_xx`. -/
def expectedRate (π : α → ℝ) (Q : Matrix α α ℝ) : ℝ := -∑ x, π x * Q x x

/-- **A rate varying along a branch.** If the rate matrix at time `t` is `μ t • Q`, the forward
equation `P' t = μ t • (P t * Q)`, `P 0 = 1`, is solved by `exp ((∫₀ᵗ μ) • Q)`: the transition
matrix depends on the branch only through its length in substitution units. Stated for a
continuous rate `μ` and a solution `P` of the forward equation. By the fundamental theorem of
calculus and the chain rule, `t ↦ P t * exp ((∫₀ᵗ μ) • -Q)` has derivative zero, so it is
constantly `P 0 = 1`. -/
theorem transition_of_rate {Q : Matrix α α ℝ} {μ : ℝ → ℝ} (hμ : Continuous μ)
    {P : ℝ → Matrix α α ℝ} (h0 : P 0 = 1) (hP : ∀ t, HasDerivAt P (μ t • (P t * Q)) t) (t : ℝ) :
    P t = transition Q (∫ s in (0 : ℝ)..t, μ s) := by
  set M : ℝ → ℝ := fun u => ∫ s in (0 : ℝ)..u, μ s
  have hMd : ∀ u, HasDerivAt M (μ u) u := fun u => (hμ.integral_hasStrictDerivAt 0 u).hasDerivAt
  open scoped Matrix.Norms.Operator in
  focus
    have hd : ∀ s, HasDerivAt (fun s => P s * exp (M s • -Q)) 0 s := by
      intro s
      have hE : HasDerivAt (fun s => exp (M s • -Q)) (μ s • (-Q * exp (M s • -Q))) s :=
        (hasDerivAt_exp_smul_const' (-Q) (M s)).scomp s (hMd s)
      exact ((hP s).fun_mul hE).congr_deriv
        (by simp [Matrix.mul_assoc])
    have hc : P t * exp (M t • -Q) = 1 := by
      have := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
        (fun s => (hd s).deriv) t 0
      rw [this, h0]
      simp [M]
    have hinv : exp (M t • -Q) * exp (M t • Q) = 1 := by
      rw [← Matrix.exp_add_of_commute _ _ ((Commute.refl Q).neg_left.smul_left _ |>.smul_right _)]
      simp
    calc P t = P t * (exp (M t • -Q) * exp (M t • Q)) := by rw [hinv, Matrix.mul_one]
      _ = transition Q (M t) := by rw [← Matrix.mul_assoc, hc, Matrix.one_mul, transition]

end Markov

/-! ### The models -/

open Nucleotide

/-- The frequency of the purines, `π_R = π_A + π_G`. -/
def piR (π : Nucleotide → ℝ) : ℝ := π A + π G

/-- The frequency of the pyrimidines, `π_Y = π_C + π_T`. -/
def piY (π : Nucleotide → ℝ) : ℝ := π C + π T

/-- A matrix with the given off-diagonal entries and the diagonal that makes its rows sum to
zero. -/
def withDiagonal (q : Nucleotide → Nucleotide → ℝ) : Matrix Nucleotide Nucleotide ℝ :=
  fun x y => if x = y then -∑ z ∈ univ.erase x, q x z else q x y

/-- **JC69** (supplementary eq. S22): diagonal `-1`, off-diagonal `1/3`. -/
def jc69Rate : Matrix Nucleotide Nucleotide ℝ := fun x y => if x = y then -1 else 1 / 3

/-- **F81**: `q_xy = μ π_y`. -/
def f81Rate (π : Nucleotide → ℝ) (μ : ℝ) : Matrix Nucleotide Nucleotide ℝ :=
  withDiagonal fun _ y => μ * π y

/-- The normalizing factor `λ` of F84 (supplementary eq. S35), which makes the expected rate one. -/
def f84Lambda (π : Nucleotide → ℝ) (κ : ℝ) : ℝ :=
  piR π * piY π /
    ((1 - π A ^ 2 - π G ^ 2 - π C ^ 2 - π T ^ 2) * piR π * piY π +
      2 * κ * (π A * π G * piY π + π C * π T * piR π))

/-- **F84** (supplementary eq. S34): `λ` times the matrix with `κ π_y / π_R + π_y` between distinct
purines, `κ π_y / π_Y + π_y` between distinct pyrimidines and `π_y` for a transversion. -/
def f84Rate (π : Nucleotide → ℝ) (κ : ℝ) : Matrix Nucleotide Nucleotide ℝ :=
  f84Lambda π κ • withDiagonal fun x y =>
    if x.IsPurine = y.IsPurine then
      (if y.IsPurine then κ * π y / piR π else κ * π y / piY π) + π y
    else π y

/-- **TN93** (supplementary Remark 1): `π_G γ` from `A` to `G`, `π_A γ` back, `π_T δ` from `C` to
`T`, `π_C δ` back, and `π_y α` for every transversion. -/
def tn93Rate (π : Nucleotide → ℝ) (α γ δ : ℝ) : Matrix Nucleotide Nucleotide ℝ :=
  withDiagonal fun x y =>
    if x.IsPurine = y.IsPurine then (if y.IsPurine then π y * γ else π y * δ) else π y * α

/-- **K81**: equal frequencies, rate `a` for transitions (`A ↔ G`, `C ↔ T`), `b` for `A ↔ C`,
`G ↔ T`, and `c` for `A ↔ T`, `G ↔ C`. -/
def k81Rate (a b c : ℝ) : Matrix Nucleotide Nucleotide ℝ :=
  withDiagonal fun x y =>
    match x, y with
    | A, G | G, A | C, T | T, C => a
    | A, C | C, A | G, T | T, G => b
    | _, _ => c

/-- **GTR**: `q_xy = π_y s_xy` for a symmetric `s`. -/
def gtrRate (π : Nucleotide → ℝ) (s : Nucleotide → Nucleotide → ℝ) :
    Matrix Nucleotide Nucleotide ℝ :=
  withDiagonal fun x y => π y * s x y

/-- A distribution on the nucleotides with every frequency positive. -/
def IsPosDistribution (π : Nucleotide → ℝ) : Prop := (∀ x, 0 < π x) ∧ ∑ x, π x = 1

/-- `Q` is a JC69 rate matrix up to its overall rate. -/
def IsJC69 (Q : Matrix Nucleotide Nucleotide ℝ) : Prop := ∃ μ : ℝ, 0 < μ ∧ Q = μ • jc69Rate

/-- `Q` is an F81 rate matrix with frequencies `π`. -/
def IsF81 (π : Nucleotide → ℝ) (Q : Matrix Nucleotide Nucleotide ℝ) : Prop :=
  IsPosDistribution π ∧ ∃ μ, 0 < μ ∧ Q = f81Rate π μ

/-- `Q` is an F84 rate matrix with frequencies `π`, up to its overall rate. -/
def IsF84 (π : Nucleotide → ℝ) (Q : Matrix Nucleotide Nucleotide ℝ) : Prop :=
  IsPosDistribution π ∧ ∃ κ μ : ℝ, 0 ≤ κ ∧ 0 < μ ∧ Q = μ • f84Rate π κ

/-- `Q` is a TN93 rate matrix with frequencies `π`. -/
def IsTN93 (π : Nucleotide → ℝ) (Q : Matrix Nucleotide Nucleotide ℝ) : Prop :=
  IsPosDistribution π ∧ ∃ α γ δ, 0 < α ∧ 0 < γ ∧ 0 < δ ∧ Q = tn93Rate π α γ δ

/-- `Q` is a K81 rate matrix (equal frequencies). -/
def IsK81 (Q : Matrix Nucleotide Nucleotide ℝ) : Prop :=
  ∃ a b c, 0 < a ∧ 0 < b ∧ 0 < c ∧ Q = k81Rate a b c

/-- `Q` is a GTR rate matrix with frequencies `π`. -/
def IsGTR (π : Nucleotide → ℝ) (Q : Matrix Nucleotide Nucleotide ℝ) : Prop :=
  IsPosDistribution π ∧
    ∃ s : Nucleotide → Nucleotide → ℝ, (∀ x y, s x y = s y x) ∧ (∀ x y, x ≠ y → 0 < s x y) ∧
      Q = gtrRate π s

/-- The uniform distribution on the nucleotides. -/
def uniformFreq : Nucleotide → ℝ := fun _ => 1 / 4

end Phylogenetics
