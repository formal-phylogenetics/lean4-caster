module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin

/-!
# Lumpability of a Markov chain (Kemeny, Snell 1960, Theorem 6.3.2)

J. G. Kemeny, J. L. Snell, *Finite Markov Chains*, Springer-Verlag (1976; first edition Van Nostrand, 1960), Section 6.3. A Markov
chain with transition matrix `P` on a finite set is *lumpable* with respect to a partition, given by
the blocks `κ x` of its states, if for every starting vector the lumped process (the block of the
current state) is a Markov chain whose transition probabilities do not depend on the starting
vector (Definition 6.3.1).

* `pathProb P π κ b`: the probability that the chain started from `π` visits the blocks
  `b 0, …, b n`.
* `IsLumpable P κ`: there is a matrix `P̂` on the blocks such that for every starting vector `π`
  and every sequence of blocks, `pathProb P π κ b` is the probability of the block of the start
  times the product of the entries of `P̂` along `b`.
* `theorem_6_3_2`: `P` is lumpable if and only if, for any two blocks `B, B'`, the probability
  `p_{x B'}` of moving from `x` into `B'` is the same for every `x ∈ B`.
-/

@[expose] public section

open Finset

namespace External.KemenySnell1976

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- The probability that the chain with transition matrix `P`, started from `π`, visits the blocks
`b 0, b 1, …, b n` at times `0, 1, …, n`: the sum over the paths `x` with `κ (x i) = b i` of
`π (x 0) P (x 0) (x 1) ⋯ P (x (n-1)) (x n)`. -/
def pathProb (P : Matrix α α ℝ) (π : α → ℝ) (κ : α → β) (n : ℕ) (b : Fin (n + 1) → β) : ℝ :=
  ∑ x : Fin (n + 1) → α,
    if ∀ i, κ (x i) = b i then π (x 0) * ∏ i : Fin n, P (x i.castSucc) (x i.succ) else 0

/-- **Lumpability** (Definition 6.3.1): for every starting vector `π`, the lumped process is a
Markov chain with transition matrix `P̂`, which does not depend on `π`. -/
def IsLumpable (P : Matrix α α ℝ) (κ : α → β) : Prop :=
  ∃ Pb : Matrix β β ℝ, ∀ (π : α → ℝ) (n : ℕ) (b : Fin (n + 1) → β),
    pathProb P π κ n b =
      (∑ x ∈ univ.filter (κ · = b 0), π x) * ∏ i : Fin n, Pb (b i.castSucc) (b i.succ)

/-- The probability `p_{x B}` of moving from `x` into the block `B`. -/
def toBlock (P : Matrix α α ℝ) (κ : α → β) (x : α) (B : β) : ℝ :=
  ∑ y ∈ univ.filter (κ · = B), P x y

omit [DecidableEq α] [Fintype β] in
/-- A block path of length zero: the mass of `π` on the block `b 0`. -/
private theorem pathProb_zero (P : Matrix α α ℝ) (π : α → ℝ) (κ : α → β) (b : Fin 1 → β) :
    pathProb P π κ 0 b = ∑ x ∈ univ.filter (κ · = b 0), π x := by
  unfold pathProb
  rw [Finset.sum_filter]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) α) _ _ fun x => ?_
  simp [Fin.forall_fin_one, Equiv.funUnique, Fin.default_eq_zero]

omit [DecidableEq α] [Fintype β] in
/-- First-step decomposition of a block path: the chain starts at `x` in the block `b 0`, and the
rest of the path is a block path of the chain started from the row `P x`. -/
private theorem pathProb_succ (P : Matrix α α ℝ) (π : α → ℝ) (κ : α → β) (n : ℕ)
    (b : Fin (n + 2) → β) :
    pathProb P π κ (n + 1) b =
      ∑ x, if κ x = b 0 then π x * pathProb P (fun y => P x y) κ n (Fin.tail b) else 0 := by
  unfold pathProb
  rw [← (Fin.consEquiv fun _ => α).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs with hx
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Fin.consEquiv_apply, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, hx,
      true_and, Fin.tail]
    split_ifs with hy
    · rw [Fin.prod_univ_succ]
      simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.castSucc_succ, Fin.cons_succ]
    · simp
  · refine Finset.sum_eq_zero fun y _ => ?_
    simp [Fin.forall_fin_succ, hx]

omit [DecidableEq α] [Fintype β] in
/-- Sufficiency in Theorem 6.3.2, by induction on the length of the block path: if
`P̂ (κ x) B = p_{x B}` for every `x`, the first step of a block path contributes `P̂ (b 0) (b 1)`
whatever the state in `b 0`, and the rest of the path is a block path of one step less. -/
private theorem pathProb_eq_of_toBlock {P : Matrix α α ℝ} {κ : α → β} {Pb : Matrix β β ℝ}
    (hPb : ∀ x B, Pb (κ x) B = toBlock P κ x B) (n : ℕ) :
    ∀ (π : α → ℝ) (b : Fin (n + 1) → β), pathProb P π κ n b =
      (∑ x ∈ univ.filter (κ · = b 0), π x) * ∏ i : Fin n, Pb (b i.castSucc) (b i.succ) := by
  induction n with
  | zero => intro π b; simp [pathProb_zero]
  | succ n ih =>
    intro π b
    rw [pathProb_succ, Finset.sum_filter, Finset.sum_mul, Fin.prod_univ_succ]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with hx
    · rw [ih]
      have hB : ∑ y ∈ univ.filter (κ · = Fin.tail b 0), P x y = Pb (b 0) (b 1) := by
        rw [← hx, hPb]
        rfl
      rw [hB]
      simp only [Fin.tail, Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_succ]
    · simp

omit [Fintype β] in
/-- Necessity in Theorem 6.3.2: started at the single state `x`, the chain moves into `B` with
probability `p_{x B}`, and the lumped chain with probability `P̂ (κ x) B`. -/
private theorem lumped_eq_toBlock_aux {P : Matrix α α ℝ} {κ : α → β} {Pb : Matrix β β ℝ}
    (h : ∀ (π : α → ℝ) (n : ℕ) (b : Fin (n + 1) → β),
      pathProb P π κ n b =
        (∑ x ∈ univ.filter (κ · = b 0), π x) * ∏ i : Fin n, Pb (b i.castSucc) (b i.succ))
    (x : α) (B : β) : Pb (κ x) B = toBlock P κ x B := by
  have h1 := h (Pi.single x 1) 1 ![κ x, B]
  have hR : ∑ y ∈ univ.filter (κ · = κ x), (Pi.single x 1 : α → ℝ) y = 1 := by
    simp [Pi.single_apply]
  calc Pb (κ x) B = (∑ y ∈ univ.filter (κ · = κ x), (Pi.single x 1 : α → ℝ) y) *
        ∏ i : Fin 1, Pb ((![κ x, B] : Fin (1 + 1) → β) i.castSucc) (![κ x, B] i.succ) := by
        rw [hR, one_mul, Fin.prod_univ_one]
        rfl
    _ = pathProb P (Pi.single x 1) κ 1 ![κ x, B] := h1.symm
    _ = toBlock P κ x B := by
        rw [pathProb_succ, Finset.sum_eq_single x (fun y _ hy => by simp [hy]) (by simp)]
        simp [pathProb_zero, toBlock]

omit [Fintype β] in
/-- **Kemeny and Snell, Theorem 6.3.2** (`kemenysnell:thm6.3.2`). A Markov chain is lumpable with respect to a partition if
and only if, for every pair of blocks `B, B'`, the probability `p_{x B'}` has the same value for
every `x ∈ B`. The common values are the entries of the lumped transition matrix.

Kemeny and Snell's proof. Sufficiency, by induction on the length of the block path: when the
probability of moving into a block does not depend on the state in the current block, the
probability of a block path factors into the mass of the start on the first block times one entry
of `P̂` per step. Necessity: started at a single state `x` (the starting vector the indicator of
`x`), the chain moves in one step into `B` with probability `p_{x B}`, and lumpability says that
this probability is `P̂ (κ x) B`, the same for every state of the block of `x`. -/
theorem theorem_6_3_2 (P : Matrix α α ℝ) (κ : α → β) :
    IsLumpable P κ ↔ ∀ x x', κ x = κ x' → ∀ B, toBlock P κ x B = toBlock P κ x' B := by
  constructor
  · rintro ⟨Pb, h⟩ x x' hxx' B
    rw [← lumped_eq_toBlock_aux h x B, ← lumped_eq_toBlock_aux h x' B, hxx']
  · intro hκ
    classical
    let Pb : Matrix β β ℝ :=
      Matrix.of fun B B' => if h : ∃ x, κ x = B then toBlock P κ h.choose B' else 0
    have hPb : ∀ x B, Pb (κ x) B = toBlock P κ x B := by
      intro x B
      have h : ∃ y, κ y = κ x := ⟨x, rfl⟩
      simp only [Pb, Matrix.of_apply, dite_eq_left_of_eq_true (eq_true h)]
      exact hκ _ _ h.choose_spec B
    exact ⟨Pb, fun π n b => pathProb_eq_of_toBlock hPb n π b⟩

omit [Fintype β] in
/-- The lumped transition matrix of a chain that satisfies the condition of Theorem 6.3.2 is given
by the common values `p_{x B'}`: any `P̂` that witnesses lumpability takes these values on the
blocks that are nonempty. Started at the single state `x`, the chain moves into `B` with
probability `p_{x B}`, and the lumped chain with probability `P̂ (κ x) B`. -/
theorem lumped_eq_toBlock {P : Matrix α α ℝ} {κ : α → β} {Pb : Matrix β β ℝ}
    (h : ∀ (π : α → ℝ) (n : ℕ) (b : Fin (n + 1) → β),
      pathProb P π κ n b =
        (∑ x ∈ univ.filter (κ · = b 0), π x) * ∏ i : Fin n, Pb (b i.castSucc) (b i.succ))
    (x : α) (B : β) : Pb (κ x) B = toBlock P κ x B :=
  lumped_eq_toBlock_aux h x B

end External.KemenySnell1976
