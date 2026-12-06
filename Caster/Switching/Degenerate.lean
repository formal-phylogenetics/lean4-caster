module

public import Caster.Switching.Rules
public import Caster.Switching.TreeLaw

/-!
# The expected weights under the degenerate law

Under two independent sites of the degenerate law (`degLaw a d`: the letters of `a` and `d`
equal and uniform, the other letters independent and uniform), the expectation of a weight of
CASTER-pair is a finite sum, computed here exactly. With the uniform frequencies every LM weight
is an integer (`4 π_R π_Y = 1`), and a weight of a pair of columns is a sum of products of a
function of the first column and a function of the second (`pairSum_eq`), so the double sum over
pairs of columns reduces to single sums over the columns, which `decide` evaluates.

* `degExpect_nodrop`: on five species with `a = 0`, `d = 3`, the switching weights give
  `ad|bc` and `ad|be` together `1/128` more than `ab|cd` and `ab|de`.
* `degExpect_grouped`: on four species with `a = 0`, `b = 1` glued, the grouped weights give
  `ac|bd` `3/64` more than `ab|cd`.
-/

@[expose] public noncomputable section

open Finset Phylogenetics Phylogenetics.Nucleotide

namespace Caster

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### Integer weights -/

/-- Whether the leaves `i` and `j` fall in different classes of `κ` in the column `u`. -/
def classDiff (κ : Nucleotide → Bool) (i j : X) (u : X → Nucleotide) : ℤ :=
  if κ (u i) ≠ κ (u j) then 1 else 0

/-- The LM weight of `ij|kl` with `4 π_R π_Y = 1` on the pair of columns `u, v`. -/
def lmInt (κ : Nucleotide → Bool) (i j k l : X) (u v : X → Nucleotide) : ℤ :=
  classDiff κ i j u * classDiff κ k l v + classDiff κ i j v * classDiff κ k l u -
    (classDiff κ i j u + classDiff κ k l u)

/-- The indicator that the column has `c` distinct letters. -/
def lettersEq (c : ℕ) (u : X → Nucleotide) : ℤ := if numLetters u = c then 1 else 0

omit [Fintype X] [DecidableEq X] in
/-- The LM weights with the uniform frequencies are the integer weights. -/
theorem lmWeight_quarter (κ : Nucleotide → Bool) (i j k l : X) (u v : X → Nucleotide) :
    lmWeight κ 4⁻¹ (u i, v i) (u j, v j) (u k, v k) (u l, v l) = lmInt κ i j k l u v := by
  simp only [lmWeight, differFst, differSnd, lmInt, classDiff]
  push_cast
  ring

theorem lm1Weight_uniform : lm1Weight uniformFreq = lmWeight classRY 4⁻¹ := by
  unfold lm1Weight
  norm_num [piR, piY, uniformFreq]

theorem lm2Weight_uniform : lm2Weight uniformFreq = lmWeight classWS 4⁻¹ := by
  unfold lm2Weight
  norm_num [uniformFreq]

theorem lm3Weight_uniform : lm3Weight uniformFreq = lmWeight classMK 4⁻¹ := by
  unfold lm3Weight
  norm_num [uniformFreq]

/-- The switching weights with the uniform frequencies, as integers: the summed weights minus,
when both columns have four letters, the LM2 and LM3 weights. -/
def nodropInt (i j k l : X) (u v : X → Nucleotide) : ℤ :=
  lmInt classRY i j k l u v + lmInt classWS i j k l u v + lmInt classMK i j k l u v -
    lettersEq 4 u * lettersEq 4 v * (lmInt classWS i j k l u v + lmInt classMK i j k l u v)

omit [DecidableEq X] in
theorem nodropWeight_uniform (i j k l : X) (u v : X → Nucleotide) :
    nodropWeight uniformFreq (fun x => (u x, v x)) (u i, v i) (u j, v j) (u k, v k) (u l, v l) =
      nodropInt i j k l u v := by
  unfold nodropWeight nodropInt lettersEq
  dsimp only
  rcases em (numLetters u = 4) with hu | hu <;> rcases em (numLetters v = 4) with hv | hv <;>
    simp only [hu, hv, and_self, and_true, and_false, ite_true, ite_false, summedWeight,
      lm1Weight_uniform, lm2Weight_uniform, lm3Weight_uniform, lmWeight_quarter] <;>
    push_cast <;> ring

omit [DecidableEq X] in
/-- A column has between one and four distinct letters. -/
theorem numLetters_mem [Nonempty X] (u : X → Nucleotide) :
    numLetters u = 1 ∨ numLetters u = 2 ∨ numLetters u = 3 ∨ numLetters u = 4 := by
  have h1 : 1 ≤ numLetters u := card_pos.2 (univ_nonempty.image u)
  have h2 : numLetters u ≤ 4 := (card_le_univ _).trans (by decide)
  omega

/-- The grouped weights with the uniform frequencies, as integers. -/
def groupedInt (i j k l : X) (u v : X → Nucleotide) : ℤ :=
  (lettersEq 1 u * lettersEq 1 v + lettersEq 2 u * lettersEq 2 v +
      lettersEq 3 u * lettersEq 3 v) *
    (lmInt classRY i j k l u v + lmInt classWS i j k l u v + lmInt classMK i j k l u v) +
  lettersEq 4 u * lettersEq 4 v * lmInt classRY i j k l u v

omit [DecidableEq X] in
theorem groupedWeight_uniform [Nonempty X] (i j k l : X) (u v : X → Nucleotide) :
    groupedWeight uniformFreq (fun x => (u x, v x)) (u i, v i) (u j, v j) (u k, v k)
      (u l, v l) = groupedInt i j k l u v := by
  have hu := numLetters_mem u
  have hv := numLetters_mem v
  unfold groupedWeight groupedInt lettersEq
  dsimp only
  rcases hu with hu | hu | hu | hu <;> rcases hv with hv | hv | hv | hv <;>
    simp [hu, hv, summedWeight, lm1Weight_uniform, lm2Weight_uniform, lm3Weight_uniform,
      lmWeight_quarter]

/-! ### Separation of the double sums -/

/-- The double sum of an LM-type weight `h u h v (D₁ u D₂ v + D₁ v D₂ u - (D₁ u + D₂ u))`. -/
def pairSum {α : Type*} (F : Finset α) (h D₁ D₂ : α → ℤ) : ℤ :=
  ∑ u ∈ F, ∑ v ∈ F, h u * h v * (D₁ u * D₂ v + D₁ v * D₂ u - (D₁ u + D₂ u))

/-- **The double sum separates**: `2 (Σ h D₁)(Σ h D₂) - (Σ h)(Σ h D₁ + Σ h D₂)`. -/
theorem pairSum_eq {α : Type*} (F : Finset α) (h D₁ D₂ : α → ℤ) :
    pairSum F h D₁ D₂ = 2 * (∑ u ∈ F, h u * D₁ u) * (∑ u ∈ F, h u * D₂ u) -
      (∑ u ∈ F, h u) * ((∑ u ∈ F, h u * D₁ u) + (∑ u ∈ F, h u * D₂ u)) := by
  unfold pairSum
  have e : ∀ u v, h u * h v * (D₁ u * D₂ v + D₁ v * D₂ u - (D₁ u + D₂ u)) =
      (h u * D₁ u) * (h v * D₂ v) + (h u * D₂ u) * (h v * D₁ v) -
        (h u * D₁ u + h u * D₂ u) * h v := fun u v => by ring
  simp_rw [e, sum_sub_distrib, sum_add_distrib, ← Finset.sum_mul_sum, sum_add_distrib]
  ring

/-! ### The degenerate expectation -/

/-- The expectation under two independent sites of the degenerate law is the average over the
pairs of agreeing columns. -/
theorem degExpect_eq (a d : X) (f : (X → Nucleotide × Nucleotide) → ℝ) :
    ∑ m, degLaw a d (fun i => (m i).1) * degLaw a d (fun i => (m i).2) * f m =
      (1 / (agreeSet a d).card) ^ 2 *
        ∑ u ∈ agreeSet a d, ∑ v ∈ agreeSet a d, f (fun i => (u i, v i)) := by
  set e := Equiv.arrowProdEquivProdArrow X (fun _ => Nucleotide) (fun _ => Nucleotide)
  rw [show ∑ m, degLaw a d (fun i => (m i).1) * degLaw a d (fun i => (m i).2) * f m =
      ∑ u, ∑ v, degLaw a d u * degLaw a d v * f (fun i => (u i, v i)) by
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv e _ _ fun m => rfl]
  have hA : ∀ g : (X → Nucleotide) → ℝ, ∑ u, degLaw a d u * g u =
      1 / (agreeSet a d).card * ∑ u ∈ agreeSet a d, g u := by
    intro g
    rw [mul_sum, agreeSet, sum_filter]
    refine sum_congr rfl fun u _ => ?_
    unfold degLaw agreeSet
    split_ifs <;> simp
  simp_rw [mul_assoc, ← mul_sum, hA]
  rw [← mul_sum, sq, mul_assoc]

/-- The number of columns on five species in which `0` and `3` agree. -/
theorem card_agreeSet_five : (agreeSet (0 : Fin 5) 3).card = 256 := by
  unfold agreeSet
  decide +kernel

/-- The number of columns on four species in which `0` and `1` agree. -/
theorem card_agreeSet_four : (agreeSet (0 : Fin 4) 1).card = 64 := by
  unfold agreeSet
  decide +kernel

/-- The difference of the switching weights of the rival and the species tree on the pair of
columns `m` (five species): `ad|bc` against `ab|cd` and `ad|be` against `ab|de`. -/
def nodropGap (m : Fin 5 → Nucleotide × Nucleotide) : ℝ :=
  (nodropWeight uniformFreq m (m 0) (m 3) (m 1) (m 2) -
      nodropWeight uniformFreq m (m 0) (m 1) (m 2) (m 3)) +
    (nodropWeight uniformFreq m (m 0) (m 3) (m 1) (m 4) -
      nodropWeight uniformFreq m (m 0) (m 1) (m 3) (m 4))

/-- The difference of the grouped weights of `ac|bd` and `ab|cd` (four species). -/
def groupedGap (m : Fin 4 → Nucleotide × Nucleotide) : ℝ :=
  groupedWeight uniformFreq m (m 0) (m 2) (m 1) (m 3) -
    groupedWeight uniformFreq m (m 0) (m 1) (m 2) (m 3)

/-- The constant function one. -/
def oneInt (_ : X → Nucleotide) : ℤ := 1

omit [DecidableEq X] in
/-- The switching weights as a combination of separable double sums. -/
theorem sum_nodropInt (F : Finset (X → Nucleotide)) (i j k l : X) :
    ∑ u ∈ F, ∑ v ∈ F, nodropInt i j k l u v =
      pairSum F oneInt (classDiff classRY i j) (classDiff classRY k l) +
      pairSum F oneInt (classDiff classWS i j) (classDiff classWS k l) +
      pairSum F oneInt (classDiff classMK i j) (classDiff classMK k l) -
      pairSum F (lettersEq 4) (classDiff classWS i j) (classDiff classWS k l) -
      pairSum F (lettersEq 4) (classDiff classMK i j) (classDiff classMK k l) := by
  simp only [pairSum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  simp only [nodropInt, lmInt, oneInt]
  ring

omit [DecidableEq X] in
/-- The grouped weights as a combination of separable double sums. -/
theorem sum_groupedInt (F : Finset (X → Nucleotide)) (i j k l : X) :
    ∑ u ∈ F, ∑ v ∈ F, groupedInt i j k l u v =
      ∑ c ∈ ({1, 2, 3} : Finset ℕ),
        (pairSum F (lettersEq c) (classDiff classRY i j) (classDiff classRY k l) +
          pairSum F (lettersEq c) (classDiff classWS i j) (classDiff classWS k l) +
          pairSum F (lettersEq c) (classDiff classMK i j) (classDiff classMK k l)) +
      pairSum F (lettersEq 4) (classDiff classRY i j) (classDiff classRY k l) := by
  rw [sum_insert (by decide), sum_insert (by decide), sum_singleton]
  simp only [pairSum, ← sum_add_distrib]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  simp only [groupedInt, lmInt]
  ring

/-- **The degenerate expectation of the switching weights** (five species): the rival's quartet
trees `ad|bc`, `ad|be` get `1/128` more than the species tree's `ab|cd`, `ab|de`. -/
theorem degExpect_nodrop :
    ∑ m, degLaw (0 : Fin 5) 3 (fun i => (m i).1) * degLaw 0 3 (fun i => (m i).2) * nodropGap m =
      1 / 128 := by
  rw [degExpect_eq, card_agreeSet_five]
  have h : ∀ u v : Fin 5 → Nucleotide, nodropGap (fun i => (u i, v i)) =
      ((nodropInt 0 3 1 2 u v - nodropInt 0 1 2 3 u v +
        (nodropInt 0 3 1 4 u v - nodropInt 0 1 3 4 u v) : ℤ) : ℝ) := fun u v => by
    simp only [nodropGap, nodropWeight_uniform]
    push_cast
    ring
  simp_rw [h, ← Int.cast_sum]
  have hsum : ∑ u ∈ agreeSet (0 : Fin 5) 3, ∑ v ∈ agreeSet (0 : Fin 5) 3,
      (nodropInt 0 3 1 2 u v - nodropInt 0 1 2 3 u v +
        (nodropInt 0 3 1 4 u v - nodropInt 0 1 3 4 u v)) = 512 := by
    simp only [sum_add_distrib, sum_sub_distrib, sum_nodropInt, pairSum_eq]
    unfold agreeSet
    decide +kernel
  rw [hsum]
  norm_num

/-- **The degenerate expectation of the grouped weights** (four species, `a`, `b` glued): `ac|bd`
gets `3/64` more than `ab|cd`. -/
theorem degExpect_grouped :
    ∑ m, degLaw (0 : Fin 4) 1 (fun i => (m i).1) * degLaw 0 1 (fun i => (m i).2) * groupedGap m =
      3 / 64 := by
  rw [degExpect_eq, card_agreeSet_four]
  have h : ∀ u v : Fin 4 → Nucleotide, groupedGap (fun i => (u i, v i)) =
      ((groupedInt 0 2 1 3 u v - groupedInt 0 1 2 3 u v : ℤ) : ℝ) := fun u v => by
    simp only [groupedGap, groupedWeight_uniform]
    push_cast
    ring
  simp_rw [h, ← Int.cast_sum]
  have hsum : ∑ u ∈ agreeSet (0 : Fin 4) 1, ∑ v ∈ agreeSet (0 : Fin 4) 1,
      (groupedInt 0 2 1 3 u v - groupedInt 0 1 2 3 u v) = 192 := by
    simp only [sum_sub_distrib, sum_groupedInt, pairSum_eq]
    unfold agreeSet
    decide +kernel
  rw [hsum]
  norm_num

end Caster
