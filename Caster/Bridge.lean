module

public import Caster.Defs
public import Caster.FigS1

/-! # The Challenge's definitions agree with those of the library

The Challenge states its theorems with the definitions of `Caster.Defs`, which import only Mathlib,
in the namespace `CasterChallenge`; the library states them with its own. This module proves that
the two agree on the substitution models, the weights and the laws of one gene tree on four
leaves, so that the Solution can apply the library's theorems to the Challenge's statements. The
trees and the coalescent are in `Caster.BridgeTrees`, the data and their law in
`Caster.BridgeData`.

* **Nucleotides.** `nucEquiv` sends each base of the Challenge to the base of the library with the
  same name; it preserves purines. `toLibFreq`, `toLibMatrix`, `toLibWeight` and
  `toLibPairWeight` read frequencies, matrices and weights of the Challenge on the library's bases;
  `toLibMatrix` commutes with the matrix exponential (`toLibMatrix_exp`).
* **Models and weights.** The rate matrices of JC69, F84, LM1, LM2, LM3 and the weights of
  Fig. 1C, Fig. 1D, eq. S31 and fig. S2 of the Challenge are those of the library, read through
  `nucEquiv`.
* **Laws on a quartet.** The pattern law on the quartet tree `ab|cd` and the expected weights of a
  site and of a pair of sites are the library's (`expectedSiteWeight_eq`,
  `expectedPairWeight_eq`); so are the gaps of fig. S1 (`felsenstein_eq`, `farris_eq`).
* **Lumping.** A matrix whose reindexing along an equivalence of the states is lumpable in Kemeny
  and Snell's sense is lumpable in the Challenge's sense (`isLumpable_of`), and the probabilities of
  moving into a block agree (`toBlock_eq`).
-/

@[expose] public noncomputable section

open Finset

namespace Caster.Bridge

/-! ### Nucleotides -/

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

@[simp] theorem nucEquiv_A : nucEquiv .A = .A := rfl
@[simp] theorem nucEquiv_G : nucEquiv .G = .G := rfl
@[simp] theorem nucEquiv_C : nucEquiv .C = .C := rfl
@[simp] theorem nucEquiv_T : nucEquiv .T = .T := rfl
@[simp] theorem nucEquiv_symm_A : nucEquiv.symm .A = .A := rfl
@[simp] theorem nucEquiv_symm_G : nucEquiv.symm .G = .G := rfl
@[simp] theorem nucEquiv_symm_C : nucEquiv.symm .C = .C := rfl
@[simp] theorem nucEquiv_symm_T : nucEquiv.symm .T = .T := rfl

theorem isPurine_nucEquiv (x : CasterChallenge.Nucleotide) :
    (nucEquiv x).IsPurine = x.IsPurine := by
  cases x <;> rfl

theorem isPurine_nucEquiv_symm (x : Phylogenetics.Nucleotide) :
    (nucEquiv.symm x).IsPurine = x.IsPurine := by
  cases x <;> rfl

/-- The exchange of `G` and `T` commutes with `nucEquiv`. -/
theorem nucEquiv_swapGT (x : CasterChallenge.Nucleotide) :
    nucEquiv (CasterChallenge.swapGT x) = Caster.swapGT (nucEquiv x) := by
  cases x <;> rfl

/-- The exchange of `G` and `C` commutes with `nucEquiv`. -/
theorem nucEquiv_swapGC (x : CasterChallenge.Nucleotide) :
    nucEquiv (CasterChallenge.swapGC x) = Caster.swapGC (nucEquiv x) := by
  cases x <;> rfl

/-- The pairs of bases of the Challenge are those of the library. -/
def nucPairEquiv :
    CasterChallenge.Nucleotide × CasterChallenge.Nucleotide ≃
      Phylogenetics.Nucleotide × Phylogenetics.Nucleotide :=
  nucEquiv.prodCongr nucEquiv

@[simp] theorem nucPairEquiv_apply (x : CasterChallenge.Nucleotide × CasterChallenge.Nucleotide) :
    nucPairEquiv x = (nucEquiv x.1, nucEquiv x.2) := rfl

@[simp] theorem nucPairEquiv_symm_apply (x : Phylogenetics.Nucleotide × Phylogenetics.Nucleotide) :
    nucPairEquiv.symm x = (nucEquiv.symm x.1, nucEquiv.symm x.2) := rfl

/-! ### Frequencies, matrices and weights read on the library's bases -/

/-- Frequencies of the Challenge, read in the library. -/
def toLibFreq (π : CasterChallenge.Nucleotide → ℝ) : Phylogenetics.Nucleotide → ℝ :=
  π ∘ nucEquiv.symm

@[simp] theorem toLibFreq_apply (π : CasterChallenge.Nucleotide → ℝ)
    (x : Phylogenetics.Nucleotide) :
    toLibFreq π x = π (nucEquiv.symm x) := rfl

theorem toLibFreq_nucEquiv (π : CasterChallenge.Nucleotide → ℝ) (x : CasterChallenge.Nucleotide) :
    toLibFreq π (nucEquiv x) = π x := by
  simp

theorem toLibFreq_uniformFreq : toLibFreq CasterChallenge.uniformFreq = Phylogenetics.uniformFreq :=
  rfl

/-- Frequencies of the library, read in the Challenge. -/
theorem toLibFreq_comp (π : Phylogenetics.Nucleotide → ℝ) : toLibFreq (π ∘ nucEquiv) = π := by
  funext x
  simp

theorem toLibFreq_comp_swapGT (π : CasterChallenge.Nucleotide → ℝ) :
    toLibFreq (π ∘ CasterChallenge.swapGT) = toLibFreq π ∘ Caster.swapGT := by
  funext x
  cases x <;> rfl

theorem toLibFreq_comp_swapGC (π : CasterChallenge.Nucleotide → ℝ) :
    toLibFreq (π ∘ CasterChallenge.swapGC) = toLibFreq π ∘ Caster.swapGC := by
  funext x
  cases x <;> rfl

/-- Positive frequencies summing to one remain so on the library's bases. -/
theorem isPosDistribution_toLibFreq {π : CasterChallenge.Nucleotide → ℝ}
    (hπ : CasterChallenge.IsPosDistribution π) : Phylogenetics.IsPosDistribution (toLibFreq π) :=
  ⟨fun x => hπ.1 _, by rw [← hπ.2, ← nucEquiv.symm.sum_comp]; rfl⟩

/-- Positive frequencies summing to one on the library's bases remain so on the Challenge's. -/
theorem isPosDistribution_comp {π : Phylogenetics.Nucleotide → ℝ}
    (hπ : Phylogenetics.IsPosDistribution π) : CasterChallenge.IsPosDistribution (π ∘ nucEquiv) :=
  ⟨fun x => hπ.1 _, by rw [← hπ.2]; exact nucEquiv.sum_comp π⟩

/-- A matrix of the Challenge, reindexed for the library. -/
def toLibMatrix {α : Type*} (M : Matrix CasterChallenge.Nucleotide CasterChallenge.Nucleotide α) :
    Matrix Phylogenetics.Nucleotide Phylogenetics.Nucleotide α :=
  Matrix.reindex nucEquiv nucEquiv M

theorem toLibMatrix_apply {α : Type*}
    (M : Matrix CasterChallenge.Nucleotide CasterChallenge.Nucleotide α)
    (x y : CasterChallenge.Nucleotide) : toLibMatrix M (nucEquiv x) (nucEquiv y) = M x y := by
  simp [toLibMatrix]

/-- Equality of matrices on the library's bases, checked at the images of the Challenge's. -/
theorem matrix_ext_nucEquiv {α : Type*}
    {M N : Matrix Phylogenetics.Nucleotide Phylogenetics.Nucleotide α}
    (h : ∀ x y : CasterChallenge.Nucleotide,
      M (nucEquiv x) (nucEquiv y) = N (nucEquiv x) (nucEquiv y)) :
    M = N := by
  ext x y
  simpa using h (nucEquiv.symm x) (nucEquiv.symm y)

theorem toLibMatrix_smul (c : ℝ)
    (M : Matrix CasterChallenge.Nucleotide CasterChallenge.Nucleotide ℝ) :
    toLibMatrix (c • M) = c • toLibMatrix M := by
  refine matrix_ext_nucEquiv fun x y => ?_
  simp [toLibMatrix_apply]

/-- Weights of the Challenge on single sites, read in the library. -/
def toLibWeight
    (w : CasterChallenge.Nucleotide → CasterChallenge.Nucleotide → CasterChallenge.Nucleotide →
      CasterChallenge.Nucleotide → ℝ) :
    Phylogenetics.Nucleotide → Phylogenetics.Nucleotide → Phylogenetics.Nucleotide →
      Phylogenetics.Nucleotide → ℝ :=
  fun xa xb xc xd => w (nucEquiv.symm xa) (nucEquiv.symm xb) (nucEquiv.symm xc) (nucEquiv.symm xd)

/-- Weights of the Challenge on pairs of sites, read in the library. -/
def toLibPairWeight
    (w : CasterChallenge.Nucleotide × CasterChallenge.Nucleotide →
      CasterChallenge.Nucleotide × CasterChallenge.Nucleotide →
      CasterChallenge.Nucleotide × CasterChallenge.Nucleotide →
      CasterChallenge.Nucleotide × CasterChallenge.Nucleotide → ℝ) :
    Phylogenetics.Nucleotide × Phylogenetics.Nucleotide →
      Phylogenetics.Nucleotide × Phylogenetics.Nucleotide →
      Phylogenetics.Nucleotide × Phylogenetics.Nucleotide →
      Phylogenetics.Nucleotide × Phylogenetics.Nucleotide → ℝ :=
  fun xa xb xc xd =>
    w (nucPairEquiv.symm xa) (nucPairEquiv.symm xb) (nucPairEquiv.symm xc) (nucPairEquiv.symm xd)

theorem toLibWeight_nucEquiv
    (w : CasterChallenge.Nucleotide → CasterChallenge.Nucleotide → CasterChallenge.Nucleotide →
      CasterChallenge.Nucleotide → ℝ) (xa xb xc xd : CasterChallenge.Nucleotide) :
    toLibWeight w (nucEquiv xa) (nucEquiv xb) (nucEquiv xc) (nucEquiv xd) = w xa xb xc xd := by
  simp [toLibWeight]

theorem toLibPairWeight_nucPairEquiv
    (w : CasterChallenge.Nucleotide × CasterChallenge.Nucleotide →
      CasterChallenge.Nucleotide × CasterChallenge.Nucleotide →
      CasterChallenge.Nucleotide × CasterChallenge.Nucleotide →
      CasterChallenge.Nucleotide × CasterChallenge.Nucleotide → ℝ)
    (xa xb xc xd : CasterChallenge.Nucleotide × CasterChallenge.Nucleotide) :
    toLibPairWeight w (nucPairEquiv xa) (nucPairEquiv xb) (nucPairEquiv xc) (nucPairEquiv xd) =
      w xa xb xc xd := by
  simp only [toLibPairWeight, Equiv.symm_apply_apply]

/-- The weights of `ac|bd` of the library are those of the Challenge. -/
theorem toLibWeight_toACBD
    (w : CasterChallenge.Nucleotide → CasterChallenge.Nucleotide → CasterChallenge.Nucleotide →
      CasterChallenge.Nucleotide → ℝ) :
    toLibWeight (CasterChallenge.toACBD w) = Caster.toACBD (toLibWeight w) := rfl

/-- The weights of `ad|bc` of the library are those of the Challenge. -/
theorem toLibWeight_toADBC
    (w : CasterChallenge.Nucleotide → CasterChallenge.Nucleotide → CasterChallenge.Nucleotide →
      CasterChallenge.Nucleotide → ℝ) :
    toLibWeight (CasterChallenge.toADBC w) = Caster.toADBC (toLibWeight w) := rfl

theorem toLibPairWeight_toACBD
    (w : CasterChallenge.Nucleotide × CasterChallenge.Nucleotide →
      CasterChallenge.Nucleotide × CasterChallenge.Nucleotide →
      CasterChallenge.Nucleotide × CasterChallenge.Nucleotide →
      CasterChallenge.Nucleotide × CasterChallenge.Nucleotide → ℝ) :
    toLibPairWeight (CasterChallenge.toACBD w) = Caster.toACBD (toLibPairWeight w) := rfl

theorem toLibPairWeight_toADBC
    (w : CasterChallenge.Nucleotide × CasterChallenge.Nucleotide →
      CasterChallenge.Nucleotide × CasterChallenge.Nucleotide →
      CasterChallenge.Nucleotide × CasterChallenge.Nucleotide →
      CasterChallenge.Nucleotide × CasterChallenge.Nucleotide → ℝ) :
    toLibPairWeight (CasterChallenge.toADBC w) = Caster.toADBC (toLibPairWeight w) := rfl

/-! ### Rate matrices -/

/-- A sum over the bases other than `x`, read on the library's bases. -/
private theorem sum_erase_nucEquiv (f : Phylogenetics.Nucleotide → ℝ)
    (x : CasterChallenge.Nucleotide) :
    ∑ z ∈ univ.erase (nucEquiv x), f z = ∑ z ∈ univ.erase x, f (nucEquiv z) := by
  rw [Finset.sum_erase_eq_sub (mem_univ _), Finset.sum_erase_eq_sub (mem_univ _),
    nucEquiv.sum_comp]

/-- The matrix with given off-diagonal entries and zero row sums, read on the library's bases. -/
theorem toLibMatrix_withDiagonal (q : CasterChallenge.Nucleotide → CasterChallenge.Nucleotide → ℝ) :
    toLibMatrix (CasterChallenge.withDiagonal q) =
      Phylogenetics.withDiagonal fun a b => q (nucEquiv.symm a) (nucEquiv.symm b) := by
  refine matrix_ext_nucEquiv fun x y => ?_
  rw [toLibMatrix_apply]
  simp only [CasterChallenge.withDiagonal, Phylogenetics.withDiagonal,
    EmbeddingLike.apply_eq_iff_eq, Equiv.symm_apply_apply, sum_erase_nucEquiv]

theorem jc69Rate_eq : toLibMatrix CasterChallenge.jc69Rate = Phylogenetics.jc69Rate := by
  refine matrix_ext_nucEquiv fun x y => ?_
  rw [toLibMatrix_apply]
  cases x <;> cases y <;> rfl

theorem f84Rate_eq (π : CasterChallenge.Nucleotide → ℝ) (κ : ℝ) :
    toLibMatrix (CasterChallenge.f84Rate π κ) = Phylogenetics.f84Rate (toLibFreq π) κ := by
  rw [CasterChallenge.f84Rate, Phylogenetics.f84Rate, toLibMatrix_smul, toLibMatrix_withDiagonal]
  congr 2
  funext a b
  cases a <;> cases b <;> rfl

theorem lm1Off_eq (π : CasterChallenge.Nucleotide → ℝ) (α β γ δ : ℝ)
    (a b : Phylogenetics.Nucleotide) :
    CasterChallenge.lm1Off π α β γ δ (nucEquiv.symm a) (nucEquiv.symm b) =
      Caster.lm1Off (toLibFreq π) α β γ δ a b := by
  cases a <;> cases b <;> rfl

theorem lm1Rate_eq (π : CasterChallenge.Nucleotide → ℝ) (α β γ δ : ℝ) :
    toLibMatrix (CasterChallenge.lm1Rate π α β γ δ) = Caster.lm1Rate (toLibFreq π) α β γ δ := by
  rw [CasterChallenge.lm1Rate, Caster.lm1Rate, toLibMatrix_withDiagonal]
  congr 1
  funext a b
  exact lm1Off_eq π α β γ δ a b

theorem lm2Rate_eq (π : CasterChallenge.Nucleotide → ℝ) (α β γ δ : ℝ) :
    toLibMatrix (CasterChallenge.lm2Rate π α β γ δ) = Caster.lm2Rate (toLibFreq π) α β γ δ := by
  refine matrix_ext_nucEquiv fun x y => ?_
  have h := congrFun (congrFun (lm1Rate_eq (π ∘ CasterChallenge.swapGT) α β γ δ)
    (nucEquiv (CasterChallenge.swapGT x))) (nucEquiv (CasterChallenge.swapGT y))
  rw [toLibMatrix_apply] at h
  rw [toLibMatrix_apply, CasterChallenge.lm2Rate, Caster.lm2Rate, h, toLibFreq_comp_swapGT,
    nucEquiv_swapGT, nucEquiv_swapGT]

theorem lm3Rate_eq (π : CasterChallenge.Nucleotide → ℝ) (α β γ δ : ℝ) :
    toLibMatrix (CasterChallenge.lm3Rate π α β γ δ) = Caster.lm3Rate (toLibFreq π) α β γ δ := by
  refine matrix_ext_nucEquiv fun x y => ?_
  have h := congrFun (congrFun (lm1Rate_eq (π ∘ CasterChallenge.swapGC) α β γ δ)
    (nucEquiv (CasterChallenge.swapGC x))) (nucEquiv (CasterChallenge.swapGC y))
  rw [toLibMatrix_apply] at h
  rw [toLibMatrix_apply, CasterChallenge.lm3Rate, Caster.lm3Rate, h, toLibFreq_comp_swapGC,
    nucEquiv_swapGC, nucEquiv_swapGC]

/-- Admissible LM1 parameters remain so on the library's bases. -/
theorem isLM1Param_toLibFreq {π : CasterChallenge.Nucleotide → ℝ} {α β γ δ : ℝ}
    (h : CasterChallenge.IsLM1Param π α β γ δ) : Caster.IsLM1Param (toLibFreq π) α β γ δ := by
  refine ⟨isPosDistribution_toLibFreq h.1, fun a b hab => ?_⟩
  rw [← lm1Off_eq]
  exact h.2 _ _ (nucEquiv.symm.injective.ne hab)

/-- **Reindexing commutes with the matrix exponential**: reindexing is a continuous algebra
equivalence. -/
theorem toLibMatrix_exp (M : Matrix CasterChallenge.Nucleotide CasterChallenge.Nucleotide ℝ)
    (ℓ : ℝ) : toLibMatrix (NormedSpace.exp (ℓ • M)) = NormedSpace.exp (ℓ • toLibMatrix M) := by
  open scoped Matrix.Norms.Operator in
  focus
    have hc : Continuous (Matrix.reindexAlgEquiv ℝ ℝ nucEquiv) := by
      rw [Matrix.coe_reindexAlgEquiv]
      exact continuous_id.matrix_reindex nucEquiv nucEquiv
    have h := NormedSpace.map_exp (Matrix.reindexAlgEquiv ℝ ℝ nucEquiv) hc (ℓ • M)
    rw [Matrix.coe_reindexAlgEquiv] at h
    convert h using 2
    all_goals first | exact (toLibMatrix_smul ℓ M).symm | rfl

/-- The transition matrices of the Challenge are those of the library. -/
theorem toLibMatrix_transition (Q : Matrix CasterChallenge.Nucleotide CasterChallenge.Nucleotide ℝ)
    (ℓ : ℝ) :
    toLibMatrix (CasterChallenge.transition Q ℓ) = Phylogenetics.transition (toLibMatrix Q) ℓ :=
  toLibMatrix_exp Q ℓ

/-! ### Weights -/

theorem jcWeight_eq (xa xb xc xd : CasterChallenge.Nucleotide) :
    CasterChallenge.jcWeight xa xb xc xd =
      Caster.jcWeight (nucEquiv xa) (nucEquiv xb) (nucEquiv xc) (nucEquiv xd) := by
  simp only [CasterChallenge.jcWeight, Caster.jcWeight, nucEquiv.injective.eq_iff, ne_eq]

theorem toLibWeight_jcWeight : toLibWeight CasterChallenge.jcWeight = Caster.jcWeight := by
  funext a b c d
  simp only [toLibWeight, CasterChallenge.jcWeight, Caster.jcWeight,
    EmbeddingLike.apply_eq_iff_eq, ne_eq]

theorem toLibWeight_jcWeightX (x : ℝ) :
    toLibWeight (CasterChallenge.jcWeightX x) = Caster.jcWeightX x := by
  funext a b c d
  simp only [toLibWeight, CasterChallenge.jcWeightX, Caster.jcWeightX,
    EmbeddingLike.apply_eq_iff_eq, ne_eq]

private theorem isR_iff (x : Phylogenetics.Nucleotide) :
    CasterChallenge.isR (nucEquiv.symm x) ↔ Caster.isR x := by
  simp only [CasterChallenge.isR, Caster.isR, isPurine_nucEquiv_symm]

private theorem isY_iff (x : Phylogenetics.Nucleotide) :
    CasterChallenge.isY (nucEquiv.symm x) ↔ Caster.isY x := by
  simp only [CasterChallenge.isY, Caster.isY, isPurine_nucEquiv_symm]

private theorem symm_eq_iff (x y : Phylogenetics.Nucleotide) :
    nucEquiv.symm x = nucEquiv.symm y ↔ x = y :=
  nucEquiv.symm.injective.eq_iff

theorem toLibWeight_f84Weight (π : CasterChallenge.Nucleotide → ℝ) :
    toLibWeight (CasterChallenge.f84Weight π) = Caster.f84Weight (toLibFreq π) := by
  funext a b c d
  simp only [toLibWeight, CasterChallenge.f84Weight, Caster.f84Weight,
    Finset.sum_pair (show CasterChallenge.Nucleotide.A ≠ .G by decide),
    Finset.sum_pair (show CasterChallenge.Nucleotide.C ≠ .T by decide),
    Finset.sum_pair (show Phylogenetics.Nucleotide.A ≠ .G by decide),
    Finset.sum_pair (show Phylogenetics.Nucleotide.C ≠ .T by decide)]
  simp only [isR_iff, isY_iff, ← nucEquiv_symm_A, ← nucEquiv_symm_G, ← nucEquiv_symm_C,
    ← nucEquiv_symm_T, symm_eq_iff, toLibFreq_apply, CasterChallenge.piR, CasterChallenge.piY,
    Phylogenetics.piR, Phylogenetics.piY]

theorem f84Weight_eq (π : CasterChallenge.Nucleotide → ℝ)
    (xa xb xc xd : CasterChallenge.Nucleotide) :
    CasterChallenge.f84Weight π xa xb xc xd =
      Caster.f84Weight (toLibFreq π) (nucEquiv xa) (nucEquiv xb) (nucEquiv xc) (nucEquiv xd) := by
  rw [← toLibWeight_f84Weight, toLibWeight_nucEquiv]

theorem toLibWeight_f84PrintedWeight (π : CasterChallenge.Nucleotide → ℝ) :
    toLibWeight (CasterChallenge.f84PrintedWeight π) = Caster.f84PrintedWeight (toLibFreq π) := by
  funext a b c d
  simp only [toLibWeight, CasterChallenge.f84PrintedWeight, Caster.f84PrintedWeight]
  simp only [isR_iff, isY_iff, symm_eq_iff, ← nucEquiv_symm_A, ← nucEquiv_symm_G,
    ← nucEquiv_symm_C, ← nucEquiv_symm_T, toLibFreq_apply]

theorem f84PrintedWeight_eq (π : CasterChallenge.Nucleotide → ℝ)
    (xa xb xc xd : CasterChallenge.Nucleotide) :
    CasterChallenge.f84PrintedWeight π xa xb xc xd =
      Caster.f84PrintedWeight (toLibFreq π) (nucEquiv xa) (nucEquiv xb) (nucEquiv xc)
        (nucEquiv xd) := by
  rw [← toLibWeight_f84PrintedWeight, toLibWeight_nucEquiv]

/-- The weights of CASTER-pair, for classes `κ` of the Challenge and `κ'` of the library that
agree through `nucEquiv`. -/
theorem toLibPairWeight_lmWeight {κ : CasterChallenge.Nucleotide → Bool}
    {κ' : Phylogenetics.Nucleotide → Bool} (hκ : ∀ x, κ (nucEquiv.symm x) = κ' x) (p : ℝ) :
    toLibPairWeight (CasterChallenge.lmWeight κ p) = Caster.lmWeight κ' p := by
  funext a b c d
  simp only [toLibPairWeight, CasterChallenge.lmWeight, Caster.lmWeight, Caster.differFst,
    Caster.differSnd, nucPairEquiv_symm_apply, hκ]

theorem toLibPairWeight_lm1Weight (π : CasterChallenge.Nucleotide → ℝ) :
    toLibPairWeight (CasterChallenge.lm1Weight π) = Caster.lm1Weight (toLibFreq π) :=
  toLibPairWeight_lmWeight (fun x => by cases x <;> rfl) _

theorem toLibPairWeight_lm2Weight (π : CasterChallenge.Nucleotide → ℝ) :
    toLibPairWeight (CasterChallenge.lm2Weight π) = Caster.lm2Weight (toLibFreq π) :=
  toLibPairWeight_lmWeight (fun x => by cases x <;> rfl) _

theorem toLibPairWeight_lm3Weight (π : CasterChallenge.Nucleotide → ℝ) :
    toLibPairWeight (CasterChallenge.lm3Weight π) = Caster.lm3Weight (toLibFreq π) :=
  toLibPairWeight_lmWeight (fun x => by cases x <;> rfl) _

/-! ### Laws on a quartet tree -/

/-- The pattern law on the quartet tree `ab|cd` is the library's. -/
theorem quartetPatternProb_eq (π : CasterChallenge.Nucleotide → ℝ)
    (Q : Matrix CasterChallenge.Nucleotide CasterChallenge.Nucleotide ℝ) (ℓa ℓb ℓc ℓd ℓx : ℝ)
    (xa xb xc xd : CasterChallenge.Nucleotide) :
    CasterChallenge.quartetPatternProb π Q ℓa ℓb ℓc ℓd ℓx xa xb xc xd =
      Phylogenetics.quartetPatternProb (toLibFreq π) (toLibMatrix Q) ℓa ℓb ℓc ℓd ℓx
        (nucEquiv xa) (nucEquiv xb) (nucEquiv xc) (nucEquiv xd) := by
  unfold CasterChallenge.quartetPatternProb Phylogenetics.quartetPatternProb
  refine Fintype.sum_equiv nucEquiv _ _ fun u => Fintype.sum_equiv nucEquiv _ _ fun v => ?_
  simp only [← toLibMatrix_transition, toLibMatrix_apply, toLibFreq_nucEquiv,
    CasterChallenge.transition]
  congr!

/-- The expected weight of a site on the gene tree `ab|cd` is the library's. -/
theorem expectedSiteWeight_eq (π : CasterChallenge.Nucleotide → ℝ)
    (Q : Matrix CasterChallenge.Nucleotide CasterChallenge.Nucleotide ℝ) (ℓa ℓb ℓc ℓd ℓx : ℝ)
    (w : CasterChallenge.Nucleotide → CasterChallenge.Nucleotide → CasterChallenge.Nucleotide →
      CasterChallenge.Nucleotide → ℝ) :
    CasterChallenge.expectedSiteWeight π Q ℓa ℓb ℓc ℓd ℓx w =
      Caster.expectedSiteWeight (toLibFreq π) (toLibMatrix Q) ℓa ℓb ℓc ℓd ℓx (toLibWeight w) := by
  unfold CasterChallenge.expectedSiteWeight Caster.expectedSiteWeight
  refine Fintype.sum_equiv nucEquiv _ _ fun xa => Fintype.sum_equiv nucEquiv _ _ fun xb =>
    Fintype.sum_equiv nucEquiv _ _ fun xc => Fintype.sum_equiv nucEquiv _ _ fun xd => ?_
  rw [quartetPatternProb_eq, toLibWeight_nucEquiv]

/-- The expected weight of a pair of sites on the gene tree `ab|cd` is the library's. -/
theorem expectedPairWeight_eq (π : CasterChallenge.Nucleotide → ℝ)
    (Q : Matrix CasterChallenge.Nucleotide CasterChallenge.Nucleotide ℝ) (ℓa ℓb ℓc ℓd ℓx : ℝ)
    (w : CasterChallenge.Nucleotide × CasterChallenge.Nucleotide →
      CasterChallenge.Nucleotide × CasterChallenge.Nucleotide →
      CasterChallenge.Nucleotide × CasterChallenge.Nucleotide →
      CasterChallenge.Nucleotide × CasterChallenge.Nucleotide → ℝ) :
    CasterChallenge.expectedPairWeight π Q ℓa ℓb ℓc ℓd ℓx w =
      Caster.expectedPairWeight (toLibFreq π) (toLibMatrix Q) ℓa ℓb ℓc ℓd ℓx
        (toLibPairWeight w) := by
  unfold CasterChallenge.expectedPairWeight Caster.expectedPairWeight
  refine Fintype.sum_equiv nucPairEquiv _ _ fun xa => Fintype.sum_equiv nucPairEquiv _ _ fun xb =>
    Fintype.sum_equiv nucPairEquiv _ _ fun xc => Fintype.sum_equiv nucPairEquiv _ _ fun xd => ?_
  rw [toLibPairWeight_nucPairEquiv, Phylogenetics.quartetPairProb, quartetPatternProb_eq,
    quartetPatternProb_eq]
  rfl

/-- The gap of fig. S1 on Felsenstein's zone tree is the library's. -/
theorem felsenstein_eq (x r : ℝ) : CasterChallenge.felsenstein x r = Caster.felsenstein x r := by
  simp only [CasterChallenge.felsenstein, Caster.felsenstein, expectedSiteWeight_eq,
    toLibFreq_uniformFreq, jc69Rate_eq, toLibWeight_toACBD, toLibWeight_jcWeightX]

/-- The gap of fig. S1 on Farris's zone tree is the library's. -/
theorem farris_eq (x r : ℝ) : CasterChallenge.farris x r = Caster.farris x r := by
  simp only [CasterChallenge.farris, Caster.farris, expectedSiteWeight_eq,
    toLibFreq_uniformFreq, jc69Rate_eq, toLibWeight_toACBD, toLibWeight_jcWeightX]

/-! ### Lumping -/

section Lumping

variable {α α' β : Type*} [Fintype α] [Fintype α'] [DecidableEq β]

/-- The probability of a path of blocks is unchanged by reindexing the states. -/
theorem pathProb_eq (e : α ≃ α') (P : Matrix α α ℝ) (π : α → ℝ) (κ : α → β) (n : ℕ)
    (b : Fin (n + 1) → β) :
    CasterChallenge.pathProb P π κ n b =
      External.KemenySnell1976.pathProb (Matrix.reindex e e P) (π ∘ e.symm) (κ ∘ e.symm) n b := by
  unfold CasterChallenge.pathProb External.KemenySnell1976.pathProb
  refine Fintype.sum_equiv (Equiv.piCongrRight fun _ => e) _ _ fun x => ?_
  simp only [Equiv.piCongrRight_apply, Function.comp_apply, Pi.map_apply, Equiv.symm_apply_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply]

/-- **Lumpability is unchanged by reindexing the states.** -/
theorem isLumpable_of (e : α ≃ α') {P : Matrix α α ℝ} {κ : α → β}
    (h : External.KemenySnell1976.IsLumpable (Matrix.reindex e e P) (κ ∘ e.symm)) :
    CasterChallenge.IsLumpable P κ := by
  obtain ⟨Pb, hPb⟩ := h
  refine ⟨Pb, fun π n b => ?_⟩
  rw [pathProb_eq e, hPb]
  congr 1
  rw [Finset.sum_filter, Finset.sum_filter]
  exact Fintype.sum_equiv e.symm _ _ fun x => by simp

/-- The probability of moving into a block is unchanged by reindexing the states. -/
theorem toBlock_eq (e : α ≃ α') (P : Matrix α α ℝ) (κ : α → β) (x : α) (B : β) :
    CasterChallenge.toBlock P κ x B =
      External.KemenySnell1976.toBlock (Matrix.reindex e e P) (κ ∘ e.symm) (e x) B := by
  unfold CasterChallenge.toBlock External.KemenySnell1976.toBlock
  rw [Finset.sum_filter, Finset.sum_filter]
  exact Fintype.sum_equiv e _ _ fun y => by simp

end Lumping

theorem classRY_comp : CasterChallenge.classRY ∘ nucEquiv.symm = Caster.classRY := by
  funext x
  cases x <;> rfl

theorem lumpedFreq_eq (π : CasterChallenge.Nucleotide → ℝ) :
    CasterChallenge.lumpedFreq π = Caster.lumpedFreq (toLibFreq π) := by
  funext u
  cases u <;> rfl

theorem lumpedRate_eq (π : CasterChallenge.Nucleotide → ℝ) (α β : ℝ) :
    CasterChallenge.lumpedRate π α β = Caster.lumpedRate (toLibFreq π) α β := rfl

end Caster.Bridge
