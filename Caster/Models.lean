module

public import Caster.Foundations.Substitution
public import Caster.External.KemenySnell1976.Lumpability

/-!
# The Lumpable Markovian models (supplementary Materials and Methods, S3-S4)

Zhang, Nielsen, Mirarab (2025), supplementary materials, "Lumpable Markovian (LM) models of
substitution". LM1 is the rate matrix of eq. S1-S2, with the seven parameters
`π_A, π_C, π_G, α, β, γ, δ` (here `π` is the whole vector of frequencies, `π_T = 1 - π_A - π_C -
π_G`); LM2 swaps `G` and `T`, LM3 swaps `G` and `C`.

* `lm1Rate`, `lm2Rate`, `lm3Rate`, `IsLM1`, `IsLM2`, `IsLM3`.
* `remark1` (`rem1`): with `β = 0`, LM1 is TN93.
* `lemma1` (`lem1`): lumping LM1 into purines and pyrimidines gives a two-state chain with
  frequencies `Π*` and rates `Q*` (eq. S3), by Kemeny and Snell's Theorem 6.3.2.
* `lm23_lumpable` (`supp:lm23-lumpable`): the same for LM2 into `W = {A, T}`, `S = {C, G}` and LM3
  into `M = {A, C}`, `K = {G, T}`.
* `lm1_params` (`supp:lm1-params`): the seven parameters are free (the parametrization is
  injective), and fixing the overall rate removes one.
* `isGTR_of_isLM1`, `isLM1_of_isTN93`, `exists_isLM1_not_isTN93`, `isTN93_of_isF84`,
  `isF84_of_isJC69`, `isLMi_of_isF81`, `isLMi_of_isK81` (`main:lm-seven`, `main:lm1-tn93`,
  `main:f81-k81`): the inclusions between the models that the paper states.
-/

@[expose] public noncomputable section

open Finset NormedSpace Phylogenetics Phylogenetics.Nucleotide

namespace Caster

/-- `Ω` of eq. S2. -/
def lmOmega (π : Nucleotide → ℝ) : ℝ := 2 * (π A * π C - π G * π T) / (piR π * piY π)

/-- `Φ` of eq. S2. -/
def lmPhi (π : Nucleotide → ℝ) : ℝ := 2 * (π G * π C - π A * π T) / (piR π * piY π)

/-- The off-diagonal rates of LM1 (eq. S1), rows and columns in the order `A, G, C, T`. -/
def lm1Off (π : Nucleotide → ℝ) (α β γ δ : ℝ) : Nucleotide → Nucleotide → ℝ
  | A, G => π G * γ
  | A, C => π C * (α - β + lmOmega π * β)
  | A, T => π T * (α + β + lmPhi π * β)
  | G, A => π A * γ
  | G, C => π C * (α + β - lmPhi π * β)
  | G, T => π T * (α - β - lmOmega π * β)
  | C, A => π A * (α - β + lmOmega π * β)
  | C, G => π G * (α + β - lmPhi π * β)
  | C, T => π T * δ
  | T, A => π A * (α + β + lmPhi π * β)
  | T, G => π G * (α - β - lmOmega π * β)
  | T, C => π C * δ
  | _, _ => 0

/-- **LM1** (eq. S1). -/
def lm1Rate (π : Nucleotide → ℝ) (α β γ δ : ℝ) : Matrix Nucleotide Nucleotide ℝ :=
  withDiagonal (lm1Off π α β γ δ)

/-- The exchange of `G` and `T`. -/
def swapGT : Nucleotide → Nucleotide
  | G => T
  | T => G
  | x => x

/-- The exchange of `G` and `C`. -/
def swapGC : Nucleotide → Nucleotide
  | G => C
  | C => G
  | x => x

/-- **LM2**: LM1 with `G` and `T` exchanged. -/
def lm2Rate (π : Nucleotide → ℝ) (α β γ δ : ℝ) : Matrix Nucleotide Nucleotide ℝ :=
  fun x y => lm1Rate (π ∘ swapGT) α β γ δ (swapGT x) (swapGT y)

/-- **LM3**: LM1 with `G` and `C` exchanged. -/
def lm3Rate (π : Nucleotide → ℝ) (α β γ δ : ℝ) : Matrix Nucleotide Nucleotide ℝ :=
  fun x y => lm1Rate (π ∘ swapGC) α β γ δ (swapGC x) (swapGC y)

/-- The parameters of an LM1 rate matrix are admissible: positive frequencies and positive
off-diagonal rates. -/
def IsLM1Param (π : Nucleotide → ℝ) (α β γ δ : ℝ) : Prop :=
  IsPosDistribution π ∧ ∀ x y, x ≠ y → 0 < lm1Off π α β γ δ x y

/-- `Q` is an LM1 rate matrix with frequencies `π`. -/
def IsLM1 (π : Nucleotide → ℝ) (Q : Matrix Nucleotide Nucleotide ℝ) : Prop :=
  ∃ α β γ δ, IsLM1Param π α β γ δ ∧ Q = lm1Rate π α β γ δ

/-- `Q` is an LM2 rate matrix with frequencies `π`. -/
def IsLM2 (π : Nucleotide → ℝ) (Q : Matrix Nucleotide Nucleotide ℝ) : Prop :=
  ∃ α β γ δ, IsLM1Param (π ∘ swapGT) α β γ δ ∧ Q = lm2Rate π α β γ δ

/-- `Q` is an LM3 rate matrix with frequencies `π`. -/
def IsLM3 (π : Nucleotide → ℝ) (Q : Matrix Nucleotide Nucleotide ℝ) : Prop :=
  ∃ α β γ δ, IsLM1Param (π ∘ swapGC) α β γ δ ∧ Q = lm3Rate π α β γ δ

/-! ### Matrices with a prescribed diagonal, and relabelling -/

/-- A sum over the four nucleotides, term by term. -/
private theorem sum_nucleotide (f : Nucleotide → ℝ) : ∑ x, f x = f A + f G + f C + f T := by
  rw [show (univ : Finset Nucleotide) = {A, G, C, T} by ext x; cases x <;> simp]
  simp [add_assoc]

/-- Off the diagonal, `withDiagonal q` is `q`. -/
private theorem withDiagonal_of_ne (q : Nucleotide → Nucleotide → ℝ) {x y : Nucleotide}
    (h : x ≠ y) : withDiagonal q x y = q x y := by
  simp [withDiagonal, h]

/-- On the diagonal, `withDiagonal q x x = -∑_{z ≠ x} q x z`. -/
private theorem withDiagonal_self (q : Nucleotide → Nucleotide → ℝ) (x : Nucleotide) :
    withDiagonal q x x = -(∑ z, q x z - q x x) := by
  simp [withDiagonal, Finset.sum_erase_eq_sub]

/-- `withDiagonal q` depends only on the off-diagonal values of `q`. -/
private theorem withDiagonal_congr {q q' : Nucleotide → Nucleotide → ℝ}
    (h : ∀ x y, x ≠ y → q x y = q' x y) : withDiagonal q = withDiagonal q' := by
  ext x y
  by_cases hxy : x = y
  · subst hxy
    simp only [withDiagonal, ite_true]
    exact congrArg Neg.neg
      (Finset.sum_congr rfl fun z hz => h x z (Finset.ne_of_mem_erase hz).symm)
  · simp [withDiagonal, hxy, h x y hxy]

/-- The rows of `withDiagonal q` sum to zero. -/
private theorem withDiagonal_row_sum (q : Nucleotide → Nucleotide → ℝ) (x : Nucleotide) :
    ∑ y, withDiagonal q x y = 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
  simp only [withDiagonal, ite_true, neg_add_eq_zero]
  exact Finset.sum_congr rfl fun z hz => by simp [(Finset.ne_of_mem_erase hz).symm]

/-- Scaling the off-diagonal values scales the matrix. -/
private theorem withDiagonal_mul (c : ℝ) (q : Nucleotide → Nucleotide → ℝ) :
    withDiagonal (fun x y => c * q x y) = c • withDiagonal q := by
  ext x y
  by_cases hxy : x = y
  · subst hxy
    simp [withDiagonal, ← Finset.mul_sum]
    ring
  · simp [withDiagonal, hxy]

/-- Relabelling the states by an involution `σ` commutes with filling in the diagonal. -/
private theorem withDiagonal_relabel {σ : Nucleotide → Nucleotide} (hσ : Function.Involutive σ)
    (q : Nucleotide → Nucleotide → ℝ) (x y : Nucleotide) :
    withDiagonal q (σ x) (σ y) = withDiagonal (fun x y => q (σ x) (σ y)) x y := by
  by_cases hxy : x = y
  · subst hxy
    rw [withDiagonal_self, withDiagonal_self]
    have := Equiv.sum_comp (hσ.toPerm σ) (fun z => q (σ x) z)
    simp only [Function.Involutive.coe_toPerm] at this
    rw [this]
  · rw [withDiagonal_of_ne _ hxy, withDiagonal_of_ne _ (hσ.injective.ne hxy)]

/-- Exchanging `G` and `T` twice is the identity. -/
private theorem swapGT_involutive : Function.Involutive swapGT := fun x => by cases x <;> rfl

/-- Exchanging `G` and `C` twice is the identity. -/
private theorem swapGC_involutive : Function.Involutive swapGC := fun x => by cases x <;> rfl

/-- Relabelling the states of a positive distribution by an involution gives a positive
distribution. -/
private theorem isPosDistribution_comp {σ : Nucleotide → Nucleotide} (hσ : Function.Involutive σ)
    {π : Nucleotide → ℝ} (hπ : IsPosDistribution π) : IsPosDistribution (π ∘ σ) :=
  ⟨fun x => hπ.1 (σ x), (Equiv.sum_comp (hσ.toPerm σ) π).trans hπ.2⟩

/-- The purines of a positive distribution have positive frequency. -/
private theorem piR_pos {π : Nucleotide → ℝ} (hπ : IsPosDistribution π) : 0 < piR π :=
  add_pos (hπ.1 A) (hπ.1 G)

/-- The pyrimidines of a positive distribution have positive frequency. -/
private theorem piY_pos {π : Nucleotide → ℝ} (hπ : IsPosDistribution π) : 0 < piY π :=
  add_pos (hπ.1 C) (hπ.1 T)

/-- The matrix of LM1 relabelled by an involution `σ` (with frequencies `π ∘ σ`) is the matrix
with the relabelled off-diagonal rates. -/
private theorem lm1Rate_relabel {σ : Nucleotide → Nucleotide} (hσ : Function.Involutive σ)
    (π : Nucleotide → ℝ) (α β γ δ : ℝ) :
    (fun x y => lm1Rate (π ∘ σ) α β γ δ (σ x) (σ y)) =
      withDiagonal (fun x y => lm1Off (π ∘ σ) α β γ δ (σ x) (σ y)) := by
  funext x y
  exact withDiagonal_relabel hσ _ x y

/-- LM2 is the matrix with the off-diagonal rates of LM1 relabelled by the exchange of `G` and
`T`. -/
private theorem lm2Rate_eq (π : Nucleotide → ℝ) (α β γ δ : ℝ) :
    lm2Rate π α β γ δ =
      withDiagonal (fun x y => lm1Off (π ∘ swapGT) α β γ δ (swapGT x) (swapGT y)) :=
  lm1Rate_relabel swapGT_involutive π α β γ δ

/-- LM3 is the matrix with the off-diagonal rates of LM1 relabelled by the exchange of `G` and
`C`. -/
private theorem lm3Rate_eq (π : Nucleotide → ℝ) (α β γ δ : ℝ) :
    lm3Rate π α β γ δ =
      withDiagonal (fun x y => lm1Off (π ∘ swapGC) α β γ δ (swapGC x) (swapGC y)) :=
  lm1Rate_relabel swapGC_involutive π α β γ δ

/-- **Remark 1** (`rem1`). When `β = 0`, LM1 reduces to TN93. -/
theorem remark1 (π : Nucleotide → ℝ) (α γ δ : ℝ) : lm1Rate π α 0 γ δ = tn93Rate π α γ δ := by
  refine withDiagonal_congr fun x y hxy => ?_
  cases x <;> cases y <;> simp_all [lm1Off, Nucleotide.IsPurine]

/-! ### Lumping -/

/-- The two classes of LM1: purines and pyrimidines (`true` for `R`). -/
def classRY : Nucleotide → Bool := Nucleotide.IsPurine

/-- The class of LM2: `W = {A, T}` (`true`) and `S = {C, G}`. -/
def classWS : Nucleotide → Bool := fun x => (swapGT x).IsPurine

/-- The class of LM3: `M = {A, C}` (`true`) and `K = {G, T}`. -/
def classMK : Nucleotide → Bool := fun x => (swapGC x).IsPurine

/-- The lumped frequencies `Π*` of eq. S3, indexed by `true = R`, `false = Y`. -/
def lumpedFreq (π : Nucleotide → ℝ) : Bool → ℝ
  | true => piR π
  | false => piY π

/-- The lumped rate matrix `Q*` of eq. S3: from `R` to `Y` at rate
`(π_C + π_T) α + (π_A - π_G)(π_C - π_T)/(π_A + π_G) β`, from `Y` to `R` at rate
`(π_A + π_G) α + (π_A - π_G)(π_C - π_T)/(π_C + π_T) β`. -/
def lumpedRate (π : Nucleotide → ℝ) (α β : ℝ) : Matrix Bool Bool ℝ :=
  let rRY := piY π * α + (π A - π G) * (π C - π T) / piR π * β
  let rYR := piR π * α + (π A - π G) * (π C - π T) / piY π * β
  fun u v =>
    match u, v with
    | true, true => -rRY
    | true, false => rRY
    | false, true => rYR
    | false, false => -rYR

/-- The rate from `x` into the class `c` under `Q`. -/
def rateToClass (Q : Matrix Nucleotide Nucleotide ℝ) (κ : Nucleotide → Bool) (x : Nucleotide)
    (c : Bool) : ℝ :=
  ∑ y ∈ univ.filter (κ · = c), Q x y

/-- **Strongly two-lumpable chains lump** (`supp:lm23-lumpable`: "Analogous lemmas to Lemma 1 can be
proved for all strongly 2-lumpable models"): if the rate from a state into each class depends only
on the class of the state (`Q* c d` from class `c` into class `d`), then for every branch length the
transition matrix is lumpable, with the lumped transition matrix `exp (t Q*)`.

The matrix `V` of the indicators of the classes intertwines the two generators, `Q V = V Q*`, so
`exp (t Q) V = V exp (t Q*)`: the probability of moving from `x` into the class `c` is
`exp (t Q*) (κ x) c`, the same for all the states of a class, which is the condition of Kemeny and
Snell's Theorem 6.3.2. -/
theorem lumpable_of_strongly {α : Type*} [Fintype α] [DecidableEq α] (Q : Matrix α α ℝ)
    (κ : α → Bool) (Qs : Matrix Bool Bool ℝ)
    (h : ∀ x c, ∑ y ∈ Finset.univ.filter (κ · = c), Q x y = Qs (κ x) c) (t : ℝ) :
    External.KemenySnell1976.IsLumpable (transition Q t) κ ∧
      ∀ x c, External.KemenySnell1976.toBlock (transition Q t) κ x c = transition Qs t (κ x) c := by
  let V : Matrix α Bool ℝ := Matrix.of fun x c => if κ x = c then 1 else 0
  have hmulV : ∀ (P : Matrix α α ℝ) x c, (P * V) x c = ∑ y ∈ univ.filter (κ · = c), P x y :=
    fun P x c => by simp [V, Matrix.mul_apply, Finset.sum_filter]
  have hVmul : ∀ (P : Matrix Bool Bool ℝ) x c, (V * P) x c = P (κ x) c :=
    fun P x c => by simp [V, Matrix.mul_apply]
  have hV : Q * V = V * Qs := by
    ext x c
    rw [hmulV, hVmul, h]
  have hE := Matrix.exp_smul_mul_eq_mul_exp_smul hV t
  have hB : ∀ x c, External.KemenySnell1976.toBlock (transition Q t) κ x c =
      transition Qs t (κ x) c := fun x c => by
    have := congrFun (congrFun hE x) c
    rw [hmulV, hVmul] at this
    exact this
  refine ⟨(External.KemenySnell1976.theorem_6_3_2 _ _).2 fun x x' hxx' B => ?_, hB⟩
  rw [hB, hB, hxx']

/-- The row sums of LM1 into the purines and the pyrimidines (proof of Lemma 1, p. S25): the rate
from `A`, and the rate from `G`, into `Y` is the rate `R → Y` of `Q*`; the rate from `C`, and the
rate from `T`, into `R` is the rate `Y → R` of `Q*`; the rates into the own class are their
negatives, since the rows sum to zero. Only `π_R ≠ 0` and `π_Y ≠ 0` are used: the terms in `Ω` and
`Φ` combine as `π_C Ω + π_T Φ = 2 π_A (π_C - π_T) / π_R`, `π_C Φ + π_T Ω = 2 π_G (π_C - π_T) / π_R`,
`π_A Ω - π_G Φ = 2 π_C (π_A - π_G) / π_Y` and `π_A Φ - π_G Ω = -2 π_T (π_A - π_G) / π_Y`. -/
private theorem lm1_rateToClass {π : Nucleotide → ℝ} {α β γ δ : ℝ} (hR : piR π ≠ 0)
    (hY : piY π ≠ 0) (x : Nucleotide) (c : Bool) :
    rateToClass (lm1Rate π α β γ δ) classRY x c = lumpedRate π α β (classRY x) c := by
  unfold rateToClass
  rw [Finset.sum_filter, sum_nucleotide]
  simp only [piR, piY] at hR hY
  cases x <;> cases c <;>
    simp [classRY, Nucleotide.IsPurine, lm1Rate, withDiagonal_self, sum_nucleotide,
      withDiagonal_of_ne, lm1Off, lumpedRate, lmOmega, lmPhi, piR, piY] <;>
    field_simp <;> ring

/-- **Lemma 1** (`lem1`). Lumping the CTMC under LM1 into `R = {A, G}` and `Y = {C, T}` creates
a two-state CTMC with the frequencies `Π*` and the rates `Q*` of eq. S3: the rates from `A` and
from `G` into `Y` agree, as do those from `C` and from `T` into `R`, and they are the off-diagonal
entries of `Q*`; the transition matrix `exp (t Q)` is lumpable (Kemeny and Snell,
Theorem 6.3.2) with lumped transition matrix `exp (t Q*)`, for every branch length `t`; and `Π*`
is stationary for `Q*`. -/
theorem lemma1 {π : Nucleotide → ℝ} {α β γ δ : ℝ} (hπ : IsPosDistribution π) :
    (rateToClass (lm1Rate π α β γ δ) classRY A false =
        rateToClass (lm1Rate π α β γ δ) classRY G false ∧
      rateToClass (lm1Rate π α β γ δ) classRY C true =
        rateToClass (lm1Rate π α β γ δ) classRY T true) ∧
    rateToClass (lm1Rate π α β γ δ) classRY A false = lumpedRate π α β true false ∧
    rateToClass (lm1Rate π α β γ δ) classRY C true = lumpedRate π α β false true ∧
    (∀ t : ℝ, External.KemenySnell1976.IsLumpable (transition (lm1Rate π α β γ δ) t) classRY) ∧
    (∀ (t : ℝ) (x : Nucleotide) (c : Bool),
      External.KemenySnell1976.toBlock (transition (lm1Rate π α β γ δ) t) classRY x c =
        transition (lumpedRate π α β) t (classRY x) c) ∧
    IsStationary (lumpedFreq π) (lumpedRate π α β) := by
  have hR := (piR_pos hπ).ne'
  have hY := (piY_pos hπ).ne'
  have hrow := lm1_rateToClass (α := α) (β := β) (γ := γ) (δ := δ) hR hY
  have hlump := fun t => lumpable_of_strongly (lm1Rate π α β γ δ) classRY (lumpedRate π α β) hrow t
  refine ⟨⟨(hrow A false).trans (hrow G false).symm, (hrow C true).trans (hrow T true).symm⟩,
    hrow A false, hrow C true, fun t => (hlump t).1, fun t => (hlump t).2, ?_⟩
  intro v
  cases v <;> simp [lumpedFreq, lumpedRate] <;> field_simp <;> ring

/-- Relabelling the states by an involution `σ`: the rate from `x` into the class `c` of `κ ∘ σ`
under the relabelled matrix is the rate from `σ x` into the class `c` of `κ`. -/
private theorem rateToClass_relabel {σ : Nucleotide → Nucleotide} (hσ : Function.Involutive σ)
    (Q : Matrix Nucleotide Nucleotide ℝ) (κ : Nucleotide → Bool) (x : Nucleotide) (c : Bool) :
    ∑ y ∈ univ.filter (fun y => κ (σ y) = c), Q (σ x) (σ y) = rateToClass Q κ (σ x) c := by
  unfold rateToClass
  rw [Finset.sum_filter, Finset.sum_filter]
  exact Equiv.sum_comp (hσ.toPerm σ) (fun z => if κ z = c then Q (σ x) z else 0)

/-- **The analogous lemmas for LM2 and LM3** (`supp:lm23-lumpable`): LM2 lumps into
`W = {A, T}`, `S = {C, G}` and LM3 into `M = {A, C}`, `K = {G, T}`, with the lumped rates of LM1 at
the exchanged frequencies. -/
theorem lm23_lumpable {π : Nucleotide → ℝ} {α β γ δ : ℝ} (hπ : IsPosDistribution π) (t : ℝ) :
    External.KemenySnell1976.IsLumpable (transition (lm2Rate π α β γ δ) t) classWS ∧
    External.KemenySnell1976.IsLumpable (transition (lm3Rate π α β γ δ) t) classMK ∧
    (∀ x c, External.KemenySnell1976.toBlock (transition (lm2Rate π α β γ δ) t) classWS x c =
        transition (lumpedRate (π ∘ swapGT) α β) t (classWS x) c) ∧
    (∀ x c, External.KemenySnell1976.toBlock (transition (lm3Rate π α β γ δ) t) classMK x c =
        transition (lumpedRate (π ∘ swapGC) α β) t (classMK x) c) := by
  have h2 := lumpable_of_strongly (lm2Rate π α β γ δ) classWS (lumpedRate (π ∘ swapGT) α β)
    (fun x c => (rateToClass_relabel swapGT_involutive _ classRY x c).trans
      (lm1_rateToClass (piR_pos (isPosDistribution_comp swapGT_involutive hπ)).ne'
        (piY_pos (isPosDistribution_comp swapGT_involutive hπ)).ne' (swapGT x) c)) t
  have h3 := lumpable_of_strongly (lm3Rate π α β γ δ) classMK (lumpedRate (π ∘ swapGC) α β)
    (fun x c => (rateToClass_relabel swapGC_involutive _ classRY x c).trans
      (lm1_rateToClass (piR_pos (isPosDistribution_comp swapGC_involutive hπ)).ne'
        (piY_pos (isPosDistribution_comp swapGC_involutive hπ)).ne' (swapGC x) c)) t
  exact ⟨h2.1, h3.1, h2.2, h3.2⟩

/-! ### Parameters and inclusions -/

/-- The exchangeabilities of LM1, `q_xy = π_y s_xy`: `s_AG = γ`, `s_CT = δ`, `s_AC = α - β + Ω β`,
`s_AT = α + β + Φ β`, `s_GC = α + β - Φ β`, `s_GT = α - β - Ω β`, symmetric (`1` on the
diagonal, which plays no role). -/
private def lm1Exch (π : Nucleotide → ℝ) (α β γ δ : ℝ) : Nucleotide → Nucleotide → ℝ
  | A, G | G, A => γ
  | C, T | T, C => δ
  | A, C | C, A => α - β + lmOmega π * β
  | A, T | T, A => α + β + lmPhi π * β
  | G, C | C, G => α + β - lmPhi π * β
  | G, T | T, G => α - β - lmOmega π * β
  | _, _ => 1

/-- The exchangeabilities of LM1 are symmetric. -/
private theorem lm1Exch_symm (π : Nucleotide → ℝ) (α β γ δ : ℝ) (x y : Nucleotide) :
    lm1Exch π α β γ δ x y = lm1Exch π α β γ δ y x := by
  cases x <;> cases y <;> rfl

/-- Off the diagonal, the rates of LM1 are `q_xy = π_y s_xy`. -/
private theorem lm1Off_eq {π : Nucleotide → ℝ} {α β γ δ : ℝ} {x y : Nucleotide} (h : x ≠ y) :
    lm1Off π α β γ δ x y = π y * lm1Exch π α β γ δ x y := by
  cases x <;> cases y <;> first | rfl | exact absurd rfl h

/-- The exchangeabilities of admissible parameters are positive off the diagonal. -/
private theorem lm1Exch_pos {π : Nucleotide → ℝ} {α β γ δ : ℝ} (h : IsLM1Param π α β γ δ)
    {x y : Nucleotide} (hxy : x ≠ y) : 0 < lm1Exch π α β γ δ x y := by
  have := h.2 x y hxy
  rw [lm1Off_eq hxy] at this
  exact pos_of_mul_pos_right this (h.1.1 y).le

/-- The uniform distribution is a positive distribution. -/
private theorem isPosDistribution_uniformFreq : IsPosDistribution uniformFreq :=
  ⟨fun _ => by norm_num [uniformFreq], by rw [sum_nucleotide]; norm_num [uniformFreq]⟩

/-- With equal frequencies, `Ω = 0`. -/
private theorem lmOmega_uniformFreq : lmOmega uniformFreq = 0 := by
  simp [lmOmega, uniformFreq]

/-- With equal frequencies, `Φ = 0`. -/
private theorem lmPhi_uniformFreq : lmPhi uniformFreq = 0 := by
  simp [lmPhi, uniformFreq]

/-- **The seven parameters of LM1** (`supp:lm1-params`). With positive frequencies, the parameters
`(π, α, β, γ, δ)` are determined by the matrix (the parametrization is injective), and scaling
`α, β, γ, δ` scales the matrix, so that fixing the expected number of substitutions per unit length
removes one parameter. -/
theorem lm1_params :
    (∀ π π' : Nucleotide → ℝ, ∀ α β γ δ α' β' γ' δ' : ℝ,
      IsLM1Param π α β γ δ → IsLM1Param π' α' β' γ' δ' →
      lm1Rate π α β γ δ = lm1Rate π' α' β' γ' δ' →
        π = π' ∧ α = α' ∧ β = β' ∧ γ = γ' ∧ δ = δ') ∧
    ∀ (π : Nucleotide → ℝ) (α β γ δ c : ℝ),
      lm1Rate π (c * α) (c * β) (c * γ) (c * δ) = c • lm1Rate π α β γ δ := by
  refine ⟨fun π π' α β γ δ α' β' γ' δ' h h' heq => ?_, fun π α β γ δ c => ?_⟩
  · have e : ∀ x y, x ≠ y → lm1Off π α β γ δ x y = lm1Off π' α' β' γ' δ' x y := fun x y hxy => by
      have := congrFun (congrFun heq x) y
      simpa [lm1Rate, withDiagonal_of_ne _ hxy] using this
    have hAG := e A G (by decide)
    have hGA := e G A (by decide)
    have hAC := e A C (by decide)
    have hCA := e C A (by decide)
    have hCT := e C T (by decide)
    have hTC := e T C (by decide)
    have hAT := e A T (by decide)
    have hGC := e G C (by decide)
    have hGT := e G T (by decide)
    simp only [lm1Off] at hAG hGA hAC hCA hCT hTC hAT hGC hGT
    -- the frequencies, from the ratios `q_xy / q_yx = π_y / π_x`
    have hγ' : γ' ≠ 0 := by
      have := h'.2 A G (by decide); simp only [lm1Off] at this
      exact right_ne_zero_of_mul this.ne'
    have hδ' : δ' ≠ 0 := by
      have := h'.2 C T (by decide); simp only [lm1Off] at this
      exact right_ne_zero_of_mul this.ne'
    have hε' : α' - β' + lmOmega π' * β' ≠ 0 := by
      have := h'.2 A C (by decide); simp only [lm1Off] at this
      exact right_ne_zero_of_mul this.ne'
    have r1 : π G * π' A = π A * π' G :=
      mul_right_cancel₀ hγ' (by linear_combination π A * hAG - π G * hGA)
    have r2 : π C * π' A = π A * π' C :=
      mul_right_cancel₀ hε' (by linear_combination π A * hAC - π C * hCA)
    have r3 : π T * π' C = π C * π' T :=
      mul_right_cancel₀ hδ' (by linear_combination π C * hCT - π T * hTC)
    have hA := h.1.1 A
    have hC := h.1.1 C
    have r4 : π A * π' T = π T * π' A :=
      mul_left_cancel₀ hC.ne' (by linear_combination -π A * r3 - π T * r2)
    have s := h.1.2
    have s' := h'.1.2
    rw [sum_nucleotide] at s s'
    have pA : π' A = π A := by linear_combination -(π' A) * s + π A * s' + r1 + r2 - r4
    have pG : π' G = π G := mul_left_cancel₀ hA.ne' (by linear_combination -r1 + π G * pA)
    have pC : π' C = π C := mul_left_cancel₀ hA.ne' (by linear_combination -r2 + π C * pA)
    have pT : π' T = π T := mul_left_cancel₀ hA.ne' (by linear_combination r4 + π T * pA)
    have hπ : π = π' := by
      funext x
      cases x <;> simp [pA, pG, pC, pT]
    subst hπ
    -- `γ`, `δ` from `q_AG`, `q_CT`; `α ± β` from `q_AC / π_C + q_GT / π_T = 2 (α - β)` and
    -- `q_AT / π_T + q_GC / π_C = 2 (α + β)`
    have hG := h.1.1 G
    have hT := h.1.1 T
    have a1 := mul_left_cancel₀ hC.ne' hAC
    have a2 := mul_left_cancel₀ hT.ne' hGT
    have a3 := mul_left_cancel₀ hT.ne' hAT
    have a4 := mul_left_cancel₀ hC.ne' hGC
    refine ⟨rfl, by linarith, by linarith, mul_left_cancel₀ hG.ne' hAG,
      mul_left_cancel₀ hT.ne' hCT⟩
  · have hoff : lm1Off π (c * α) (c * β) (c * γ) (c * δ) = fun x y => c * lm1Off π α β γ δ x y := by
      funext x y
      cases x <;> cases y <;> simp [lm1Off] <;> ring
    rw [lm1Rate, hoff, withDiagonal_mul, lm1Rate]

/-- Injectivity of the parametrization of LM1 relabelled by an involution `σ`: a relabelled
matrix determines the LM1 matrix (relabel back), hence `π ∘ σ` and the rates by `lm1_params`, hence
`π`. -/
private theorem relabel_params {σ : Nucleotide → Nucleotide} (hσ : Function.Involutive σ)
    {π π' : Nucleotide → ℝ} {α β γ δ α' β' γ' δ' : ℝ}
    (h : IsLM1Param (π ∘ σ) α β γ δ) (h' : IsLM1Param (π' ∘ σ) α' β' γ' δ')
    (heq : (fun x y => lm1Rate (π ∘ σ) α β γ δ (σ x) (σ y)) =
      fun x y => lm1Rate (π' ∘ σ) α' β' γ' δ' (σ x) (σ y)) :
    π = π' ∧ α = α' ∧ β = β' ∧ γ = γ' ∧ δ = δ' := by
  have heq' : lm1Rate (π ∘ σ) α β γ δ = lm1Rate (π' ∘ σ) α' β' γ' δ' := by
    ext x y
    have := congrFun (congrFun heq (σ x)) (σ y)
    simpa [hσ x, hσ y] using this
  obtain ⟨hp, rest⟩ := lm1_params.1 _ _ _ _ _ _ _ _ _ _ h h' heq'
  refine ⟨funext fun x => ?_, rest⟩
  simpa [hσ x] using congrFun hp (σ x)

/-- **The seven parameters of LM2 and LM3** (`main:lm-seven`): the same as for LM1, by relabelling. -/
theorem lm23_params :
    (∀ π π' : Nucleotide → ℝ, ∀ α β γ δ α' β' γ' δ' : ℝ,
      IsLM1Param (π ∘ swapGT) α β γ δ → IsLM1Param (π' ∘ swapGT) α' β' γ' δ' →
      lm2Rate π α β γ δ = lm2Rate π' α' β' γ' δ' →
        π = π' ∧ α = α' ∧ β = β' ∧ γ = γ' ∧ δ = δ') ∧
    (∀ π π' : Nucleotide → ℝ, ∀ α β γ δ α' β' γ' δ' : ℝ,
      IsLM1Param (π ∘ swapGC) α β γ δ → IsLM1Param (π' ∘ swapGC) α' β' γ' δ' →
      lm3Rate π α β γ δ = lm3Rate π' α' β' γ' δ' →
        π = π' ∧ α = α' ∧ β = β' ∧ γ = γ' ∧ δ = δ') :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ h h' heq => relabel_params swapGT_involutive h h' heq,
    fun _ _ _ _ _ _ _ _ _ _ h h' heq => relabel_params swapGC_involutive h h' heq⟩

/-- LM1 relabelled by an involution `σ` is GTR, with the relabelled exchangeabilities of LM1. -/
private theorem isGTR_relabel {σ : Nucleotide → Nucleotide} (hσ : Function.Involutive σ)
    {π : Nucleotide → ℝ} {α β γ δ : ℝ} (h : IsLM1Param (π ∘ σ) α β γ δ) :
    IsGTR π (fun x y => lm1Rate (π ∘ σ) α β γ δ (σ x) (σ y)) := by
  have hπ : IsPosDistribution π := by
    have := isPosDistribution_comp hσ h.1
    rwa [Function.comp_assoc, hσ.comp_self, Function.comp_id] at this
  refine ⟨hπ, fun x y => lm1Exch (π ∘ σ) α β γ δ (σ x) (σ y), fun x y => lm1Exch_symm _ _ _ _ _ _ _,
    fun x y hxy => lm1Exch_pos h (hσ.injective.ne hxy), ?_⟩
  rw [lm1Rate_relabel hσ]
  refine withDiagonal_congr fun x y hxy => ?_
  rw [lm1Off_eq (hσ.injective.ne hxy)]
  simp [hσ y]

/-- **LM1 is a special case of GTR** (`main:lm-seven`), with its own frequencies. -/
theorem isGTR_of_isLM1 {π : Nucleotide → ℝ} {Q : Matrix Nucleotide Nucleotide ℝ} (h : IsLM1 π Q) :
    IsGTR π Q := by
  obtain ⟨α, β, γ, δ, hp, rfl⟩ := h
  exact isGTR_relabel (σ := id) (fun _ => rfl) hp

/-- LM2 and LM3 are special cases of GTR (`main:lm-seven`). -/
theorem isGTR_of_isLM2 {π : Nucleotide → ℝ} {Q : Matrix Nucleotide Nucleotide ℝ} (h : IsLM2 π Q) :
    IsGTR π Q := by
  obtain ⟨α, β, γ, δ, hp, rfl⟩ := h
  exact isGTR_relabel swapGT_involutive hp

theorem isGTR_of_isLM3 {π : Nucleotide → ℝ} {Q : Matrix Nucleotide Nucleotide ℝ} (h : IsLM3 π Q) :
    IsGTR π Q := by
  obtain ⟨α, β, γ, δ, hp, rfl⟩ := h
  exact isGTR_relabel swapGC_involutive hp

/-- **TN93 is inside LM1** (`main:lm1-tn93`). -/
theorem isLM1_of_isTN93 {π : Nucleotide → ℝ} {Q : Matrix Nucleotide Nucleotide ℝ}
    (h : IsTN93 π Q) : IsLM1 π Q := by
  obtain ⟨hπ, α, γ, δ, hα, hγ, hδ, rfl⟩ := h
  refine ⟨α, 0, γ, δ, ⟨hπ, fun x y hxy => ?_⟩, (remark1 π α γ δ).symm⟩
  have := hπ.1
  cases x <;> cases y <;> simp_all [lm1Off]

/-- **LM1 is larger than TN93** (`main:lm1-tn93`): an LM1 matrix that is no TN93 matrix. -/
theorem exists_isLM1_not_isTN93 :
    ∃ (π : Nucleotide → ℝ) (Q : Matrix Nucleotide Nucleotide ℝ), IsLM1 π Q ∧ ¬ IsTN93 π Q := by
  -- equal frequencies, `α = 2`, `β = 1`, `γ = δ = 1`: the rates from `A` to `C` and to `T` are
  -- `1/4` and `3/4`, while TN93 gives every transversion from `A` the same rate `α' / 4`
  refine ⟨uniformFreq, lm1Rate uniformFreq 2 1 1 1,
    ⟨2, 1, 1, 1, ⟨isPosDistribution_uniformFreq, fun x y hxy => ?_⟩, rfl⟩, ?_⟩
  · cases x <;> cases y <;>
      simp_all [lm1Off, lmOmega_uniformFreq, lmPhi_uniformFreq, uniformFreq] <;> norm_num
  · rintro ⟨-, α', γ', δ', -, -, -, h⟩
    have h1 := congrFun (congrFun h A) C
    have h2 := congrFun (congrFun h A) T
    simp [lm1Rate, tn93Rate, withDiagonal, lm1Off, lmOmega_uniformFreq, lmPhi_uniformFreq,
      uniformFreq, Nucleotide.IsPurine] at h1 h2
    linarith

/-- F84 at a positive overall rate `μ` is TN93, with `α = μ λ`, `γ = μ λ (κ / π_R + 1)` and
`δ = μ λ (κ / π_Y + 1)`; the normalization `λ` is positive, since `1 - ∑ π_x² > 0` and `κ ≥ 0`. -/
private theorem f84_smul_isTN93 {π : Nucleotide → ℝ} {κ μ : ℝ} (hπ : IsPosDistribution π)
    (hκ : 0 ≤ κ) (hμ : 0 < μ) : IsTN93 π (μ • f84Rate π κ) := by
  have hR := piR_pos hπ
  have hY := piY_pos hπ
  have hA := hπ.1 A
  have hG := hπ.1 G
  have hC := hπ.1 C
  have hT := hπ.1 T
  have hs := hπ.2
  rw [sum_nucleotide] at hs
  -- `1 - ∑ π_x² = 2 ∑_{x < y} π_x π_y > 0`, so the normalization `λ` is positive
  have h2 : 0 < 1 - π A ^ 2 - π G ^ 2 - π C ^ 2 - π T ^ 2 := by
    nlinarith [mul_pos hA hG, mul_pos hA hC, mul_pos hA hT, mul_pos hG hC, mul_pos hG hT,
      mul_pos hC hT]
  have hlam : 0 < f84Lambda π κ := by
    unfold f84Lambda
    refine div_pos (mul_pos hR hY) (add_pos_of_pos_of_nonneg (by positivity) ?_)
    unfold piR piY
    positivity
  refine ⟨hπ, μ * f84Lambda π κ, μ * f84Lambda π κ * (κ / piR π + 1),
    μ * f84Lambda π κ * (κ / piY π + 1), by positivity, by positivity, by positivity, ?_⟩
  rw [f84Rate, smul_smul, ← withDiagonal_mul]
  refine withDiagonal_congr fun x y hxy => ?_
  cases x <;> cases y <;> simp_all [Nucleotide.IsPurine] <;> ring

/-- F84 is a special case of TN93 (`main:lm1-tn93`: F84 is inside the models of CASTER-pair). -/
theorem isTN93_of_isF84 {π : Nucleotide → ℝ} {Q : Matrix Nucleotide Nucleotide ℝ}
    (h : IsF84 π Q) : IsTN93 π Q := by
  obtain ⟨hπ, κ, μ, hκ, hμ, rfl⟩ := h
  exact f84_smul_isTN93 hπ hκ hμ

/-- With equal frequencies and `κ = 0`, the normalization of F84 is `λ = 4/3` and F84 is JC69:
off-diagonal rates `λ / 4 = 1/3`, diagonal `-3 λ / 4 = -1`. -/
private theorem jc69Rate_eq_f84Rate : jc69Rate = f84Rate uniformFreq 0 := by
  have hcard : Fintype.card Nucleotide = 4 := rfl
  ext x y
  cases x <;> cases y <;>
    simp [jc69Rate, f84Rate, f84Lambda, withDiagonal_self, withDiagonal_of_ne, hcard,
      uniformFreq, piR, piY, Nucleotide.IsPurine] <;> norm_num

/-- JC69 is F84 with equal frequencies and `κ = 0`. -/
theorem isF84_of_isJC69 {Q : Matrix Nucleotide Nucleotide ℝ} (h : IsJC69 Q) :
    IsF84 uniformFreq Q := by
  obtain ⟨μ, hμ, rfl⟩ := h
  exact ⟨isPosDistribution_uniformFreq, 0, μ, le_rfl, hμ, by rw [jc69Rate_eq_f84Rate]⟩

/-- **F81 is a special case of all three LM models** (`main:f81-k81`). -/
theorem isLMi_of_isF81 {π : Nucleotide → ℝ} {Q : Matrix Nucleotide Nucleotide ℝ}
    (h : IsF81 π Q) : IsLM1 π Q ∧ IsLM2 π Q ∧ IsLM3 π Q := by
  obtain ⟨hπ, μ, hμ, rfl⟩ := h
  -- `β = 0`, `α = γ = δ = μ`: every off-diagonal rate of LM1 is `μ π_y`
  have hoff : ∀ (π : Nucleotide → ℝ) (x y : Nucleotide), x ≠ y → lm1Off π μ 0 μ μ x y = μ * π y :=
    fun π x y hxy => by cases x <;> cases y <;> simp_all [lm1Off, mul_comm]
  have hpar : ∀ π, IsPosDistribution π → IsLM1Param π μ 0 μ μ := fun π hπ =>
    ⟨hπ, fun x y hxy => by rw [hoff π x y hxy]; exact mul_pos hμ (hπ.1 y)⟩
  refine ⟨⟨μ, 0, μ, μ, hpar π hπ, withDiagonal_congr fun x y hxy => (hoff π x y hxy).symm⟩,
    ⟨μ, 0, μ, μ, hpar _ (isPosDistribution_comp swapGT_involutive hπ), ?_⟩,
    ⟨μ, 0, μ, μ, hpar _ (isPosDistribution_comp swapGC_involutive hπ), ?_⟩⟩
  · rw [lm2Rate_eq]
    refine withDiagonal_congr fun x y hxy => ?_
    rw [hoff _ _ _ (swapGT_involutive.injective.ne hxy)]
    simp [swapGT_involutive y]
  · rw [lm3Rate_eq]
    refine withDiagonal_congr fun x y hxy => ?_
    rw [hoff _ _ _ (swapGC_involutive.injective.ne hxy)]
    simp [swapGC_involutive y]

/-- **K81 is a special case of all three LM models** (`main:f81-k81`). -/
theorem isLMi_of_isK81 {Q : Matrix Nucleotide Nucleotide ℝ} (h : IsK81 Q) :
    IsLM1 uniformFreq Q ∧ IsLM2 uniformFreq Q ∧ IsLM3 uniformFreq Q := by
  obtain ⟨a, b, c, ha, hb, hc, rfl⟩ := h
  have hGT : uniformFreq ∘ swapGT = uniformFreq := rfl
  have hGC : uniformFreq ∘ swapGC = uniformFreq := rfl
  -- with equal frequencies `Ω = Φ = 0`, and the rates of LM1 are `γ / 4` (`A ↔ G`), `δ / 4`
  -- (`C ↔ T`), `(α - β) / 4` (`A ↔ C`, `G ↔ T`) and `(α + β) / 4` (`A ↔ T`, `G ↔ C`)
  refine ⟨⟨2 * (b + c), 2 * (c - b), 4 * a, 4 * a,
      ⟨isPosDistribution_uniformFreq, fun x y hxy => ?_⟩, ?_⟩,
    ⟨2 * (a + b), 2 * (a - b), 4 * c, 4 * c,
      ⟨hGT ▸ isPosDistribution_uniformFreq, fun x y hxy => ?_⟩, ?_⟩,
    ⟨2 * (a + c), 2 * (c - a), 4 * b, 4 * b,
      ⟨hGC ▸ isPosDistribution_uniformFreq, fun x y hxy => ?_⟩, ?_⟩⟩
  · cases x <;> cases y <;>
      simp_all [lm1Off, lmOmega_uniformFreq, lmPhi_uniformFreq, uniformFreq] <;> linarith
  · refine withDiagonal_congr fun x y hxy => ?_
    cases x <;> cases y <;>
      simp_all [lm1Off, lmOmega_uniformFreq, lmPhi_uniformFreq, uniformFreq] <;> ring
  · rw [hGT]
    cases x <;> cases y <;>
      simp_all [lm1Off, lmOmega_uniformFreq, lmPhi_uniformFreq, uniformFreq] <;> linarith
  · rw [lm2Rate_eq, hGT]
    refine withDiagonal_congr fun x y hxy => ?_
    cases x <;> cases y <;>
      simp_all [lm1Off, swapGT, lmOmega_uniformFreq, lmPhi_uniformFreq, uniformFreq] <;> ring
  · rw [hGC]
    cases x <;> cases y <;>
      simp_all [lm1Off, lmOmega_uniformFreq, lmPhi_uniformFreq, uniformFreq] <;> linarith
  · rw [lm3Rate_eq, hGC]
    refine withDiagonal_congr fun x y hxy => ?_
    cases x <;> cases y <;>
      simp_all [lm1Off, swapGC, lmOmega_uniformFreq, lmPhi_uniformFreq, uniformFreq] <;> ring

/-- Every LM model is a rate matrix, reversible with respect to its frequencies, which are
stationary. -/
theorem isRateMatrix_lm1 {π : Nucleotide → ℝ} {α β γ δ : ℝ} (h : IsLM1Param π α β γ δ) :
    IsRateMatrix (lm1Rate π α β γ δ) ∧ IsReversible π (lm1Rate π α β γ δ) ∧
      IsStationary π (lm1Rate π α β γ δ) := by
  -- detailed balance from the symmetry of the exchangeabilities, and stationarity from detailed
  -- balance and the zero row sums
  have hrev : IsReversible π (lm1Rate π α β γ δ) := by
    intro x y
    by_cases hxy : x = y
    · subst hxy; rfl
    · rw [lm1Rate, withDiagonal_of_ne _ hxy, withDiagonal_of_ne _ (Ne.symm hxy), lm1Off_eq hxy,
        lm1Off_eq (Ne.symm hxy), lm1Exch_symm]
      ring
  refine ⟨⟨fun x y hxy => ?_, fun x => withDiagonal_row_sum _ x⟩, hrev, fun y => ?_⟩
  · rw [lm1Rate, withDiagonal_of_ne _ hxy]
    exact (h.2 x y hxy).le
  · calc ∑ x, π x * lm1Rate π α β γ δ x y = ∑ x, π y * lm1Rate π α β γ δ y x :=
          Finset.sum_congr rfl fun x _ => hrev x y
      _ = π y * ∑ x, lm1Rate π α β γ δ y x := (Finset.mul_sum _ _ _).symm
      _ = 0 := by rw [lm1Rate, withDiagonal_row_sum, mul_zero]

end Caster
