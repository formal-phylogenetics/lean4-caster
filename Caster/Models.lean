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

/-- **Remark 1** (`rem1`). When `β = 0`, LM1 reduces to TN93. -/
theorem remark1 (π : Nucleotide → ℝ) (α γ δ : ℝ) : lm1Rate π α 0 γ δ = tn93Rate π α γ δ := by
  sorry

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
  sorry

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
  sorry

/-- **Strongly two-lumpable chains lump** (`supp:lm23-lumpable`: "Analogous lemmas to Lemma 1 can be
proved for all strongly 2-lumpable models"): if the rate from a state into each class depends only
on the class of the state (`Q* c d` from class `c` into class `d`), then for every branch length the
transition matrix is lumpable, with the lumped transition matrix `exp (t Q*)`. -/
theorem lumpable_of_strongly {α : Type*} [Fintype α] [DecidableEq α] (Q : Matrix α α ℝ)
    (κ : α → Bool) (Qs : Matrix Bool Bool ℝ)
    (h : ∀ x c, ∑ y ∈ Finset.univ.filter (κ · = c), Q x y = Qs (κ x) c) (t : ℝ) :
    External.KemenySnell1976.IsLumpable (transition Q t) κ ∧
      ∀ x c, External.KemenySnell1976.toBlock (transition Q t) κ x c = transition Qs t (κ x) c := by
  sorry

/-! ### Parameters and inclusions -/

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
  sorry

/-- **The seven parameters of LM2 and LM3** (`main:lm-seven`): the same as for LM1, by relabelling. -/
theorem lm23_params :
    (∀ π π' : Nucleotide → ℝ, ∀ α β γ δ α' β' γ' δ' : ℝ,
      IsLM1Param (π ∘ swapGT) α β γ δ → IsLM1Param (π' ∘ swapGT) α' β' γ' δ' →
      lm2Rate π α β γ δ = lm2Rate π' α' β' γ' δ' →
        π = π' ∧ α = α' ∧ β = β' ∧ γ = γ' ∧ δ = δ') ∧
    (∀ π π' : Nucleotide → ℝ, ∀ α β γ δ α' β' γ' δ' : ℝ,
      IsLM1Param (π ∘ swapGC) α β γ δ → IsLM1Param (π' ∘ swapGC) α' β' γ' δ' →
      lm3Rate π α β γ δ = lm3Rate π' α' β' γ' δ' →
        π = π' ∧ α = α' ∧ β = β' ∧ γ = γ' ∧ δ = δ') := by
  sorry

/-- **LM1 is a special case of GTR** (`main:lm-seven`), with its own frequencies. -/
theorem isGTR_of_isLM1 {π : Nucleotide → ℝ} {Q : Matrix Nucleotide Nucleotide ℝ} (h : IsLM1 π Q) :
    IsGTR π Q := by
  sorry

/-- LM2 and LM3 are special cases of GTR (`main:lm-seven`). -/
theorem isGTR_of_isLM2 {π : Nucleotide → ℝ} {Q : Matrix Nucleotide Nucleotide ℝ} (h : IsLM2 π Q) :
    IsGTR π Q := by
  sorry

theorem isGTR_of_isLM3 {π : Nucleotide → ℝ} {Q : Matrix Nucleotide Nucleotide ℝ} (h : IsLM3 π Q) :
    IsGTR π Q := by
  sorry

/-- **TN93 is inside LM1** (`main:lm1-tn93`). -/
theorem isLM1_of_isTN93 {π : Nucleotide → ℝ} {Q : Matrix Nucleotide Nucleotide ℝ}
    (h : IsTN93 π Q) : IsLM1 π Q := by
  sorry

/-- **LM1 is larger than TN93** (`main:lm1-tn93`): an LM1 matrix that is no TN93 matrix. -/
theorem exists_isLM1_not_isTN93 :
    ∃ (π : Nucleotide → ℝ) (Q : Matrix Nucleotide Nucleotide ℝ), IsLM1 π Q ∧ ¬ IsTN93 π Q := by
  sorry

/-- F84 is a special case of TN93 (`main:lm1-tn93`: F84 is inside the models of CASTER-pair). -/
theorem isTN93_of_isF84 {π : Nucleotide → ℝ} {Q : Matrix Nucleotide Nucleotide ℝ}
    (h : IsF84 π Q) : IsTN93 π Q := by
  sorry

/-- JC69 is F84 with equal frequencies and `κ = 0`. -/
theorem isF84_of_isJC69 {Q : Matrix Nucleotide Nucleotide ℝ} (h : IsJC69 Q) :
    IsF84 uniformFreq Q := by
  sorry

/-- **F81 is a special case of all three LM models** (`main:f81-k81`). -/
theorem isLMi_of_isF81 {π : Nucleotide → ℝ} {Q : Matrix Nucleotide Nucleotide ℝ}
    (h : IsF81 π Q) : IsLM1 π Q ∧ IsLM2 π Q ∧ IsLM3 π Q := by
  sorry

/-- **K81 is a special case of all three LM models** (`main:f81-k81`). -/
theorem isLMi_of_isK81 {Q : Matrix Nucleotide Nucleotide ℝ} (h : IsK81 Q) :
    IsLM1 uniformFreq Q ∧ IsLM2 uniformFreq Q ∧ IsLM3 uniformFreq Q := by
  sorry

/-- Every LM model is a rate matrix, reversible with respect to its frequencies, which are
stationary. -/
theorem isRateMatrix_lm1 {π : Nucleotide → ℝ} {α β γ δ : ℝ} (h : IsLM1Param π α β γ δ) :
    IsRateMatrix (lm1Rate π α β γ δ) ∧ IsReversible π (lm1Rate π α β γ δ) ∧
      IsStationary π (lm1Rate π α β γ δ) := by
  sorry

end Caster
