module

public import Caster.Weights
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Proposition 2: expected weights on one gene tree

Zhang, Nielsen, Mirarab (2025), supplementary Proposition 2 (eq. S21) and its proof (eq. S22-S48).
For a gene tree with unrooted topology `ab|cd`, pendant lengths `ℓa, ℓb, ℓc, ℓd` and internal
length `ℓx` (in substitution units), the expected weight of `ab|cd` exceeds those of `ac|bd` and
`ad|bc`, which are equal, by `γ e^{-α (ℓa + ℓb + ℓc + ℓd)} (1 - e^{-β ℓx})`, with constants
`α, β, γ > 0` of the substitution model.

* `expectedSiteWeight`, `expectedPairWeight`: the expectation of a weight under eq. S24, for one
  site and for a pair of independent sites.
* `prop2_jc69`: JC69 (eq. S22-S30) with `α = β = 4/3`, `γ = 3/4`; `eq_S30`: the gap of the
  representative patterns of eq. S28-S29, `1/8 e^{-4/3 Σℓ}(1 - e^{-4/3 ℓx})`, which eq. S30 states
  as the gap of the whole expectation (E2).
* `prop2_f84`: F84 (eq. S31-S35) with `α = λ(1 + κ)`, `β = λ`, `γ = 8 π_A π_C π_G π_T π_R π_Y`;
  `eq_S33`: the gap of the representative weights of p. S37 (`χ = A`, `ψ = C`),
  `2 π_A π_C π_G π_T π_R π_Y e^{-λ(1+κ)Σℓ}(1 - e^{-λ ℓx})`, which eq. S33 states as the gap of the
  whole expectation (E3).
* `prop2_lm1` (eq. S36-S46): LM1 with `α = λ`, `β = 2λ`, `γ = 8 π_R² π_Y²`, where `λ` is the total
  rate of the lumped two-state chain of Lemma 1; `eq_S44`, `eq_S45`: the expected weights
  themselves; `lumpedPair_eq_coupled` (eq. S47): the classes of a pair of sites follow the chain
  on `RR, RY, YR, YY`; `prop2_lm1_coupled` (eq. S48): the gap of the expected pair weights through
  that chain.
* `prop2_lm2`, `prop2_lm3`: LM2 and LM3, by relabelling.
* `prop2_site`, `prop2_pair` (`prop2`, `eq:S17`): the statement of the paper, for each of the
  models: constants `α, β, γ > 0` such that the excess is `P(Σℓ) Q(ℓx)` with
  `P(x) = γ e^{-αx}` and `Q(x) = 1 - e^{-βx}`.

The proofs follow the supplement; they differ from it only in the factors of E2 and E3.

* The transition matrices have closed forms (eq. S22 for JC69, eq. S34-S35 for F84, eq. S36 and
  eq. S47 for the chains of the classes), obtained from the rate matrices by the uniqueness of the
  solution of the forward equation (`Matrix.exp_smul_eq_of_hasDerivAt`).
* JC69: the expected weights are sums of pattern probabilities (eq. S25-S26, S28-S29). Relabelling
  the bases leaves the JC69 pattern law unchanged, so every term equals its representative
  (eq. S27), and the gap of the representative patterns follows from eq. S22 (eq. S30). Counting
  the ordered pairs and triples of distinct bases makes the gap of the weights of Fig. 1C six times
  that of the representative patterns, which eq. S30 states as the whole gap (E2).
* F84: the weights of eq. S31 are the sum of the pieces of the purines `χ` and the pyrimidines `ψ`.
  Relabelling the bases and the frequencies together maps each piece to the representative piece
  of p. S37 (`χ = a`, `ψ = c`) at relabelled frequencies, and the gap of eq. S33 does not change
  under these relabellings, so the gap of the weights is four times that of eq. S33, which the
  paper states as the whole gap (E3). The gap of eq. S33 is computed through the two cherries `ab`
  and `cd`, as a sum over the states `u`, `v` of the two internal nodes.
* LM1 (eq. S36-S46): the classes `R`, `Y` evolve as the two-state chain of Lemma 1, the two sites
  of a pair are independent, and the classes at two leaves differ with probability
  `2 π_R π_Y (1 - e^{-λ d})` for the length `d` of the path between them; the pair of classes is
  the chain of eq. S47 on `RR, RY, YR, YY` (eq. S47-S48). LM2 and LM3 are LM1 with the bases
  relabelled (`G ↔ T`, `G ↔ C`), and the pattern law and the weights relabel together.
* `prop2_jc69_of_lumpings` proves the JC69 gap by lean4-aster's argument instead: up to the
  patterns of four distinct bases, the weights of Fig. 1C are a sum of weights of the form of
  eq. S9 at equal frequencies, one for each way to lump the bases into two pairs.

The closed forms of the F84 and JC69 transition probabilities and the computations of the expected
weights are adapted from Aster/External/Zhang2025 of lean4-aster (commit 8aff3af, Apache-2.0).
-/

@[expose] public noncomputable section

open Finset Phylogenetics Phylogenetics.Nucleotide

namespace Caster

/-- The expected weight of one site on the gene tree `ab|cd` (eq. S24, S25). -/
def expectedSiteWeight (π : Nucleotide → ℝ) (Q : Matrix Nucleotide Nucleotide ℝ)
    (ℓa ℓb ℓc ℓd ℓx : ℝ) (w : Nucleotide → Nucleotide → Nucleotide → Nucleotide → ℝ) : ℝ :=
  ∑ xa, ∑ xb, ∑ xc, ∑ xd, quartetPatternProb π Q ℓa ℓb ℓc ℓd ℓx xa xb xc xd * w xa xb xc xd

/-- The expected weight of a pair of sites, evolving independently on the gene tree `ab|cd`. -/
def expectedPairWeight (π : Nucleotide → ℝ) (Q : Matrix Nucleotide Nucleotide ℝ)
    (ℓa ℓb ℓc ℓd ℓx : ℝ)
    (w : Nucleotide × Nucleotide → Nucleotide × Nucleotide → Nucleotide × Nucleotide →
      Nucleotide × Nucleotide → ℝ) : ℝ :=
  ∑ xa, ∑ xb, ∑ xc, ∑ xd, quartetPairProb π Q ℓa ℓb ℓc ℓd ℓx xa xb xc xd * w xa xb xc xd

/-! ### The expected weight as a sum over the internal nodes -/

/-- A sum over the four nucleotides. -/
private theorem prop2_sum4 {M : Type*} [AddCommMonoid M] (f : Nucleotide → M) :
    ∑ x, f x = f A + f G + f C + f T := by
  rw [show (univ : Finset Nucleotide) = {A, G, C, T} from rfl, sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_singleton, add_assoc, add_assoc]

/-- The expected weight of one site on the gene tree `ab|cd` (eq. S24, S25) when the transition
probabilities along a branch of length `ℓ` are `P ℓ`. -/
private def prop2_E (π : Nucleotide → ℝ) (P : ℝ → Nucleotide → Nucleotide → ℝ)
    (ℓa ℓb ℓc ℓd ℓx : ℝ) (w : Nucleotide → Nucleotide → Nucleotide → Nucleotide → ℝ) : ℝ :=
  ∑ xa, ∑ xb, ∑ xc, ∑ xd,
    (∑ u, ∑ v, π u * P ℓa u xa * P ℓb u xb * P ℓx u v * P ℓc v xc * P ℓd v xd) * w xa xb xc xd

/-- The expected weight under a rate matrix whose transition matrix along a branch of length `ℓ`
is `P (c ℓ)`. -/
private theorem prop2_E_of {π : Nucleotide → ℝ} {Q : Matrix Nucleotide Nucleotide ℝ}
    {P : ℝ → Nucleotide → Nucleotide → ℝ} {c : ℝ}
    (hQ : ∀ ℓ x y, transition Q ℓ x y = P (c * ℓ) x y) (ℓa ℓb ℓc ℓd ℓx : ℝ)
    (w : Nucleotide → Nucleotide → Nucleotide → Nucleotide → ℝ) :
    expectedSiteWeight π Q ℓa ℓb ℓc ℓd ℓx w =
      prop2_E π P (c * ℓa) (c * ℓb) (c * ℓc) (c * ℓd) (c * ℓx) w := by
  simp only [expectedSiteWeight, quartetPatternProb, prop2_E, hQ]

/-- Moving one sum inside two. -/
private theorem prop2_sum_comm_three (F : Nucleotide → Nucleotide → Nucleotide → ℝ) :
    ∑ d, ∑ u, ∑ v, F d u v = ∑ u, ∑ v, ∑ d, F d u v := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Moving two sums outside four. -/
private theorem prop2_sum_comm_six
    (F : Nucleotide → Nucleotide → Nucleotide → Nucleotide → Nucleotide → Nucleotide → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ u, ∑ v, F a b c d u v =
      ∑ u, ∑ v, ∑ a, ∑ b, ∑ c, ∑ d, F a b c d u v :=
  calc _ = ∑ a, ∑ b, ∑ c, ∑ u, ∑ v, ∑ d, F a b c d u v :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => prop2_sum_comm_three _
    _ = ∑ a, ∑ b, ∑ u, ∑ v, ∑ c, ∑ d, F a b c d u v :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => prop2_sum_comm_three _
    _ = ∑ a, ∑ u, ∑ v, ∑ b, ∑ c, ∑ d, F a b c d u v :=
        Finset.sum_congr rfl fun _ _ => prop2_sum_comm_three _
    _ = _ := prop2_sum_comm_three _

/-- The expected weight as a sum over the states `u` (the node of `a`, `b`) and `v` (the node of
`c`, `d`). -/
private theorem prop2_E_eq_sum (π : Nucleotide → ℝ) (P : ℝ → Nucleotide → Nucleotide → ℝ)
    (ℓa ℓb ℓc ℓd ℓx : ℝ) (w : Nucleotide → Nucleotide → Nucleotide → Nucleotide → ℝ) :
    prop2_E π P ℓa ℓb ℓc ℓd ℓx w = ∑ u, ∑ v, π u * P ℓx u v *
      ∑ xa, ∑ xb, ∑ xc, ∑ xd, P ℓa u xa * P ℓb u xb * P ℓc v xc * P ℓd v xd * w xa xb xc xd := by
  unfold prop2_E
  simp only [Finset.sum_mul, Finset.mul_sum]
  refine (prop2_sum_comm_six _).trans (Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl
    fun v _ => Finset.sum_congr rfl fun xa _ => Finset.sum_congr rfl fun xb _ =>
      Finset.sum_congr rfl fun xc _ => Finset.sum_congr rfl fun xd _ => ?_)
  ring

/-- The expected weight is additive in the weights. -/
private theorem prop2_E_add (π : Nucleotide → ℝ) (P : ℝ → Nucleotide → Nucleotide → ℝ)
    (ℓa ℓb ℓc ℓd ℓx : ℝ) (w₁ w₂ : Nucleotide → Nucleotide → Nucleotide → Nucleotide → ℝ) :
    prop2_E π P ℓa ℓb ℓc ℓd ℓx (fun xa xb xc xd => w₁ xa xb xc xd + w₂ xa xb xc xd) =
      prop2_E π P ℓa ℓb ℓc ℓd ℓx w₁ + prop2_E π P ℓa ℓb ℓc ℓd ℓx w₂ := by
  simp only [prop2_E, mul_add, Finset.sum_add_distrib]

/-- The expected weight of a product of weights on the pairs `a, b` and `c, d`. -/
private theorem prop2_E_mul_ab (π : Nucleotide → ℝ) (P : ℝ → Nucleotide → Nucleotide → ℝ)
    (ℓa ℓb ℓc ℓd ℓx : ℝ) (f g : Nucleotide → Nucleotide → ℝ) :
    prop2_E π P ℓa ℓb ℓc ℓd ℓx (fun xa xb xc xd => f xa xb * g xc xd) =
      ∑ u, ∑ v, π u * P ℓx u v * ((∑ xa, ∑ xb, P ℓa u xa * P ℓb u xb * f xa xb) *
        ∑ xc, ∑ xd, P ℓc v xc * P ℓd v xd * g xc xd) := by
  rw [prop2_E_eq_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  congr 1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  ring

/-- The expected weight of a product of weights on the pairs `a, c` and `b, d`. -/
private theorem prop2_E_mul_ac (π : Nucleotide → ℝ) (P : ℝ → Nucleotide → Nucleotide → ℝ)
    (ℓa ℓb ℓc ℓd ℓx : ℝ) (f g : Nucleotide → Nucleotide → ℝ) :
    prop2_E π P ℓa ℓb ℓc ℓd ℓx (fun xa xb xc xd => f xa xc * g xb xd) =
      ∑ u, ∑ v, π u * P ℓx u v * ((∑ xa, ∑ xc, P ℓa u xa * P ℓc v xc * f xa xc) *
        ∑ xb, ∑ xd, P ℓb u xb * P ℓd v xd * g xb xd) := by
  rw [prop2_E_eq_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  congr 1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  ring

/-- The expected weight of a product of weights on the pairs `a, d` and `b, c`. -/
private theorem prop2_E_mul_ad (π : Nucleotide → ℝ) (P : ℝ → Nucleotide → Nucleotide → ℝ)
    (ℓa ℓb ℓc ℓd ℓx : ℝ) (f g : Nucleotide → Nucleotide → ℝ) :
    prop2_E π P ℓa ℓb ℓc ℓd ℓx (fun xa xb xc xd => f xa xd * g xb xc) =
      ∑ u, ∑ v, π u * P ℓx u v * ((∑ xa, ∑ xd, P ℓa u xa * P ℓd v xd * f xa xd) *
        ∑ xb, ∑ xc, P ℓb u xb * P ℓc v xc * g xb xc) := by
  rw [prop2_E_eq_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  congr 1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_mul]
  refine (prop2_sum_comm_three _).symm.trans (Finset.sum_congr rfl fun _ _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  ring

/-! ### The F84 transition probabilities (eq. S34-S35) -/

/-- The frequency of the class (purine or pyrimidine) of `x`. -/
private def prop2_classFreq (π : Nucleotide → ℝ) (x : Nucleotide) : ℝ :=
  if x.IsPurine then piR π else piY π

/-- `B x y`: the frequency of `y` within the class of `x`, when `y` is in that class. -/
private def prop2_within (π : Nucleotide → ℝ) (x y : Nucleotide) : ℝ :=
  if x.IsPurine = y.IsPurine then π y / prop2_classFreq π y else 0

/-- **The F84 transition probabilities** along a branch of length `s`, in the units in which the
rate of redrawing a base from `π` is one: `e^{-(1+κ)s} [x = y] + (e^{-s} - e^{-(1+κ)s}) B x y +
(1 - e^{-s}) π y`. -/
private def prop2_f84P (π : Nucleotide → ℝ) (κ s : ℝ) (x y : Nucleotide) : ℝ :=
  Real.exp (-((1 + κ) * s)) * (if x = y then 1 else 0) +
    (Real.exp (-s) - Real.exp (-((1 + κ) * s))) * prop2_within π x y + (1 - Real.exp (-s)) * π y

/-- The matrix of eq. S34 without its factor `λ`: F84 in the units in which the rate of
redrawing a base from `π` is one. -/
private def prop2_f84Gen (π : Nucleotide → ℝ) (κ : ℝ) : Matrix Nucleotide Nucleotide ℝ :=
  withDiagonal fun x y =>
    if x.IsPurine = y.IsPurine then
      (if y.IsPurine then κ * π y / piR π else κ * π y / piY π) + π y
    else π y

/-- The closed form solves the forward equation of `prop2_f84Gen`, entry by entry. -/
private theorem prop2_hasDerivAt_f84P {π : Nucleotide → ℝ} (hπ : ∑ x, π x = 1)
    (hR : piR π ≠ 0) (hY : piY π ≠ 0) (κ s : ℝ) (x y : Nucleotide) :
    HasDerivAt (fun t => prop2_f84P π κ t x y)
      (∑ z, prop2_f84P π κ s x z * prop2_f84Gen π κ z y) s := by
  have hT : π T = 1 - π A - π G - π C := by rw [prop2_sum4] at hπ; linarith
  unfold piR at hR
  unfold piY at hY
  have h1 : HasDerivAt (fun t => Real.exp (-((1 + κ) * t)))
      (Real.exp (-((1 + κ) * s)) * (-((1 + κ) * 1))) s :=
    ((hasDerivAt_id' (x := s)).const_mul (1 + κ)).neg.exp
  have h2 : HasDerivAt (fun t => Real.exp (-t)) (Real.exp (-s) * (-1)) s :=
    (hasDerivAt_id' (x := s)).neg.exp
  refine (((h1.mul_const (if x = y then (1 : ℝ) else 0)).add
    ((h2.sub h1).mul_const (prop2_within π x y))).add
      ((h2.const_sub 1).mul_const (π y))).congr_deriv ?_
  simp only [prop2_f84P, prop2_f84Gen, withDiagonal]
  generalize Real.exp (-((1 + κ) * s)) = a
  generalize Real.exp (-s) = b
  cases x <;> cases y <;>
    simp [prop2_sum4, Finset.sum_erase_eq_sub, prop2_within, prop2_classFreq, piR, piY,
      IsPurine] <;>
    field_simp <;> rw [hT] <;> ring

/-- **The F84 transition matrix** (eq. S34-S35): `exp (s Q)` for the matrix `Q` of eq. S34
without `λ` is the closed form `prop2_f84P`, by the uniqueness of the solution of the forward
equation. -/
private theorem prop2_exp_f84Gen {π : Nucleotide → ℝ} (hπ : ∑ x, π x = 1) (hR : piR π ≠ 0)
    (hY : piY π ≠ 0) (κ s : ℝ) :
    NormedSpace.exp (s • prop2_f84Gen π κ) = Matrix.of fun x y => prop2_f84P π κ s x y := by
  refine (Matrix.exp_smul_eq_of_hasDerivAt
    (P := fun s => Matrix.of fun x y => prop2_f84P π κ s x y) ?_ ?_ s).symm
  · ext x y
    simp [prop2_f84P, Matrix.one_apply]
  · intro t
    refine hasDerivAt_pi.2 fun x => hasDerivAt_pi.2 fun y => ?_
    simpa [Matrix.mul_apply] using prop2_hasDerivAt_f84P hπ hR hY κ t x y

/-- The frequency of the purines of a positive distribution is positive. -/
private theorem prop2_piR_pos {π : Nucleotide → ℝ} (hπ : IsPosDistribution π) : 0 < piR π :=
  add_pos (hπ.1 A) (hπ.1 G)

/-- The frequency of the pyrimidines of a positive distribution is positive. -/
private theorem prop2_piY_pos {π : Nucleotide → ℝ} (hπ : IsPosDistribution π) : 0 < piY π :=
  add_pos (hπ.1 C) (hπ.1 T)

/-- The transition matrices of F84 (eq. S34-S35): `exp (ℓ λ Q)` is the closed form at `λ ℓ`. -/
private theorem prop2_transition_f84 {π : Nucleotide → ℝ} (hπ : IsPosDistribution π)
    (κ ℓ : ℝ) (x y : Nucleotide) :
    transition (f84Rate π κ) ℓ x y = prop2_f84P π κ (f84Lambda π κ * ℓ) x y := by
  have h : transition (f84Rate π κ) ℓ =
      NormedSpace.exp ((f84Lambda π κ * ℓ) • prop2_f84Gen π κ) := by
    rw [transition, show f84Rate π κ = f84Lambda π κ • prop2_f84Gen π κ from rfl, smul_smul,
      mul_comm]
  rw [h, prop2_exp_f84Gen hπ.2 (prop2_piR_pos hπ).ne' (prop2_piY_pos hπ).ne']
  rfl

/-- JC69 is F84 with equal frequencies and `κ = 0`: `λ = 4/3` and the matrix of eq. S34 has
`1/4` off the diagonal. -/
private theorem prop2_jc69_eq : jc69Rate = f84Rate uniformFreq 0 := by
  ext x y
  cases x <;> cases y <;>
    norm_num [jc69Rate, f84Rate, f84Lambda, withDiagonal, uniformFreq, piR, piY, prop2_sum4,
      Finset.sum_erase_eq_sub, IsPurine, show Fintype.card Nucleotide = 4 from rfl]

/-- `λ = 4/3` for equal frequencies and `κ = 0`. -/
private theorem prop2_f84Lambda_uniform : f84Lambda uniformFreq 0 = 4 / 3 := by
  norm_num [f84Lambda, uniformFreq, piR, piY]

/-- Equal frequencies are a positive distribution. -/
private theorem prop2_uniform_pos : IsPosDistribution uniformFreq :=
  ⟨fun _ => by norm_num [uniformFreq], by rw [prop2_sum4]; norm_num [uniformFreq]⟩

/-- The JC69 transition probabilities: `e^{-s} [x = y] + (1 - e^{-s})/4` at `s = 4ℓ/3`. -/
private theorem prop2_transition_jc69 (ℓ : ℝ) (x y : Nucleotide) :
    transition jc69Rate ℓ x y = prop2_f84P uniformFreq 0 (4 / 3 * ℓ) x y := by
  rw [prop2_jc69_eq, prop2_transition_f84 prop2_uniform_pos, prop2_f84Lambda_uniform]

/-- The closed form at `κ = 0` (F81). -/
private theorem prop2_f84P_zero (π : Nucleotide → ℝ) (s : ℝ) (x y : Nucleotide) :
    prop2_f84P π 0 s x y =
      Real.exp (-s) * (if x = y then 1 else 0) + (1 - Real.exp (-s)) * π y := by
  simp only [prop2_f84P, add_zero, one_mul, sub_self, zero_mul]

/-- The denominator of `λ` (eq. S35) is positive. -/
private theorem prop2_f84_denom_pos {π : Nucleotide → ℝ} (hπ : IsPosDistribution π) {κ : ℝ}
    (hκ : 0 ≤ κ) :
    0 < (1 - π A ^ 2 - π G ^ 2 - π C ^ 2 - π T ^ 2) * piR π * piY π +
      2 * κ * (π A * π G * piY π + π C * π T * piR π) := by
  obtain ⟨hp, hs⟩ := hπ
  rw [prop2_sum4] at hs
  have h1 : 1 - π A ^ 2 - π G ^ 2 - π C ^ 2 - π T ^ 2 =
      2 * (π A * π G + π A * π C + π A * π T + π G * π C + π G * π T + π C * π T) := by
    linear_combination (-(π A + π G + π C + π T + 1)) * hs
  rw [h1]
  have := hp A
  have := hp G
  have := hp C
  have := hp T
  unfold piR piY
  positivity

/-- `λ > 0` (eq. S35). -/
private theorem prop2_f84Lambda_pos {π : Nucleotide → ℝ} (hπ : IsPosDistribution π) {κ : ℝ}
    (hκ : 0 ≤ κ) : 0 < f84Lambda π κ :=
  div_pos (mul_pos (prop2_piR_pos hπ) (prop2_piY_pos hπ)) (prop2_f84_denom_pos hπ hκ)

/-! ### F84: the sums over the cherries (eq. S31-S33) -/

/-- A weight on a pair of purines: `a` at `AA`, `b` at `AG`, `c` at `GA`, `d` at `GG`, and `0`
unless both bases are purines. -/
private def prop2_wR (a b c d : ℝ) : Nucleotide → Nucleotide → ℝ
  | A, A => a
  | A, G => b
  | G, A => c
  | G, G => d
  | _, _ => 0

/-- A weight on a pair of pyrimidines: `a` at `CC`, `b` at `CT`, `c` at `TC`, `d` at `TT`, and `0`
unless both bases are pyrimidines. -/
private def prop2_wY (a b c d : ℝ) : Nucleotide → Nucleotide → ℝ
  | C, C => a
  | C, T => b
  | T, C => c
  | T, T => d
  | _, _ => 0

/-- From one class to the other, F84 redraws the base from `π`. -/
private theorem prop2_f84_off (π : Nucleotide → ℝ) (κ ℓ : ℝ) {u v : Nucleotide}
    (h : u.IsPurine ≠ v.IsPurine) : prop2_f84P π κ ℓ u v = (1 - Real.exp (-ℓ)) * π v := by
  have huv : u ≠ v := fun e => h (e ▸ rfl)
  simp [prop2_f84P, prop2_within, huv, h]

/-- From two pyrimidines, both purines are drawn from `π`, under which a purine weight of mean
`0` has mean `0`. -/
private theorem prop2_psiR_zero (π : Nucleotide → ℝ) (κ ℓ₁ ℓ₂ a b c d : ℝ)
    (hm : π A * π A * a + π A * π G * b + π G * π A * c + π G * π G * d = 0) {u v : Nucleotide}
    (hu : u.IsPurine = false) (hv : v.IsPurine = false) :
    ∑ x, ∑ y, prop2_f84P π κ ℓ₁ u x * prop2_f84P π κ ℓ₂ v y * prop2_wR a b c d x y = 0 := by
  cases u <;> cases v <;> simp [IsPurine] at hu hv <;>
    simp only [prop2_sum4, prop2_wR, prop2_f84_off π κ _ (show C.IsPurine ≠ A.IsPurine by decide),
      prop2_f84_off π κ _ (show C.IsPurine ≠ G.IsPurine by decide),
      prop2_f84_off π κ _ (show T.IsPurine ≠ A.IsPurine by decide),
      prop2_f84_off π κ _ (show T.IsPurine ≠ G.IsPurine by decide), mul_zero, add_zero] <;>
    linear_combination (1 - Real.exp (-ℓ₁)) * (1 - Real.exp (-ℓ₂)) * hm

/-- The same for a pyrimidine weight from two purines. -/
private theorem prop2_psiY_zero (π : Nucleotide → ℝ) (κ ℓ₁ ℓ₂ a b c d : ℝ)
    (hm : π C * π C * a + π C * π T * b + π T * π C * c + π T * π T * d = 0) {u v : Nucleotide}
    (hu : u.IsPurine = true) (hv : v.IsPurine = true) :
    ∑ x, ∑ y, prop2_f84P π κ ℓ₁ u x * prop2_f84P π κ ℓ₂ v y * prop2_wY a b c d x y = 0 := by
  cases u <;> cases v <;> simp [IsPurine] at hu hv <;>
    simp only [prop2_sum4, prop2_wY, prop2_f84_off π κ _ (show A.IsPurine ≠ C.IsPurine by decide),
      prop2_f84_off π κ _ (show A.IsPurine ≠ T.IsPurine by decide),
      prop2_f84_off π κ _ (show G.IsPurine ≠ C.IsPurine by decide),
      prop2_f84_off π κ _ (show G.IsPurine ≠ T.IsPurine by decide), mul_zero, add_zero] <;>
    linear_combination (1 - Real.exp (-ℓ₁)) * (1 - Real.exp (-ℓ₂)) * hm

/-- On the purines, F84 from `C` and from `T` agree. -/
private theorem prop2_psiR_indep (π : Nucleotide → ℝ) (κ ℓ₁ ℓ₂ a b c d : ℝ) (v : Nucleotide) :
    ∑ x, ∑ y, prop2_f84P π κ ℓ₁ C x * prop2_f84P π κ ℓ₂ v y * prop2_wR a b c d x y =
      ∑ x, ∑ y, prop2_f84P π κ ℓ₁ T x * prop2_f84P π κ ℓ₂ v y * prop2_wR a b c d x y := by
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  cases x
  · rw [prop2_f84_off π κ ℓ₁ (by decide : C.IsPurine ≠ A.IsPurine),
      prop2_f84_off π κ ℓ₁ (by decide : T.IsPurine ≠ A.IsPurine)]
  · rw [prop2_f84_off π κ ℓ₁ (by decide : C.IsPurine ≠ G.IsPurine),
      prop2_f84_off π κ ℓ₁ (by decide : T.IsPurine ≠ G.IsPurine)]
  · simp [prop2_wR]
  · simp [prop2_wR]

/-- On the pyrimidines, F84 from `A` and from `G` agree. -/
private theorem prop2_psiY_indep (π : Nucleotide → ℝ) (κ ℓ₁ ℓ₂ a b c d : ℝ) (v : Nucleotide) :
    ∑ x, ∑ y, prop2_f84P π κ ℓ₁ A x * prop2_f84P π κ ℓ₂ v y * prop2_wY a b c d x y =
      ∑ x, ∑ y, prop2_f84P π κ ℓ₁ G x * prop2_f84P π κ ℓ₂ v y * prop2_wY a b c d x y := by
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  cases x
  · simp [prop2_wY]
  · simp [prop2_wY]
  · rw [prop2_f84_off π κ ℓ₁ (by decide : A.IsPurine ≠ C.IsPurine),
      prop2_f84_off π κ ℓ₁ (by decide : G.IsPurine ≠ C.IsPurine)]
  · rw [prop2_f84_off π κ ℓ₁ (by decide : A.IsPurine ≠ T.IsPurine),
      prop2_f84_off π κ ℓ₁ (by decide : G.IsPurine ≠ T.IsPurine)]

/-- From a purine drawn from `π` on one branch and a pyrimidine on the other, a purine weight of
mean `0` has mean `0`. -/
private theorem prop2_psiR_cancel (π : Nucleotide → ℝ) (κ ℓ₁ ℓ₂ a b c d : ℝ)
    (hm : π A * π A * a + π A * π G * b + π G * π A * c + π G * π G * d = 0) {v : Nucleotide}
    (hv : v.IsPurine = false) :
    π A * ∑ x, ∑ y, prop2_f84P π κ ℓ₁ A x * prop2_f84P π κ ℓ₂ v y * prop2_wR a b c d x y +
      π G * ∑ x, ∑ y, prop2_f84P π κ ℓ₁ G x * prop2_f84P π κ ℓ₂ v y * prop2_wR a b c d x y =
      0 := by
  cases v <;> simp [IsPurine] at hv <;>
    simp [prop2_sum4, prop2_wR, prop2_f84P, prop2_within, prop2_classFreq, IsPurine] <;>
    linear_combination (Real.exp (-((1 + κ) * ℓ₁)) +
      (Real.exp (-ℓ₁) - Real.exp (-((1 + κ) * ℓ₁))) * (π A + π G) / piR π +
      (1 - Real.exp (-ℓ₁)) * (π A + π G)) * (1 - Real.exp (-ℓ₂)) * hm

/-- The same for a pyrimidine weight. -/
private theorem prop2_psiY_cancel (π : Nucleotide → ℝ) (κ ℓ₁ ℓ₂ a b c d : ℝ)
    (hm : π C * π C * a + π C * π T * b + π T * π C * c + π T * π T * d = 0) {v : Nucleotide}
    (hv : v.IsPurine = true) :
    π C * ∑ x, ∑ y, prop2_f84P π κ ℓ₁ C x * prop2_f84P π κ ℓ₂ v y * prop2_wY a b c d x y +
      π T * ∑ x, ∑ y, prop2_f84P π κ ℓ₁ T x * prop2_f84P π κ ℓ₂ v y * prop2_wY a b c d x y =
      0 := by
  cases v <;> simp [IsPurine] at hv <;>
    simp [prop2_sum4, prop2_wY, prop2_f84P, prop2_within, prop2_classFreq, IsPurine] <;>
    linear_combination (Real.exp (-((1 + κ) * ℓ₁)) +
      (Real.exp (-ℓ₁) - Real.exp (-((1 + κ) * ℓ₁))) * (π C + π T) / piY π +
      (1 - Real.exp (-ℓ₁)) * (π C + π T)) * (1 - Real.exp (-ℓ₂)) * hm

/-- From one purine drawn from `π` on two branches, the mean of a purine weight of mean `0`. -/
private theorem prop2_phiR_diag (π : Nucleotide → ℝ) (κ ℓ₁ ℓ₂ a b c d : ℝ)
    (hm : π A * π A * a + π A * π G * b + π G * π A * c + π G * π G * d = 0) :
    π A * ∑ x, ∑ y, prop2_f84P π κ ℓ₁ A x * prop2_f84P π κ ℓ₂ A y * prop2_wR a b c d x y +
      π G * ∑ x, ∑ y, prop2_f84P π κ ℓ₁ G x * prop2_f84P π κ ℓ₂ G y * prop2_wR a b c d x y =
      Real.exp (-((1 + κ) * ℓ₁)) * Real.exp (-((1 + κ) * ℓ₂)) * (π A * a + π G * d) := by
  simp [prop2_sum4, prop2_wR, prop2_f84P, prop2_within, prop2_classFreq, IsPurine]
  linear_combination
    (Real.exp (-((1 + κ) * ℓ₁)) * ((Real.exp (-ℓ₂) - Real.exp (-((1 + κ) * ℓ₂))) / piR π +
        (1 - Real.exp (-ℓ₂))) +
      ((Real.exp (-ℓ₁) - Real.exp (-((1 + κ) * ℓ₁))) / piR π + (1 - Real.exp (-ℓ₁))) *
        Real.exp (-((1 + κ) * ℓ₂)) +
      ((Real.exp (-ℓ₁) - Real.exp (-((1 + κ) * ℓ₁))) / piR π + (1 - Real.exp (-ℓ₁))) *
        ((Real.exp (-ℓ₂) - Real.exp (-((1 + κ) * ℓ₂))) / piR π + (1 - Real.exp (-ℓ₂))) *
          (π A + π G)) * hm

/-- The same for a pyrimidine weight. -/
private theorem prop2_phiY_diag (π : Nucleotide → ℝ) (κ ℓ₁ ℓ₂ a b c d : ℝ)
    (hm : π C * π C * a + π C * π T * b + π T * π C * c + π T * π T * d = 0) :
    π C * ∑ x, ∑ y, prop2_f84P π κ ℓ₁ C x * prop2_f84P π κ ℓ₂ C y * prop2_wY a b c d x y +
      π T * ∑ x, ∑ y, prop2_f84P π κ ℓ₁ T x * prop2_f84P π κ ℓ₂ T y * prop2_wY a b c d x y =
      Real.exp (-((1 + κ) * ℓ₁)) * Real.exp (-((1 + κ) * ℓ₂)) * (π C * a + π T * d) := by
  simp [prop2_sum4, prop2_wY, prop2_f84P, prop2_within, prop2_classFreq, IsPurine]
  linear_combination
    (Real.exp (-((1 + κ) * ℓ₁)) * ((Real.exp (-ℓ₂) - Real.exp (-((1 + κ) * ℓ₂))) / piY π +
        (1 - Real.exp (-ℓ₂))) +
      ((Real.exp (-ℓ₁) - Real.exp (-((1 + κ) * ℓ₁))) / piY π + (1 - Real.exp (-ℓ₁))) *
        Real.exp (-((1 + κ) * ℓ₂)) +
      ((Real.exp (-ℓ₁) - Real.exp (-((1 + κ) * ℓ₁))) / piY π + (1 - Real.exp (-ℓ₁))) *
        ((Real.exp (-ℓ₂) - Real.exp (-((1 + κ) * ℓ₂))) / piY π + (1 - Real.exp (-ℓ₂))) *
          (π C + π T)) * hm

/-- The expected weight of `ab|cd` from the sums of `Φ₁`, `Φ₂` over `u` and of `Ψ₁`, `Ψ₂` over `v`
within a class, when only the products `Φ₁ u Ψ₁ v` with `u` a purine and `v` a pyrimidine, and
`Φ₂ u Ψ₂ v` with `u` a pyrimidine and `v` a purine, are nonzero. -/
private theorem prop2_assemble_true (π : Nucleotide → ℝ) (Pe : Nucleotide → Nucleotide → ℝ) (r : ℝ)
    (Φ₁ Ψ₁ Φ₂ Ψ₂ : Nucleotide → ℝ)
    (hPe : ∀ u v, u.IsPurine ≠ v.IsPurine → Pe u v = r * π v)
    (h₁ : Φ₁ C = 0 ∧ Φ₁ T = 0) (h₂ : Ψ₁ A = 0 ∧ Ψ₁ G = 0) (h₃ : Φ₂ A = 0 ∧ Φ₂ G = 0)
    (h₄ : Ψ₂ C = 0 ∧ Ψ₂ T = 0) :
    ∑ u, ∑ v, π u * Pe u v * (Φ₁ u * Ψ₁ v) + ∑ u, ∑ v, π u * Pe u v * (Φ₂ u * Ψ₂ v) =
      r * ((π A * Φ₁ A + π G * Φ₁ G) * (π C * Ψ₁ C + π T * Ψ₁ T) +
        (π C * Φ₂ C + π T * Φ₂ T) * (π A * Ψ₂ A + π G * Ψ₂ G)) := by
  simp only [prop2_sum4, h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2, h₄.1, h₄.2, hPe A C (by decide),
    hPe A T (by decide), hPe G C (by decide), hPe G T (by decide), hPe C A (by decide),
    hPe C G (by decide), hPe T A (by decide), hPe T G (by decide)]
  ring

/-- The expected weight of an alternative is `0` when `Φ₁`, `Ψ₂` behave as the sums against a
purine weight of mean `0` and `Ψ₁`, `Φ₂` as the sums against a pyrimidine weight of mean `0`. -/
private theorem prop2_assemble_alt (π : Nucleotide → ℝ) (Pe : Nucleotide → Nucleotide → ℝ) (r : ℝ)
    (Φ₁ Ψ₁ Φ₂ Ψ₂ : Nucleotide → Nucleotide → ℝ)
    (hPe : ∀ u v, u.IsPurine ≠ v.IsPurine → Pe u v = r * π v)
    (z₁ : ∀ u v, u.IsPurine = false → v.IsPurine = false → Φ₁ u v = 0)
    (s₁ : ∀ v, Φ₁ C v = Φ₁ T v)
    (c₁ : ∀ v, v.IsPurine = false → π A * Φ₁ A v + π G * Φ₁ G v = 0)
    (z₂ : ∀ u v, u.IsPurine = true → v.IsPurine = true → Ψ₁ u v = 0)
    (s₂ : ∀ v, Ψ₁ A v = Ψ₁ G v)
    (c₂ : ∀ v, v.IsPurine = true → π C * Ψ₁ C v + π T * Ψ₁ T v = 0)
    (z₃ : ∀ u v, u.IsPurine = true → v.IsPurine = true → Φ₂ u v = 0)
    (s₃ : ∀ v, Φ₂ A v = Φ₂ G v)
    (c₃ : ∀ v, v.IsPurine = true → π C * Φ₂ C v + π T * Φ₂ T v = 0)
    (z₄ : ∀ u v, u.IsPurine = false → v.IsPurine = false → Ψ₂ u v = 0)
    (s₄ : ∀ v, Ψ₂ C v = Ψ₂ T v)
    (c₄ : ∀ v, v.IsPurine = false → π A * Ψ₂ A v + π G * Ψ₂ G v = 0) :
    ∑ u, ∑ v, π u * Pe u v * (Φ₁ u v * Ψ₁ u v) +
      ∑ u, ∑ v, π u * Pe u v * (Φ₂ u v * Ψ₂ u v) = 0 := by
  simp only [prop2_sum4, z₁ C C rfl rfl, z₁ C T rfl rfl, z₁ T C rfl rfl, z₁ T T rfl rfl,
    z₂ A A rfl rfl, z₂ A G rfl rfl, z₂ G A rfl rfl, z₂ G G rfl rfl,
    z₃ A A rfl rfl, z₃ A G rfl rfl, z₃ G A rfl rfl, z₃ G G rfl rfl,
    z₄ C C rfl rfl, z₄ C T rfl rfl, z₄ T C rfl rfl, z₄ T T rfl rfl,
    hPe A C (by decide), hPe A T (by decide), hPe G C (by decide), hPe G T (by decide),
    hPe C A (by decide), hPe C G (by decide), hPe T A (by decide), hPe T G (by decide),
    s₁ A, s₁ G, s₂ C, s₂ T, s₃ C, s₃ T, s₄ A, s₄ G]
  linear_combination r * π C * Ψ₁ G C * c₁ C rfl + r * π T * Ψ₁ G T * c₁ T rfl +
    r * π A * Φ₁ T A * c₂ A rfl + r * π G * Φ₁ T G * c₂ G rfl +
    r * π A * Ψ₂ T A * c₃ A rfl + r * π G * Ψ₂ T G * c₃ G rfl +
    r * π C * Φ₂ G C * c₄ C rfl + r * π T * Φ₂ G T * c₄ T rfl

/-- **The F84 computation for `ab|cd`** (eq. S31-S33): for a purine weight `w_R` and a pyrimidine
weight `w_Y`, each of mean `0` under `π ⊗ π`, the weight `w_R ⊗ w_Y + w_Y ⊗ w_R` has expected
value `2 D_R D_Y e^{-(1+κ)(s_a + s_b + s_c + s_d)} (1 - e^{-s_x})` with `D_R = π_A w_R(A, A) +
π_G w_R(G, G)` and `D_Y = π_C w_Y(C, C) + π_T w_Y(T, T)` (lengths in units of redraws). -/
private theorem prop2_f84_true (π : Nucleotide → ℝ) (κ aR bR cR dR aY bY cY dY : ℝ)
    (hR : π A * π A * aR + π A * π G * bR + π G * π A * cR + π G * π G * dR = 0)
    (hY : π C * π C * aY + π C * π T * bY + π T * π C * cY + π T * π T * dY = 0)
    (sa sb sc sd sx : ℝ) :
    prop2_E π (prop2_f84P π κ) sa sb sc sd sx (fun xa xb xc xd =>
        prop2_wR aR bR cR dR xa xb * prop2_wY aY bY cY dY xc xd +
          prop2_wY aY bY cY dY xa xb * prop2_wR aR bR cR dR xc xd) =
      2 * (π A * aR + π G * dR) * (π C * aY + π T * dY) *
        Real.exp (-((1 + κ) * (sa + sb + sc + sd))) * (1 - Real.exp (-sx)) := by
  rw [prop2_E_add, prop2_E_mul_ab, prop2_E_mul_ab]
  refine (prop2_assemble_true π (prop2_f84P π κ sx) (1 - Real.exp (-sx)) _ _ _ _
    (fun _ _ h => prop2_f84_off π κ sx h)
    ⟨prop2_psiR_zero π κ sa sb aR bR cR dR hR rfl rfl,
      prop2_psiR_zero π κ sa sb aR bR cR dR hR rfl rfl⟩
    ⟨prop2_psiY_zero π κ sc sd aY bY cY dY hY rfl rfl,
      prop2_psiY_zero π κ sc sd aY bY cY dY hY rfl rfl⟩
    ⟨prop2_psiY_zero π κ sa sb aY bY cY dY hY rfl rfl,
      prop2_psiY_zero π κ sa sb aY bY cY dY hY rfl rfl⟩
    ⟨prop2_psiR_zero π κ sc sd aR bR cR dR hR rfl rfl,
      prop2_psiR_zero π κ sc sd aR bR cR dR hR rfl rfl⟩).trans ?_
  rw [prop2_phiR_diag π κ sa sb aR bR cR dR hR, prop2_phiY_diag π κ sc sd aY bY cY dY hY,
    prop2_phiY_diag π κ sa sb aY bY cY dY hY, prop2_phiR_diag π κ sc sd aR bR cR dR hR,
    show -((1 + κ) * (sa + sb + sc + sd)) =
      -((1 + κ) * sa) + -((1 + κ) * sb) + -((1 + κ) * sc) + -((1 + κ) * sd) by ring,
    Real.exp_add, Real.exp_add, Real.exp_add]
  ring

/-- **The F84 computation for the alternatives** (eq. S32-S33): the weights of `ac|bd` and
`ad|bc` have expected value `0`. -/
private theorem prop2_f84_alt (π : Nucleotide → ℝ) (κ aR bR cR dR aY bY cY dY : ℝ)
    (hR : π A * π A * aR + π A * π G * bR + π G * π A * cR + π G * π G * dR = 0)
    (hY : π C * π C * aY + π C * π T * bY + π T * π C * cY + π T * π T * dY = 0)
    (sa sb sc sd sx : ℝ) :
    prop2_E π (prop2_f84P π κ) sa sb sc sd sx (fun xa xb xc xd =>
        prop2_wR aR bR cR dR xa xc * prop2_wY aY bY cY dY xb xd +
          prop2_wY aY bY cY dY xa xc * prop2_wR aR bR cR dR xb xd) = 0 ∧
    prop2_E π (prop2_f84P π κ) sa sb sc sd sx (fun xa xb xc xd =>
        prop2_wR aR bR cR dR xa xd * prop2_wY aY bY cY dY xb xc +
          prop2_wY aY bY cY dY xa xd * prop2_wR aR bR cR dR xb xc) = 0 := by
  constructor
  · rw [prop2_E_add, prop2_E_mul_ac, prop2_E_mul_ac]
    exact prop2_assemble_alt π (prop2_f84P π κ sx) (1 - Real.exp (-sx)) _ _ _ _
      (fun _ _ h => prop2_f84_off π κ sx h)
      (fun _ _ hu hv => prop2_psiR_zero π κ sa sc aR bR cR dR hR hu hv)
      (prop2_psiR_indep π κ sa sc aR bR cR dR)
      (fun _ hv => prop2_psiR_cancel π κ sa sc aR bR cR dR hR hv)
      (fun _ _ hu hv => prop2_psiY_zero π κ sb sd aY bY cY dY hY hu hv)
      (prop2_psiY_indep π κ sb sd aY bY cY dY)
      (fun _ hv => prop2_psiY_cancel π κ sb sd aY bY cY dY hY hv)
      (fun _ _ hu hv => prop2_psiY_zero π κ sa sc aY bY cY dY hY hu hv)
      (prop2_psiY_indep π κ sa sc aY bY cY dY)
      (fun _ hv => prop2_psiY_cancel π κ sa sc aY bY cY dY hY hv)
      (fun _ _ hu hv => prop2_psiR_zero π κ sb sd aR bR cR dR hR hu hv)
      (prop2_psiR_indep π κ sb sd aR bR cR dR)
      (fun _ hv => prop2_psiR_cancel π κ sb sd aR bR cR dR hR hv)
  · rw [prop2_E_add, prop2_E_mul_ad, prop2_E_mul_ad]
    exact prop2_assemble_alt π (prop2_f84P π κ sx) (1 - Real.exp (-sx)) _ _ _ _
      (fun _ _ h => prop2_f84_off π κ sx h)
      (fun _ _ hu hv => prop2_psiR_zero π κ sa sd aR bR cR dR hR hu hv)
      (prop2_psiR_indep π κ sa sd aR bR cR dR)
      (fun _ hv => prop2_psiR_cancel π κ sa sd aR bR cR dR hR hv)
      (fun _ _ hu hv => prop2_psiY_zero π κ sb sc aY bY cY dY hY hu hv)
      (prop2_psiY_indep π κ sb sc aY bY cY dY)
      (fun _ hv => prop2_psiY_cancel π κ sb sc aY bY cY dY hY hv)
      (fun _ _ hu hv => prop2_psiY_zero π κ sa sd aY bY cY dY hY hu hv)
      (prop2_psiY_indep π κ sa sd aY bY cY dY)
      (fun _ hv => prop2_psiY_cancel π κ sa sd aY bY cY dY hY hv)
      (fun _ _ hu hv => prop2_psiR_zero π κ sb sc aR bR cR dR hR hu hv)
      (prop2_psiR_indep π κ sb sc aR bR cR dR)
      (fun _ hv => prop2_psiR_cancel π κ sb sc aR bR cR dR hR hv)

/-- An indicator of four conditions is the product of two indicators. -/
private theorem prop2_ite_and4 (p q r s : Prop) [Decidable p] [Decidable q] [Decidable r]
    [Decidable s] :
    (if p ∧ q ∧ r ∧ s then (1 : ℝ) else 0) =
      (if p ∧ q then 1 else 0) * (if r ∧ s then 1 else 0) := by
  by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;> by_cases hs : s <;>
    simp [hp, hq, hr, hs]

/-- The purine factor of the representative weights of p. S37. -/
private theorem prop2_rhoR_eq (π : Nucleotide → ℝ) (x y : Nucleotide) :
    prop2_wR (piR π ^ 2 - π A ^ 2) (-π A ^ 2) (-π A ^ 2) (-π A ^ 2) x y =
      piR π ^ 2 * (if x = A ∧ y = A then 1 else 0) -
        π A ^ 2 * (if isR x ∧ isR y then 1 else 0) := by
  cases x <;> cases y <;> simp [prop2_wR, isR, IsPurine]

/-- The pyrimidine factor of the representative weights of p. S37. -/
private theorem prop2_rhoY_eq (π : Nucleotide → ℝ) (x y : Nucleotide) :
    prop2_wY (piY π ^ 2 - π C ^ 2) (-π C ^ 2) (-π C ^ 2) (-π C ^ 2) x y =
      piY π ^ 2 * (if x = C ∧ y = C then 1 else 0) -
        π C ^ 2 * (if isY x ∧ isY y then 1 else 0) := by
  cases x <;> cases y <;> simp [prop2_wY, isY, IsPurine]

/-! ### JC69 (eq. S22-S30) -/

/-- The transition matrix of JC69 (`eq:S22`): `1/4 + 3/4 e^{-4t/3}` on the diagonal and
`1/4 - 1/4 e^{-4t/3}` off it. -/
theorem eq_S22 (t : ℝ) (x y : Nucleotide) :
    transition jc69Rate t x y =
      if x = y then 1 / 4 + 3 / 4 * Real.exp (-(4 / 3) * t)
      else 1 / 4 - 1 / 4 * Real.exp (-(4 / 3) * t) := by
  rw [prop2_transition_jc69, prop2_f84P_zero, show -(4 / 3 * t) = -(4 / 3) * t by ring]
  split_ifs <;> simp only [uniformFreq] <;> ring

/-- The JC69 transition probabilities do not change when the bases are relabelled. -/
private theorem prop2_jc_trans_perm (σ : Equiv.Perm Nucleotide) (t : ℝ) (x y : Nucleotide) :
    transition jc69Rate t (σ x) (σ y) = transition jc69Rate t x y := by
  simp only [eq_S22, σ.injective.eq_iff]

/-- **Relabelling the bases leaves the JC69 pattern law unchanged**, the symmetry behind
eq. S27: the root state and the internal state are summed over all the bases. -/
private theorem prop2_jc_pattern_perm (σ : Equiv.Perm Nucleotide) (ℓa ℓb ℓc ℓd ℓx : ℝ)
    (xa xb xc xd : Nucleotide) :
    quartetPatternProb uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx (σ xa) (σ xb) (σ xc) (σ xd) =
      quartetPatternProb uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx xa xb xc xd := by
  unfold quartetPatternProb
  refine (Fintype.sum_equiv σ _ _ fun u => Fintype.sum_equiv σ _ _ fun v => ?_).symm
  simp only [prop2_jc_trans_perm, uniformFreq]

/-- Three distinct bases `χ, ψ, ω` are the images of `A, C, G` under a relabelling. -/
private theorem prop2_perm3 {χ ψ ω : Nucleotide} (h : ψ ≠ ω ∧ ψ ≠ χ ∧ ω ≠ χ) :
    ∃ σ : Equiv.Perm Nucleotide, σ A = χ ∧ σ C = ψ ∧ σ G = ω := by
  refine ⟨(Equiv.swap A χ).trans ((Equiv.swap ((Equiv.swap A χ) C) ψ).trans
    (Equiv.swap ((Equiv.swap ((Equiv.swap A χ) C) ψ) ((Equiv.swap A χ) G)) ω)), ?_⟩
  revert h
  cases χ <;> cases ψ <;> cases ω <;> decide

/-- **Eq. S27** for three distinct bases `χ, ψ, ω`: the pattern probabilities of eq. S25-S26 (and
of their analogue for `ad|bc`) equal those with `χ, ψ, ω` replaced by `a, c, g`. -/
private theorem prop2_jc_S27_triple (ℓa ℓb ℓc ℓd ℓx : ℝ) {χ ψ ω : Nucleotide}
    (h : ψ ≠ ω ∧ ψ ≠ χ ∧ ω ≠ χ) :
    quartetPatternProb uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx χ χ ψ ω =
        quartetPatternProb uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx A A C G ∧
      quartetPatternProb uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx ψ ω χ χ =
        quartetPatternProb uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx C G A A ∧
      quartetPatternProb uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx χ ψ χ ω =
        quartetPatternProb uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx A C A G ∧
      quartetPatternProb uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx ψ χ ω χ =
        quartetPatternProb uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx C A G A ∧
      quartetPatternProb uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx χ ψ ω χ =
        quartetPatternProb uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx A C G A ∧
      quartetPatternProb uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx ψ χ χ ω =
        quartetPatternProb uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx C A A G := by
  obtain ⟨σ, rfl, rfl, rfl⟩ := prop2_perm3 h
  simp only [prop2_jc_pattern_perm, and_self]

/-- **Eq. S27** for two distinct bases `χ, ψ`. -/
private theorem prop2_jc_S27_pair (ℓa ℓb ℓc ℓd ℓx : ℝ) {χ ψ : Nucleotide} (h : χ ≠ ψ) :
    quartetPatternProb uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx χ χ ψ ψ =
        quartetPatternProb uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx A A C C ∧
      quartetPatternProb uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx χ ψ χ ψ =
        quartetPatternProb uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx A C A C ∧
      quartetPatternProb uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx χ ψ ψ χ =
        quartetPatternProb uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx A C C A := by
  obtain ⟨ω, hω⟩ : ∃ ω, ψ ≠ ω ∧ ψ ≠ χ ∧ ω ≠ χ := by
    revert h
    cases χ <;> cases ψ <;> decide
  obtain ⟨σ, rfl, rfl, -⟩ := prop2_perm3 hω
  simp only [prop2_jc_pattern_perm, and_self]

/-- The weights of Fig. 1C as indicators of the patterns `XX|YY`, `XX|YZ` and `YZ|XX`. -/
private theorem prop2_jcWeight_split (a b c d : Nucleotide) :
    jcWeight a b c d =
      (if a = b then (if c = d then (if a ≠ c then 1 else 0) else 0) else 0) -
        1 / 2 * (if a = b then (if c ≠ d ∧ c ≠ a ∧ d ≠ a then 1 else 0) else 0) -
        1 / 2 * (if c = d then (if a ≠ b ∧ a ≠ c ∧ b ≠ c then 1 else 0) else 0) := by
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [jcWeight]

/-- **Eq. S25 and eq. S27**: the expected JC69 weight of `ab|cd` is the sum over the ordered pairs
of distinct bases of `P(χ, χ, ψ, ψ)`, less half the sum over the ordered triples of distinct
bases of `P(χ, χ, ψ, ω) + P(ψ, ω, χ, χ)`; each term equals its representative (eq. S27), and
counting the pairs and the triples gives the result. -/
private theorem prop2_jc_S25 (ℓa ℓb ℓc ℓd ℓx : ℝ) :
    expectedSiteWeight uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx jcWeight =
      12 * quartetPatternProb uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx A A C C -
        12 * quartetPatternProb uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx A A C G -
        12 * quartetPatternProb uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx C G A A := by
  unfold expectedSiteWeight
  simp only [prop2_jcWeight_split, mul_sub, Finset.sum_sub_distrib, mul_left_comm _ (1 / 2 : ℝ),
    ← Finset.mul_sum]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have e1 : ∀ χ ψ : Nucleotide,
      (if χ ≠ ψ then quartetPatternProb uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx χ χ ψ ψ else 0) =
        if χ ≠ ψ then quartetPatternProb uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx A A C C else 0 :=
    fun χ ψ => by
      split_ifs with h
      · exact (prop2_jc_S27_pair ℓa ℓb ℓc ℓd ℓx h).1
      · rfl
  have e2 : ∀ χ ψ ω : Nucleotide, (if ψ ≠ ω ∧ ψ ≠ χ ∧ ω ≠ χ then
      quartetPatternProb uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx χ χ ψ ω else 0) =
        if ψ ≠ ω ∧ ψ ≠ χ ∧ ω ≠ χ then
          quartetPatternProb uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx A A C G else 0 :=
    fun χ ψ ω => by
      split_ifs with h
      · exact (prop2_jc_S27_triple ℓa ℓb ℓc ℓd ℓx h).1
      · rfl
  have e3 : ∀ χ ψ ω : Nucleotide, (if ψ ≠ ω ∧ ψ ≠ χ ∧ ω ≠ χ then
      quartetPatternProb uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx ψ ω χ χ else 0) =
        if ψ ≠ ω ∧ ψ ≠ χ ∧ ω ≠ χ then
          quartetPatternProb uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx C G A A else 0 :=
    fun χ ψ ω => by
      split_ifs with h
      · exact (prop2_jc_S27_triple ℓa ℓb ℓc ℓd ℓx h).2.1
      · rfl
  simp only [e1, e2, e3]
  simp only [prop2_sum4, ne_eq, reduceCtorEq, not_false_eq_true, not_true_eq_false, and_self,
    and_true, true_and, and_false, false_and, ↓reduceIte]
  ring

/-- **Eq. S26 and eq. S27**: the expected JC69 weight of `ac|bd`, counted in the same way. -/
private theorem prop2_jc_S26 (ℓa ℓb ℓc ℓd ℓx : ℝ) :
    expectedSiteWeight uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx (toACBD jcWeight) =
      12 * quartetPatternProb uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx A C A C -
        12 * quartetPatternProb uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx A C A G -
        12 * quartetPatternProb uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx C A G A := by
  unfold expectedSiteWeight
  simp only [toACBD, prop2_jcWeight_split, mul_sub, Finset.sum_sub_distrib,
    mul_left_comm _ (1 / 2 : ℝ), ← Finset.mul_sum]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have e1 : ∀ χ ψ : Nucleotide,
      (if χ ≠ ψ then quartetPatternProb uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx χ ψ χ ψ else 0) =
        if χ ≠ ψ then quartetPatternProb uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx A C A C else 0 :=
    fun χ ψ => by
      split_ifs with h
      · exact (prop2_jc_S27_pair ℓa ℓb ℓc ℓd ℓx h).2.1
      · rfl
  have e2 : ∀ χ ψ ω : Nucleotide, (if ψ ≠ ω ∧ ψ ≠ χ ∧ ω ≠ χ then
      quartetPatternProb uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx χ ψ χ ω else 0) =
        if ψ ≠ ω ∧ ψ ≠ χ ∧ ω ≠ χ then
          quartetPatternProb uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx A C A G else 0 :=
    fun χ ψ ω => by
      split_ifs with h
      · exact (prop2_jc_S27_triple ℓa ℓb ℓc ℓd ℓx h).2.2.1
      · rfl
  have e3 : ∀ χ ψ ω : Nucleotide, (if ψ ≠ ω ∧ ψ ≠ χ ∧ ω ≠ χ then
      quartetPatternProb uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx ψ χ ω χ else 0) =
        if ψ ≠ ω ∧ ψ ≠ χ ∧ ω ≠ χ then
          quartetPatternProb uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx C A G A else 0 :=
    fun χ ψ ω => by
      split_ifs with h
      · exact (prop2_jc_S27_triple ℓa ℓb ℓc ℓd ℓx h).2.2.2.1
      · rfl
  simp only [e1, e2, e3]
  simp only [prop2_sum4, ne_eq, reduceCtorEq, not_false_eq_true, not_true_eq_false, and_self,
    and_true, true_and, and_false, false_and, ↓reduceIte]
  ring

/-- The analogue of eq. S26 for `ad|bc`, counted in the same way. -/
private theorem prop2_jc_adbc (ℓa ℓb ℓc ℓd ℓx : ℝ) :
    expectedSiteWeight uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx (toADBC jcWeight) =
      12 * quartetPatternProb uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx A C C A -
        12 * quartetPatternProb uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx A C G A -
        12 * quartetPatternProb uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx C A A G := by
  unfold expectedSiteWeight
  simp only [toADBC, prop2_jcWeight_split, mul_sub, Finset.sum_sub_distrib,
    mul_left_comm _ (1 / 2 : ℝ), ← Finset.mul_sum]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have e1 : ∀ χ ψ : Nucleotide,
      (if χ ≠ ψ then quartetPatternProb uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx χ ψ ψ χ else 0) =
        if χ ≠ ψ then quartetPatternProb uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx A C C A else 0 :=
    fun χ ψ => by
      split_ifs with h
      · exact (prop2_jc_S27_pair ℓa ℓb ℓc ℓd ℓx h).2.2
      · rfl
  have e2 : ∀ χ ψ ω : Nucleotide, (if ψ ≠ ω ∧ ψ ≠ χ ∧ ω ≠ χ then
      quartetPatternProb uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx χ ψ ω χ else 0) =
        if ψ ≠ ω ∧ ψ ≠ χ ∧ ω ≠ χ then
          quartetPatternProb uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx A C G A else 0 :=
    fun χ ψ ω => by
      split_ifs with h
      · exact (prop2_jc_S27_triple ℓa ℓb ℓc ℓd ℓx h).2.2.2.2.1
      · rfl
  have e3 : ∀ χ ψ ω : Nucleotide, (if ψ ≠ ω ∧ ψ ≠ χ ∧ ω ≠ χ then
      quartetPatternProb uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx ψ χ χ ω else 0) =
        if ψ ≠ ω ∧ ψ ≠ χ ∧ ω ≠ χ then
          quartetPatternProb uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx C A A G else 0 :=
    fun χ ψ ω => by
      split_ifs with h
      · exact (prop2_jc_S27_triple ℓa ℓb ℓc ℓd ℓx h).2.2.2.2.2
      · rfl
  simp only [e1, e2, e3]
  simp only [prop2_sum4, ne_eq, reduceCtorEq, not_false_eq_true, not_true_eq_false, and_self,
    and_true, true_and, and_false, false_and, ↓reduceIte]
  ring

/-- The representative patterns of eq. S28 for `ab|cd`: `+1` for `aa|cc` and `cc|aa`, `-1` for
`aa|cg`, `aa|gc`, `cg|aa`, `gc|aa` (the table of p. S35). -/
def jcRepWeight (xa xb xc xd : Nucleotide) : ℝ :=
  (if (xa, xb, xc, xd) = (A, A, C, C) ∨ (xa, xb, xc, xd) = (C, C, A, A) then 1 else 0) -
    (if (xa, xb, xc, xd) = (A, A, C, G) ∨ (xa, xb, xc, xd) = (A, A, G, C) ∨
        (xa, xb, xc, xd) = (C, G, A, A) ∨ (xa, xb, xc, xd) = (G, C, A, A) then 1 else 0)

/-- The representative weights of eq. S28 as indicators of single patterns. -/
private theorem prop2_jcRepWeight_ind (xa xb xc xd : Nucleotide) :
    jcRepWeight xa xb xc xd =
      (if xa = A ∧ xb = A ∧ xc = C ∧ xd = C then 1 else 0) +
        (if xa = C ∧ xb = C ∧ xc = A ∧ xd = A then 1 else 0) -
        (if xa = A ∧ xb = A ∧ xc = C ∧ xd = G then 1 else 0) -
        (if xa = A ∧ xb = A ∧ xc = G ∧ xd = C then 1 else 0) -
        (if xa = C ∧ xb = G ∧ xc = A ∧ xd = A then 1 else 0) -
        (if xa = G ∧ xb = C ∧ xc = A ∧ xd = A then 1 else 0) := by
  cases xa <;> cases xb <;> cases xc <;> cases xd <;> norm_num [jcRepWeight]

/-- The expected indicator of the pattern `(a, b, c, d)` is its probability. -/
private theorem prop2_sum_ind (P : Nucleotide → Nucleotide → Nucleotide → Nucleotide → ℝ)
    (a b c d : Nucleotide) :
    ∑ xa, ∑ xb, ∑ xc, ∑ xd, P xa xb xc xd * (if xa = a ∧ xb = b ∧ xc = c ∧ xd = d then 1 else 0) =
      P a b c d := by
  simp only [ite_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- The same with the leaves `b` and `c` exchanged. -/
private theorem prop2_sum_ind_acbd (P : Nucleotide → Nucleotide → Nucleotide → Nucleotide → ℝ)
    (a b c d : Nucleotide) :
    ∑ xa, ∑ xb, ∑ xc, ∑ xd, P xa xb xc xd * (if xa = a ∧ xc = b ∧ xb = c ∧ xd = d then 1 else 0) =
      P a c b d := by
  simp only [ite_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **Eq. S28**: the expected representative weight of `ab|cd` in pattern probabilities. -/
private theorem prop2_jc_S28 (π : Nucleotide → ℝ) (Q : Matrix Nucleotide Nucleotide ℝ)
    (ℓa ℓb ℓc ℓd ℓx : ℝ) :
    expectedSiteWeight π Q ℓa ℓb ℓc ℓd ℓx jcRepWeight =
      quartetPatternProb π Q ℓa ℓb ℓc ℓd ℓx A A C C +
          quartetPatternProb π Q ℓa ℓb ℓc ℓd ℓx C C A A -
        quartetPatternProb π Q ℓa ℓb ℓc ℓd ℓx A A C G -
        quartetPatternProb π Q ℓa ℓb ℓc ℓd ℓx A A G C -
        quartetPatternProb π Q ℓa ℓb ℓc ℓd ℓx C G A A -
        quartetPatternProb π Q ℓa ℓb ℓc ℓd ℓx G C A A := by
  simp only [expectedSiteWeight, prop2_jcRepWeight_ind, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, prop2_sum_ind]

/-- **Eq. S29**: the expected representative weight of `ac|bd` in pattern probabilities. -/
private theorem prop2_jc_S29 (π : Nucleotide → ℝ) (Q : Matrix Nucleotide Nucleotide ℝ)
    (ℓa ℓb ℓc ℓd ℓx : ℝ) :
    expectedSiteWeight π Q ℓa ℓb ℓc ℓd ℓx (toACBD jcRepWeight) =
      quartetPatternProb π Q ℓa ℓb ℓc ℓd ℓx A C A C +
          quartetPatternProb π Q ℓa ℓb ℓc ℓd ℓx C A C A -
        quartetPatternProb π Q ℓa ℓb ℓc ℓd ℓx A C A G -
        quartetPatternProb π Q ℓa ℓb ℓc ℓd ℓx A G A C -
        quartetPatternProb π Q ℓa ℓb ℓc ℓd ℓx C A G A -
        quartetPatternProb π Q ℓa ℓb ℓc ℓd ℓx G A C A := by
  simp only [expectedSiteWeight, toACBD, prop2_jcRepWeight_ind]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, prop2_sum_ind_acbd]

/-- **Eq. S30, as printed, holds for the representative patterns** (`eq:S30`): their gap is
`1/8 e^{-4/3 Σℓ}(1 - e^{-4/3 ℓx})`; the gap of the full weights is six times larger
(`prop2_jc69`), so eq. S30 understates the constant `γ` of Proposition 2 (E2). -/
theorem eq_S30 (ℓa ℓb ℓc ℓd ℓx : ℝ) :
    expectedSiteWeight uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx jcRepWeight -
        expectedSiteWeight uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx (toACBD jcRepWeight) =
      1 / 8 * Real.exp (-(4 / 3) * (ℓa + ℓb + ℓc + ℓd)) * (1 - Real.exp (-(4 / 3) * ℓx)) ∧
    expectedSiteWeight uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx jcWeight -
        expectedSiteWeight uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx (toACBD jcWeight) =
      6 * (expectedSiteWeight uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx jcRepWeight -
        expectedSiteWeight uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx (toACBD jcRepWeight)) := by
  refine ⟨?_, ?_⟩
  · rw [prop2_jc_S28, prop2_jc_S29]
    simp only [quartetPatternProb, eq_S22, prop2_sum4, uniformFreq, reduceCtorEq, ↓reduceIte]
    rw [show Real.exp (-(4 / 3) * (ℓa + ℓb + ℓc + ℓd)) = Real.exp (-(4 / 3) * ℓa) *
        Real.exp (-(4 / 3) * ℓb) * Real.exp (-(4 / 3) * ℓc) * Real.exp (-(4 / 3) * ℓd) by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf]
    generalize Real.exp (-(4 / 3) * ℓa) = qa
    generalize Real.exp (-(4 / 3) * ℓb) = qb
    generalize Real.exp (-(4 / 3) * ℓc) = qc
    generalize Real.exp (-(4 / 3) * ℓd) = qd
    generalize Real.exp (-(4 / 3) * ℓx) = qx
    ring
  · rw [prop2_jc_S25, prop2_jc_S26, prop2_jc_S28, prop2_jc_S29,
      (prop2_jc_S27_pair ℓa ℓb ℓc ℓd ℓx (by decide : C ≠ A)).1,
      (prop2_jc_S27_pair ℓa ℓb ℓc ℓd ℓx (by decide : C ≠ A)).2.1,
      (prop2_jc_S27_triple ℓa ℓb ℓc ℓd ℓx (χ := A) (ψ := G) (ω := C) (by decide)).1,
      (prop2_jc_S27_triple ℓa ℓb ℓc ℓd ℓx (χ := A) (ψ := G) (ω := C) (by decide)).2.1,
      (prop2_jc_S27_triple ℓa ℓb ℓc ℓd ℓx (χ := A) (ψ := G) (ω := C) (by decide)).2.2.1,
      (prop2_jc_S27_triple ℓa ℓb ℓc ℓd ℓx (χ := A) (ψ := G) (ω := C) (by decide)).2.2.2.1]
    ring

/-- The representative pattern probabilities of `ac|bd` and `ad|bc` give the same combination,
computed from the closed form of eq. S22. -/
private theorem prop2_jc_alt (ℓa ℓb ℓc ℓd ℓx : ℝ) :
    quartetPatternProb uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx A C A C -
        quartetPatternProb uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx A C A G -
        quartetPatternProb uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx C A G A =
      quartetPatternProb uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx A C C A -
        quartetPatternProb uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx A C G A -
        quartetPatternProb uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx C A A G := by
  simp only [quartetPatternProb, eq_S22, prop2_sum4, uniformFreq, reduceCtorEq, ↓reduceIte]
  generalize Real.exp (-(4 / 3) * ℓa) = qa
  generalize Real.exp (-(4 / 3) * ℓb) = qb
  generalize Real.exp (-(4 / 3) * ℓc) = qc
  generalize Real.exp (-(4 / 3) * ℓd) = qd
  generalize Real.exp (-(4 / 3) * ℓx) = qx
  ring

/-- **Proposition 2 under JC69** (`prop2`, eq. S21 with eq. S30 corrected): on the gene tree
`ab|cd`, the expected JC69 weight of `ab|cd` exceeds those of `ac|bd` and `ad|bc` by
`3/4 e^{-4/3 (ℓa + ℓb + ℓc + ℓd)} (1 - e^{-4/3 ℓx})`. The expected weights are sums of pattern
probabilities (eq. S25-S26), which the symmetry of eq. S27 reduces to those of the representative
patterns; counting them gives six times the representative gap of eq. S30 (E2). -/
theorem prop2_jc69 (ℓa ℓb ℓc ℓd ℓx : ℝ) :
    expectedSiteWeight uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx jcWeight -
        3 / 4 * Real.exp (-(4 / 3) * (ℓa + ℓb + ℓc + ℓd)) * (1 - Real.exp (-(4 / 3) * ℓx)) =
      expectedSiteWeight uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx (toACBD jcWeight) ∧
    expectedSiteWeight uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx (toACBD jcWeight) =
      expectedSiteWeight uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx (toADBC jcWeight) := by
  obtain ⟨h1, h2⟩ := eq_S30 ℓa ℓb ℓc ℓd ℓx
  refine ⟨by linarith, ?_⟩
  rw [prop2_jc_S26, prop2_jc_adbc]
  linarith [prop2_jc_alt ℓa ℓb ℓc ℓd ℓx]

/-! ### JC69, by lumping the bases into two pairs -/

/-- The JC69 transition probabilities in closed form: `e^{-s} [u = x] + (1 - e^{-s})/4`. -/
private theorem prop2_jcP (s : ℝ) (u x : Nucleotide) :
    prop2_f84P uniformFreq 0 s u x =
      Real.exp (-s) * (if u = x then 1 else 0) + (1 - Real.exp (-s)) / 4 := by
  rw [prop2_f84P_zero]
  simp only [uniformFreq]
  ring

/-- JC69 is invariant under relabelling the bases. -/
private theorem prop2_jc_perm (σ : Equiv.Perm Nucleotide) (s : ℝ) (u v : Nucleotide) :
    prop2_f84P uniformFreq 0 s (σ u) (σ v) = prop2_f84P uniformFreq 0 s u v := by
  simp only [prop2_jcP, σ.injective.eq_iff]

/-- Under JC69, relabelling the bases in the weights does not change the expected weight. -/
private theorem prop2_E_jc_perm (σ : Equiv.Perm Nucleotide) (sa sb sc sd sx : ℝ)
    (w : Nucleotide → Nucleotide → Nucleotide → Nucleotide → ℝ) :
    prop2_E uniformFreq (prop2_f84P uniformFreq 0) sa sb sc sd sx
        (fun xa xb xc xd => w (σ xa) (σ xb) (σ xc) (σ xd)) =
      prop2_E uniformFreq (prop2_f84P uniformFreq 0) sa sb sc sd sx w := by
  have hpp : ∀ xa xb xc xd : Nucleotide,
      (∑ u, ∑ v, uniformFreq u * prop2_f84P uniformFreq 0 sa u xa *
        prop2_f84P uniformFreq 0 sb u xb * prop2_f84P uniformFreq 0 sx u v *
        prop2_f84P uniformFreq 0 sc v xc * prop2_f84P uniformFreq 0 sd v xd) =
      ∑ u, ∑ v, uniformFreq u * prop2_f84P uniformFreq 0 sa u (σ xa) *
        prop2_f84P uniformFreq 0 sb u (σ xb) * prop2_f84P uniformFreq 0 sx u v *
        prop2_f84P uniformFreq 0 sc v (σ xc) * prop2_f84P uniformFreq 0 sd v (σ xd) :=
    fun xa xb xc xd => Fintype.sum_equiv σ _ _ fun u => Fintype.sum_equiv σ _ _ fun v => by
      simp only [prop2_jc_perm, uniformFreq]
  unfold prop2_E
  exact Fintype.sum_equiv σ _ _ fun xa => Fintype.sum_equiv σ _ _ fun xb =>
    Fintype.sum_equiv σ _ _ fun xc => Fintype.sum_equiv σ _ _ fun xd => by
      rw [hpp xa xb xc xd]

/-- The expected weight is linear in the weights. -/
private theorem prop2_E_lin (π : Nucleotide → ℝ) (P : ℝ → Nucleotide → Nucleotide → ℝ)
    (sa sb sc sd sx a b : ℝ) (w₁ w₂ w₃ w₄ : Nucleotide → Nucleotide → Nucleotide → Nucleotide → ℝ) :
    prop2_E π P sa sb sc sd sx (fun xa xb xc xd =>
        a * (w₁ xa xb xc xd + w₂ xa xb xc xd + w₃ xa xb xc xd) - b * w₄ xa xb xc xd) =
      a * (prop2_E π P sa sb sc sd sx w₁ + prop2_E π P sa sb sc sd sx w₂ +
        prop2_E π P sa sb sc sd sx w₃) - b * prop2_E π P sa sb sc sd sx w₄ := by
  simp only [prop2_E, mul_add, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

/-- The weight `φ_R ⊗ φ_Y + φ_Y ⊗ φ_R` of eq. S9 for equal frequencies: `φ_R` is `1/8` on two
equal purines and `-1/8` on two distinct ones. -/
private def prop2_jcS (xa xb xc xd : Nucleotide) : ℝ :=
  prop2_wR (1 / 8) (-1 / 8) (-1 / 8) (1 / 8) xa xb *
      prop2_wY (1 / 8) (-1 / 8) (-1 / 8) (1 / 8) xc xd +
    prop2_wY (1 / 8) (-1 / 8) (-1 / 8) (1 / 8) xa xb *
      prop2_wR (1 / 8) (-1 / 8) (-1 / 8) (1 / 8) xc xd

/-- The indicator of four distinct bases. -/
private def prop2_distinct (xa xb xc xd : Nucleotide) : ℝ :=
  if xa ≠ xb ∧ xa ≠ xc ∧ xa ≠ xd ∧ xb ≠ xc ∧ xb ≠ xd ∧ xc ≠ xd then 1 else 0

/-- The JC69 weights of Fig. 1C from the weight of eq. S9 for the three ways (`R/Y`, and through
`swap C G` and `swap G T` the others) to lump the bases into two pairs, up to the patterns of
four distinct bases. -/
private theorem prop2_jcWeight_eq (xa xb xc xd : Nucleotide) :
    jcWeight xa xb xc xd =
      32 * (prop2_jcS xa xb xc xd +
        prop2_jcS (Equiv.swap C G xa) (Equiv.swap C G xb) (Equiv.swap C G xc) (Equiv.swap C G xd) +
        prop2_jcS (Equiv.swap G T xa) (Equiv.swap G T xb) (Equiv.swap G T xc)
          (Equiv.swap G T xd)) -
      1 / 2 * prop2_distinct xa xb xc xd := by
  cases xa <;> cases xb <;> cases xc <;> cases xd <;>
    norm_num [jcWeight, prop2_jcS, prop2_distinct, prop2_wR, prop2_wY,
      Equiv.swap_apply_of_ne_of_ne]

/-- Four distinct bases stay distinct when `b` and `c` are exchanged. -/
private theorem prop2_distinct_acbd (xa xb xc xd : Nucleotide) :
    prop2_distinct xa xc xb xd = prop2_distinct xa xb xc xd := by
  have hI : (xa ≠ xc ∧ xa ≠ xb ∧ xa ≠ xd ∧ xc ≠ xb ∧ xc ≠ xd ∧ xb ≠ xd) ↔
      (xa ≠ xb ∧ xa ≠ xc ∧ xa ≠ xd ∧ xb ≠ xc ∧ xb ≠ xd ∧ xc ≠ xd) :=
    ⟨fun ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ => ⟨h₂, h₁, h₃, h₄.symm, h₆, h₅⟩,
      fun ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ => ⟨h₂, h₁, h₃, h₄.symm, h₆, h₅⟩⟩
  simp only [prop2_distinct, hI]

/-- Four distinct bases stay distinct when they are listed as `a, d, b, c`. -/
private theorem prop2_distinct_adbc (xa xb xc xd : Nucleotide) :
    prop2_distinct xa xd xb xc = prop2_distinct xa xb xc xd := by
  have hI : (xa ≠ xd ∧ xa ≠ xb ∧ xa ≠ xc ∧ xd ≠ xb ∧ xd ≠ xc ∧ xb ≠ xc) ↔
      (xa ≠ xb ∧ xa ≠ xc ∧ xa ≠ xd ∧ xb ≠ xc ∧ xb ≠ xd ∧ xc ≠ xd) :=
    ⟨fun ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ => ⟨h₂, h₃, h₁, h₆, h₄.symm, h₅.symm⟩,
      fun ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ => ⟨h₃, h₁, h₂, h₅.symm, h₆.symm, h₄⟩⟩
  simp only [prop2_distinct, hI]

/-- Under JC69, the expected weight of weights symmetrized over the three lumpings. -/
private theorem prop2_E_jc_sym (sa sb sc sd sx : ℝ)
    (W w I : Nucleotide → Nucleotide → Nucleotide → Nucleotide → ℝ)
    (h : ∀ xa xb xc xd, W xa xb xc xd = 32 * (w xa xb xc xd +
      w (Equiv.swap C G xa) (Equiv.swap C G xb) (Equiv.swap C G xc) (Equiv.swap C G xd) +
      w (Equiv.swap G T xa) (Equiv.swap G T xb) (Equiv.swap G T xc) (Equiv.swap G T xd)) -
      1 / 2 * I xa xb xc xd) :
    prop2_E uniformFreq (prop2_f84P uniformFreq 0) sa sb sc sd sx W =
      96 * prop2_E uniformFreq (prop2_f84P uniformFreq 0) sa sb sc sd sx w -
        1 / 2 * prop2_E uniformFreq (prop2_f84P uniformFreq 0) sa sb sc sd sx I := by
  rw [show W = _ from funext fun xa => funext fun xb => funext fun xc => funext fun xd =>
      h xa xb xc xd,
    prop2_E_lin, prop2_E_jc_perm, prop2_E_jc_perm]
  ring

/-- **The JC69 weights on the gene tree `ab|cd`**, lengths in units of redraws: the expected
weight of `ab|cd` exceeds those of `ac|bd` and `ad|bc`, which are equal, by
`(3/4) e^{-(s_a + s_b + s_c + s_d)} (1 - e^{-s_x})`. -/
private theorem prop2_jc_gap (sa sb sc sd sx : ℝ) :
    prop2_E uniformFreq (prop2_f84P uniformFreq 0) sa sb sc sd sx jcWeight -
        3 / 4 * Real.exp (-((1 + 0) * (sa + sb + sc + sd))) * (1 - Real.exp (-sx)) =
      prop2_E uniformFreq (prop2_f84P uniformFreq 0) sa sb sc sd sx (toACBD jcWeight) ∧
    prop2_E uniformFreq (prop2_f84P uniformFreq 0) sa sb sc sd sx (toACBD jcWeight) =
      prop2_E uniformFreq (prop2_f84P uniformFreq 0) sa sb sc sd sx (toADBC jcWeight) := by
  have hmR : uniformFreq A * uniformFreq A * (1 / 8) + uniformFreq A * uniformFreq G * (-1 / 8) +
      uniformFreq G * uniformFreq A * (-1 / 8) + uniformFreq G * uniformFreq G * (1 / 8) = 0 := by
    norm_num [uniformFreq]
  have hmY : uniformFreq C * uniformFreq C * (1 / 8) + uniformFreq C * uniformFreq T * (-1 / 8) +
      uniformFreq T * uniformFreq C * (-1 / 8) + uniformFreq T * uniformFreq T * (1 / 8) = 0 := by
    norm_num [uniformFreq]
  have htrue : prop2_E uniformFreq (prop2_f84P uniformFreq 0) sa sb sc sd sx prop2_jcS = _ :=
    prop2_f84_true uniformFreq 0 _ _ _ _ _ _ _ _ hmR hmY sa sb sc sd sx
  have hac : prop2_E uniformFreq (prop2_f84P uniformFreq 0) sa sb sc sd sx (toACBD prop2_jcS) = 0 :=
    (prop2_f84_alt uniformFreq 0 _ _ _ _ _ _ _ _ hmR hmY sa sb sc sd sx).1
  have had : prop2_E uniformFreq (prop2_f84P uniformFreq 0) sa sb sc sd sx (toADBC prop2_jcS) = 0 :=
    (prop2_f84_alt uniformFreq 0 _ _ _ _ _ _ _ _ hmR hmY sa sb sc sd sx).2
  rw [prop2_E_jc_sym sa sb sc sd sx jcWeight prop2_jcS prop2_distinct prop2_jcWeight_eq,
    prop2_E_jc_sym sa sb sc sd sx (toACBD jcWeight) (toACBD prop2_jcS) prop2_distinct
      (fun xa xb xc xd => by
        rw [← prop2_distinct_acbd]
        exact prop2_jcWeight_eq xa xc xb xd),
    prop2_E_jc_sym sa sb sc sd sx (toADBC jcWeight) (toADBC prop2_jcS) prop2_distinct
      (fun xa xb xc xd => by
        rw [← prop2_distinct_adbc]
        exact prop2_jcWeight_eq xa xd xb xc),
    htrue, hac, had]
  refine ⟨?_, rfl⟩
  simp only [uniformFreq]
  ring

/-- **Proposition 2 under JC69, by lean4-aster's argument** (lean4-aster,
`Aster/External/Zhang2025/Site.lean`, `jc69_expected_gap`): the statement of `prop2_jc69`. Up to
the patterns of four distinct bases, which weigh the three topologies alike, the weights of Fig. 1C
are a sum of three weights of the form of eq. S9 at equal frequencies, one for each way to lump the
bases into two pairs; relabelling the bases leaves JC69 unchanged, so the gap is that of F84 at
equal frequencies and `κ = 0`, times `96`. -/
theorem prop2_jc69_of_lumpings (ℓa ℓb ℓc ℓd ℓx : ℝ) :
    expectedSiteWeight uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx jcWeight -
        3 / 4 * Real.exp (-(4 / 3) * (ℓa + ℓb + ℓc + ℓd)) * (1 - Real.exp (-(4 / 3) * ℓx)) =
      expectedSiteWeight uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx (toACBD jcWeight) ∧
    expectedSiteWeight uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx (toACBD jcWeight) =
      expectedSiteWeight uniformFreq jc69Rate ℓa ℓb ℓc ℓd ℓx (toADBC jcWeight) := by
  have hE := fun w => prop2_E_of (π := uniformFreq) (fun ℓ x y => prop2_transition_jc69 ℓ x y)
    ℓa ℓb ℓc ℓd ℓx w
  rw [hE, hE, hE]
  obtain ⟨h1, h2⟩ := prop2_jc_gap (4 / 3 * ℓa) (4 / 3 * ℓb) (4 / 3 * ℓc) (4 / 3 * ℓd) (4 / 3 * ℓx)
  refine ⟨?_, h2⟩
  rw [← h1, show -((1 + 0) * (4 / 3 * ℓa + 4 / 3 * ℓb + 4 / 3 * ℓc + 4 / 3 * ℓd)) =
      -(4 / 3) * (ℓa + ℓb + ℓc + ℓd) by ring,
    show -(4 / 3 * ℓx) = -(4 / 3) * ℓx by ring]

/-! ### F84 (eq. S31-S35) -/

/-- The representative F84 weights of the table of p. S37 (`χ = A`, `ψ = C`): the summand of
eq. S31 for `χ = A`, `ψ = C`. -/
def f84RepWeight (π : Nucleotide → ℝ) (xa xb xc xd : Nucleotide) : ℝ :=
  piR π ^ 2 * piY π ^ 2 *
      ((if xa = A ∧ xb = A ∧ xc = C ∧ xd = C then 1 else 0) +
        (if xa = C ∧ xb = C ∧ xc = A ∧ xd = A then 1 else 0)) -
    π A ^ 2 * piY π ^ 2 *
      ((if isR xa ∧ isR xb ∧ xc = C ∧ xd = C then 1 else 0) +
        (if xa = C ∧ xb = C ∧ isR xc ∧ isR xd then 1 else 0)) -
    piR π ^ 2 * π C ^ 2 *
      ((if xa = A ∧ xb = A ∧ isY xc ∧ isY xd then 1 else 0) +
        (if isY xa ∧ isY xb ∧ xc = A ∧ xd = A then 1 else 0)) +
    π A ^ 2 * π C ^ 2 *
      ((if isR xa ∧ isR xb ∧ isY xc ∧ isY xd then 1 else 0) +
        (if isY xa ∧ isY xb ∧ isR xc ∧ isR xd then 1 else 0))

/-- The representative weights of p. S37 in product form: `ρ_R ⊗ ρ_Y + ρ_Y ⊗ ρ_R` with
`ρ_R(x, y) = π_R² [x = y = A] - π_A² [x, y ∈ R]` and
`ρ_Y(x, y) = π_Y² [x = y = C] - π_C² [x, y ∈ Y]`. -/
private theorem prop2_f84RepWeight_eq (π : Nucleotide → ℝ) :
    f84RepWeight π = fun xa xb xc xd =>
      prop2_wR (piR π ^ 2 - π A ^ 2) (-π A ^ 2) (-π A ^ 2) (-π A ^ 2) xa xb *
          prop2_wY (piY π ^ 2 - π C ^ 2) (-π C ^ 2) (-π C ^ 2) (-π C ^ 2) xc xd +
        prop2_wY (piY π ^ 2 - π C ^ 2) (-π C ^ 2) (-π C ^ 2) (-π C ^ 2) xa xb *
          prop2_wR (piR π ^ 2 - π A ^ 2) (-π A ^ 2) (-π A ^ 2) (-π A ^ 2) xc xd := by
  funext xa xb xc xd
  simp only [f84RepWeight, prop2_ite_and4, prop2_rhoR_eq, prop2_rhoY_eq]
  ring

/-- The factors `ρ_R`, `ρ_Y` of the representative weights have mean `0` under `π ⊗ π`. -/
private theorem prop2_rho_mean (π : Nucleotide → ℝ) :
    π A * π A * (piR π ^ 2 - π A ^ 2) + π A * π G * (-π A ^ 2) + π G * π A * (-π A ^ 2) +
        π G * π G * (-π A ^ 2) = 0 ∧
      π C * π C * (piY π ^ 2 - π C ^ 2) + π C * π T * (-π C ^ 2) + π T * π C * (-π C ^ 2) +
        π T * π T * (-π C ^ 2) = 0 := by
  unfold piR piY
  constructor <;> ring

/-- **Eq. S33, as printed, holds for the representative weights** (`eq:S33`): their gap is
`2 π_A π_C π_G π_T π_R π_Y e^{-λ(1+κ)Σℓ}(1 - e^{-λ ℓx})`, a quarter of the gap of the full
weights (E3). -/
theorem eq_S33 {π : Nucleotide → ℝ} (hπ : IsPosDistribution π) {κ : ℝ}
    (ℓa ℓb ℓc ℓd ℓx : ℝ) :
    expectedSiteWeight π (f84Rate π κ) ℓa ℓb ℓc ℓd ℓx (f84RepWeight π) -
        expectedSiteWeight π (f84Rate π κ) ℓa ℓb ℓc ℓd ℓx (toACBD (f84RepWeight π)) =
      2 * π A * π C * π G * π T * piR π * piY π *
        Real.exp (-(f84Lambda π κ * (1 + κ)) * (ℓa + ℓb + ℓc + ℓd)) *
        (1 - Real.exp (-f84Lambda π κ * ℓx)) := by
  have hE := fun w => prop2_E_of (π := π) (fun ℓ x y => prop2_transition_f84 hπ κ ℓ x y)
    ℓa ℓb ℓc ℓd ℓx w
  obtain ⟨hmR, hmY⟩ := prop2_rho_mean π
  rw [hE, hE, prop2_f84RepWeight_eq]
  unfold toACBD
  beta_reduce
  rw [prop2_f84_true π κ _ _ _ _ _ _ _ _ hmR hmY,
    (prop2_f84_alt π κ _ _ _ _ _ _ _ _ hmR hmY _ _ _ _ _).1,
    show -((1 + κ) * (f84Lambda π κ * ℓa + f84Lambda π κ * ℓb + f84Lambda π κ * ℓc +
      f84Lambda π κ * ℓd)) = -(f84Lambda π κ * (1 + κ)) * (ℓa + ℓb + ℓc + ℓd) by ring,
    show -(f84Lambda π κ * ℓx) = -f84Lambda π κ * ℓx by ring]
  unfold piR piY
  ring

/-- The representative weights on the alternatives (eq. S21 for the weights of p. S37): their
expected values on `ac|bd` and `ad|bc` are `0`. -/
private theorem prop2_f84Rep_alt {π : Nucleotide → ℝ} (hπ : IsPosDistribution π) (κ : ℝ)
    (ℓa ℓb ℓc ℓd ℓx : ℝ) :
    expectedSiteWeight π (f84Rate π κ) ℓa ℓb ℓc ℓd ℓx (toACBD (f84RepWeight π)) = 0 ∧
      expectedSiteWeight π (f84Rate π κ) ℓa ℓb ℓc ℓd ℓx (toADBC (f84RepWeight π)) = 0 := by
  have hE := fun w => prop2_E_of (π := π) (fun ℓ x y => prop2_transition_f84 hπ κ ℓ x y)
    ℓa ℓb ℓc ℓd ℓx w
  obtain ⟨hmR, hmY⟩ := prop2_rho_mean π
  rw [hE, hE, prop2_f84RepWeight_eq]
  exact prop2_f84_alt π κ _ _ _ _ _ _ _ _ hmR hmY _ _ _ _ _

/-- The summand of eq. S31 for the purine `χ` and the pyrimidine `ψ`. -/
private def prop2_f84Piece (π : Nucleotide → ℝ) (χ ψ xa xb xc xd : Nucleotide) : ℝ :=
  piR π ^ 2 * piY π ^ 2 *
      ((if xa = χ ∧ xb = χ ∧ xc = ψ ∧ xd = ψ then 1 else 0) +
        (if xa = ψ ∧ xb = ψ ∧ xc = χ ∧ xd = χ then 1 else 0)) -
    π χ ^ 2 * piY π ^ 2 *
      ((if isR xa ∧ isR xb ∧ xc = ψ ∧ xd = ψ then 1 else 0) +
        (if xa = ψ ∧ xb = ψ ∧ isR xc ∧ isR xd then 1 else 0)) -
    piR π ^ 2 * π ψ ^ 2 *
      ((if xa = χ ∧ xb = χ ∧ isY xc ∧ isY xd then 1 else 0) +
        (if isY xa ∧ isY xb ∧ xc = χ ∧ xd = χ then 1 else 0)) +
    π χ ^ 2 * π ψ ^ 2 *
      ((if isR xa ∧ isR xb ∧ isY xc ∧ isY xd then 1 else 0) +
        (if isY xa ∧ isY xb ∧ isR xc ∧ isR xd then 1 else 0))

/-- **Eq. S31**: the F84 weights are the sum of the pieces of `χ ∈ {a, g}` and `ψ ∈ {c, t}`. -/
private theorem prop2_f84Weight_pieces (π : Nucleotide → ℝ) (xa xb xc xd : Nucleotide) :
    f84Weight π xa xb xc xd =
      prop2_f84Piece π A C xa xb xc xd + prop2_f84Piece π A T xa xb xc xd +
        (prop2_f84Piece π G C xa xb xc xd + prop2_f84Piece π G T xa xb xc xd) := by
  rw [f84Weight, Finset.sum_pair (show (A : Nucleotide) ≠ G by decide),
    Finset.sum_pair (show (C : Nucleotide) ≠ T by decide),
    Finset.sum_pair (show (C : Nucleotide) ≠ T by decide)]
  rfl

/-- The expected value of a sum of four weights. -/
private theorem prop2_expected_add4 (π : Nucleotide → ℝ) (Q : Matrix Nucleotide Nucleotide ℝ)
    (ℓa ℓb ℓc ℓd ℓx : ℝ) (w₁ w₂ w₃ w₄ : Nucleotide → Nucleotide → Nucleotide → Nucleotide → ℝ) :
    expectedSiteWeight π Q ℓa ℓb ℓc ℓd ℓx (fun xa xb xc xd =>
        w₁ xa xb xc xd + w₂ xa xb xc xd + (w₃ xa xb xc xd + w₄ xa xb xc xd)) =
      expectedSiteWeight π Q ℓa ℓb ℓc ℓd ℓx w₁ + expectedSiteWeight π Q ℓa ℓb ℓc ℓd ℓx w₂ +
        (expectedSiteWeight π Q ℓa ℓb ℓc ℓd ℓx w₃ + expectedSiteWeight π Q ℓa ℓb ℓc ℓd ℓx w₄) := by
  simp only [expectedSiteWeight, mul_add, Finset.sum_add_distrib]

/-- A relabelling of the bases that keeps the classes exchanges `A` and `G` or not, and `C` and
`T` or not. -/
private theorem prop2_classPerm {σ : Equiv.Perm Nucleotide}
    (hc : ∀ x, (σ x).IsPurine = x.IsPurine) :
    (σ A = A ∧ σ G = G ∨ σ A = G ∧ σ G = A) ∧ (σ C = C ∧ σ T = T ∨ σ C = T ∧ σ T = C) := by
  have hA := hc A
  have hG := hc G
  have hC := hc C
  have hT := hc T
  have hAG : σ A ≠ σ G := σ.injective.ne (by decide)
  have hCT : σ C ≠ σ T := σ.injective.ne (by decide)
  generalize σ A = a at hA hAG ⊢
  generalize σ G = g at hG hAG ⊢
  generalize σ C = c at hC hCT ⊢
  generalize σ T = t at hT hCT ⊢
  revert hA hG hC hT hAG hCT
  cases a <;> cases g <;> cases c <;> cases t <;> decide

/-- Relabelling the bases by `σ`, which keeps the classes, together with the frequencies, leaves the
F84 transition probabilities unchanged. -/
private theorem prop2_f84P_perm {σ : Equiv.Perm Nucleotide} (hσ : ∀ x, σ (σ x) = x)
    (hc : ∀ x, (σ x).IsPurine = x.IsPurine) {π : Nucleotide → ℝ} (hR : piR (π ∘ σ) = piR π)
    (hY : piY (π ∘ σ) = piY π) (κ s : ℝ) (x y : Nucleotide) :
    prop2_f84P (π ∘ σ) κ s (σ x) (σ y) = prop2_f84P π κ s x y := by
  simp only [prop2_f84P, prop2_within, prop2_classFreq, Function.comp_apply, hσ, hc, hR, hY,
    σ.injective.eq_iff]

/-- A positive distribution relabelled by a permutation. -/
private theorem prop2_isPos_comp {π : Nucleotide → ℝ} (hπ : IsPosDistribution π)
    (σ : Equiv.Perm Nucleotide) : IsPosDistribution (π ∘ σ) :=
  ⟨fun x => hπ.1 (σ x), (Equiv.sum_comp σ π).trans hπ.2⟩

/-- **Relabelling the F84 pattern law**, together with the frequencies, by a relabelling that keeps
the classes. -/
private theorem prop2_f84_pattern_perm {π : Nucleotide → ℝ} (hπ : IsPosDistribution π)
    {σ : Equiv.Perm Nucleotide} (hσ : ∀ x, σ (σ x) = x) (hc : ∀ x, (σ x).IsPurine = x.IsPurine)
    (hR : piR (π ∘ σ) = piR π) (hY : piY (π ∘ σ) = piY π) {κ : ℝ}
    (hlam : f84Lambda (π ∘ σ) κ = f84Lambda π κ) (ℓa ℓb ℓc ℓd ℓx : ℝ)
    (xa xb xc xd : Nucleotide) :
    quartetPatternProb (π ∘ σ) (f84Rate (π ∘ σ) κ) ℓa ℓb ℓc ℓd ℓx (σ xa) (σ xb) (σ xc) (σ xd) =
      quartetPatternProb π (f84Rate π κ) ℓa ℓb ℓc ℓd ℓx xa xb xc xd := by
  unfold quartetPatternProb
  simp only [prop2_transition_f84 hπ, prop2_transition_f84 (prop2_isPos_comp hπ σ), hlam]
  refine (Fintype.sum_equiv σ _ _ fun u => Fintype.sum_equiv σ _ _ fun v => ?_).symm
  simp only [prop2_f84P_perm hσ hc hR hY, Function.comp_apply, hσ]

/-- The expected weight is unchanged when the weights, the bases and the frequencies are
relabelled together. -/
private theorem prop2_f84_E_perm {π : Nucleotide → ℝ} (hπ : IsPosDistribution π)
    {σ : Equiv.Perm Nucleotide} (hσ : ∀ x, σ (σ x) = x) (hc : ∀ x, (σ x).IsPurine = x.IsPurine)
    (hR : piR (π ∘ σ) = piR π) (hY : piY (π ∘ σ) = piY π) {κ : ℝ}
    (hlam : f84Lambda (π ∘ σ) κ = f84Lambda π κ) (ℓa ℓb ℓc ℓd ℓx : ℝ)
    (w w' : Nucleotide → Nucleotide → Nucleotide → Nucleotide → ℝ)
    (hw : ∀ xa xb xc xd, w xa xb xc xd = w' (σ xa) (σ xb) (σ xc) (σ xd)) :
    expectedSiteWeight π (f84Rate π κ) ℓa ℓb ℓc ℓd ℓx w =
      expectedSiteWeight (π ∘ σ) (f84Rate (π ∘ σ) κ) ℓa ℓb ℓc ℓd ℓx w' := by
  unfold expectedSiteWeight
  exact Fintype.sum_equiv σ _ _ fun xa => Fintype.sum_equiv σ _ _ fun xb =>
    Fintype.sum_equiv σ _ _ fun xc => Fintype.sum_equiv σ _ _ fun xd => by
      rw [hw, prop2_f84_pattern_perm hπ hσ hc hR hY hlam]

/-- **The piece of `σ A`, `σ C` is the representative piece at the frequencies `π ∘ σ`**, for a
relabelling `σ` that keeps the classes (the symmetry of p. S37). -/
private theorem prop2_f84Piece_perm {σ : Equiv.Perm Nucleotide} (hσ : ∀ x, σ (σ x) = x)
    (hc : ∀ x, (σ x).IsPurine = x.IsPurine) {π : Nucleotide → ℝ} (hR : piR (π ∘ σ) = piR π)
    (hY : piY (π ∘ σ) = piY π) (xa xb xc xd : Nucleotide) :
    prop2_f84Piece π (σ A) (σ C) xa xb xc xd =
      f84RepWeight (π ∘ σ) (σ xa) (σ xb) (σ xc) (σ xd) := by
  have he : ∀ x y : Nucleotide, σ x = y ↔ x = σ y :=
    fun x y => ⟨fun h => by rw [← h, hσ], fun h => by rw [h, hσ]⟩
  have hr : ∀ x, isR (σ x) ↔ isR x := fun x => by simp only [isR, hc]
  have hy : ∀ x, isY (σ x) ↔ isY x := fun x => by simp only [isY, hc]
  simp only [prop2_f84Piece, f84RepWeight, Function.comp_apply, hR, hY, he, hr, hy]

/-- **Each piece of eq. S31 has the gap of eq. S33** (the symmetry of p. S37): relabelling the
bases and the frequencies by a relabelling `σ` that keeps the classes maps the piece of `σ A`,
`σ C` to the representative weights at the frequencies `π ∘ σ`, whose gap (eq. S33) and whose
expected values on the alternatives (`0`) do not change under the relabelling. -/
private theorem prop2_f84_piece {π : Nucleotide → ℝ} (hπ : IsPosDistribution π) (κ : ℝ)
    (σ : Equiv.Perm Nucleotide) (hσ : ∀ x, σ (σ x) = x) (hc : ∀ x, (σ x).IsPurine = x.IsPurine)
    (ℓa ℓb ℓc ℓd ℓx : ℝ) :
    expectedSiteWeight π (f84Rate π κ) ℓa ℓb ℓc ℓd ℓx (prop2_f84Piece π (σ A) (σ C)) -
        expectedSiteWeight π (f84Rate π κ) ℓa ℓb ℓc ℓd ℓx
          (toACBD (prop2_f84Piece π (σ A) (σ C))) =
      2 * π A * π C * π G * π T * piR π * piY π *
        Real.exp (-(f84Lambda π κ * (1 + κ)) * (ℓa + ℓb + ℓc + ℓd)) *
        (1 - Real.exp (-f84Lambda π κ * ℓx)) ∧
    expectedSiteWeight π (f84Rate π κ) ℓa ℓb ℓc ℓd ℓx
        (toACBD (prop2_f84Piece π (σ A) (σ C))) = 0 ∧
    expectedSiteWeight π (f84Rate π κ) ℓa ℓb ℓc ℓd ℓx
        (toADBC (prop2_f84Piece π (σ A) (σ C))) = 0 := by
  obtain ⟨hAG, hCT⟩ := prop2_classPerm hc
  have hR : piR (π ∘ σ) = piR π := by
    unfold piR
    rcases hAG with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [Function.comp_apply, h1, h2, add_comm]
  have hY : piY (π ∘ σ) = piY π := by
    unfold piY
    rcases hCT with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [Function.comp_apply, h1, h2, add_comm]
  have hlam : f84Lambda (π ∘ σ) κ = f84Lambda π κ := by
    unfold f84Lambda
    rw [hR, hY]
    rcases hAG with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hCT with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
      simp only [Function.comp_apply, h1, h2, h3, h4] <;> ring
  have hprod : π (σ A) * π (σ C) * π (σ G) * π (σ T) = π A * π C * π G * π T := by
    rcases hAG with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hCT with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
      simp only [h1, h2, h3, h4] <;> ring
  have hπ' := prop2_isPos_comp hπ σ
  have T := fun w w' hw => prop2_f84_E_perm hπ hσ hc hR hY hlam ℓa ℓb ℓc ℓd ℓx w w' hw
  rw [T (prop2_f84Piece π (σ A) (σ C)) (f84RepWeight (π ∘ σ)) (prop2_f84Piece_perm hσ hc hR hY),
    T (toACBD (prop2_f84Piece π (σ A) (σ C))) (toACBD (f84RepWeight (π ∘ σ)))
      (fun xa xb xc xd => prop2_f84Piece_perm hσ hc hR hY xa xc xb xd),
    T (toADBC (prop2_f84Piece π (σ A) (σ C))) (toADBC (f84RepWeight (π ∘ σ)))
      (fun xa xb xc xd => prop2_f84Piece_perm hσ hc hR hY xa xd xb xc)]
  obtain ⟨h1, h2⟩ := prop2_f84Rep_alt hπ' κ ℓa ℓb ℓc ℓd ℓx
  refine ⟨?_, h1, h2⟩
  rw [eq_S33 hπ', hlam, hR, hY]
  simp only [Function.comp_apply]
  linear_combination (2 * piR π * piY π *
    Real.exp (-(f84Lambda π κ * (1 + κ)) * (ℓa + ℓb + ℓc + ℓd)) *
    (1 - Real.exp (-f84Lambda π κ * ℓx))) * hprod

/-- **Proposition 2 under F84** (`prop2`, eq. S21 with eq. S33 corrected): on the gene tree
`ab|cd`, for positive frequencies, the expected weight of `ab|cd` exceeds those of `ac|bd` and
`ad|bc` by `8 π_A π_C π_G π_T π_R π_Y e^{-λ(1+κ)(ℓa + ℓb + ℓc + ℓd)} (1 - e^{-λ ℓx})`, with `λ` of
eq. S35. The weights of eq. S31 are the sum of the pieces of `χ ∈ {a, g}`, `ψ ∈ {c, t}`; by the
symmetry of p. S37 each piece has the gap of eq. S33, so the gap is four times eq. S33 (E3). -/
theorem prop2_f84 {π : Nucleotide → ℝ} (hπ : IsPosDistribution π) {κ : ℝ}
    (ℓa ℓb ℓc ℓd ℓx : ℝ) :
    expectedSiteWeight π (f84Rate π κ) ℓa ℓb ℓc ℓd ℓx (f84Weight π) -
        8 * π A * π C * π G * π T * piR π * piY π *
          Real.exp (-(f84Lambda π κ * (1 + κ)) * (ℓa + ℓb + ℓc + ℓd)) *
          (1 - Real.exp (-f84Lambda π κ * ℓx)) =
      expectedSiteWeight π (f84Rate π κ) ℓa ℓb ℓc ℓd ℓx (toACBD (f84Weight π)) ∧
    expectedSiteWeight π (f84Rate π κ) ℓa ℓb ℓc ℓd ℓx (toACBD (f84Weight π)) =
      expectedSiteWeight π (f84Rate π κ) ℓa ℓb ℓc ℓd ℓx (toADBC (f84Weight π)) := by
  have hAC := prop2_f84_piece hπ κ 1 (by decide) (by decide) ℓa ℓb ℓc ℓd ℓx
  have hAT := prop2_f84_piece hπ κ (Equiv.swap C T) (by decide) (by decide) ℓa ℓb ℓc ℓd ℓx
  have hGC := prop2_f84_piece hπ κ (Equiv.swap A G) (by decide) (by decide) ℓa ℓb ℓc ℓd ℓx
  have hGT := prop2_f84_piece hπ κ (Equiv.swap A G * Equiv.swap C T) (by decide) (by decide)
    ℓa ℓb ℓc ℓd ℓx
  simp only [Equiv.Perm.one_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne, ne_eq, reduceCtorEq, not_false_eq_true] at hAC hAT hGC hGT
  have hW : f84Weight π = fun xa xb xc xd =>
      prop2_f84Piece π A C xa xb xc xd + prop2_f84Piece π A T xa xb xc xd +
        (prop2_f84Piece π G C xa xb xc xd + prop2_f84Piece π G T xa xb xc xd) :=
    funext fun xa => funext fun xb => funext fun xc => funext fun xd =>
      prop2_f84Weight_pieces π xa xb xc xd
  have hW1 : toACBD (f84Weight π) = fun xa xb xc xd =>
      toACBD (prop2_f84Piece π A C) xa xb xc xd + toACBD (prop2_f84Piece π A T) xa xb xc xd +
        (toACBD (prop2_f84Piece π G C) xa xb xc xd + toACBD (prop2_f84Piece π G T) xa xb xc xd) :=
    funext fun xa => funext fun xb => funext fun xc => funext fun xd =>
      prop2_f84Weight_pieces π xa xc xb xd
  have hW2 : toADBC (f84Weight π) = fun xa xb xc xd =>
      toADBC (prop2_f84Piece π A C) xa xb xc xd + toADBC (prop2_f84Piece π A T) xa xb xc xd +
        (toADBC (prop2_f84Piece π G C) xa xb xc xd + toADBC (prop2_f84Piece π G T) xa xb xc xd) :=
    funext fun xa => funext fun xb => funext fun xc => funext fun xd =>
      prop2_f84Weight_pieces π xa xd xb xc
  rw [hW1, hW2, prop2_expected_add4, prop2_expected_add4, hW, prop2_expected_add4]
  constructor <;> linarith [hAC.1, hAC.2.1, hAC.2.2, hAT.1, hAT.2.1, hAT.2.2, hGC.1, hGC.2.1,
    hGC.2.2, hGT.1, hGT.2.1, hGT.2.2]

/-! ### F84: the printed weights of Fig. 1D -/

/-- The weights of Fig. 1D as printed: a purine weight with the constants of `φ_Y` and a
pyrimidine weight with the constants of `φ_R`. -/
private theorem prop2_printed_eq (π : Nucleotide → ℝ) :
    f84PrintedWeight π = fun xa xb xc xd =>
      prop2_wR (2 * π C * π T) (-(π C ^ 2 + π T ^ 2)) (-(π C ^ 2 + π T ^ 2)) (2 * π C * π T)
          xa xb *
        prop2_wY (2 * π A * π G) (-(π A ^ 2 + π G ^ 2)) (-(π A ^ 2 + π G ^ 2)) (2 * π A * π G)
          xc xd +
      prop2_wY (2 * π A * π G) (-(π A ^ 2 + π G ^ 2)) (-(π A ^ 2 + π G ^ 2)) (2 * π A * π G)
          xa xb *
        prop2_wR (2 * π C * π T) (-(π C ^ 2 + π T ^ 2)) (-(π C ^ 2 + π T ^ 2)) (2 * π C * π T)
          xc xd := by
  funext xa xb xc xd
  cases xa <;> cases xb <;> cases xc <;> cases xd <;>
    simp [f84PrintedWeight, prop2_wR, prop2_wY, isR, isY, IsPurine] <;> ring

/-- The frequencies of the counterexample: `π_A = 2/5`, `π_G = 1/10`, `π_C = 1/5`,
`π_T = 3/10`. -/
private def prop2_πex : Nucleotide → ℝ
  | A => 2 / 5
  | G => 1 / 10
  | C => 1 / 5
  | T => 3 / 10

/-- **Eq. S35** (`eq:S35`): `λ` makes the expected number of substitutions per unit length of F84
one. -/
theorem eq_S35 {π : Nucleotide → ℝ} (hπ : IsPosDistribution π) {κ : ℝ} (hκ : 0 ≤ κ) :
    expectedRate π (f84Rate π κ) = 1 := by
  have hR := (prop2_piR_pos hπ).ne'
  have hY := (prop2_piY_pos hπ).ne'
  have hD := (prop2_f84_denom_pos hπ hκ).ne'
  have hT : π T = 1 - π A - π G - π C := by
    have := hπ.2
    rw [prop2_sum4] at this
    linarith
  have hS : expectedRate π (f84Rate π κ) = f84Lambda π κ *
      (((1 - π A ^ 2 - π G ^ 2 - π C ^ 2 - π T ^ 2) * piR π * piY π +
        2 * κ * (π A * π G * piY π + π C * π T * piR π)) / (piR π * piY π)) := by
    simp only [expectedRate, f84Rate, Matrix.smul_apply, smul_eq_mul, withDiagonal]
    simp [prop2_sum4, Finset.sum_erase_eq_sub, IsPurine]
    unfold piR piY at *
    field_simp
    rw [hT]
    ring
  rw [hS, f84Lambda, div_mul_div_comm]
  exact (div_eq_one_iff_eq (mul_ne_zero hD (mul_ne_zero hR hY))).2 (by ring)

/-- **The F84 weights printed in Fig. 1D fail Proposition 2** (E1): with the frequencies
`(π_A, π_C, π_G, π_T) = (2/5, 1/5, 1/10, 3/10)`, `κ = 0` (F81), and a gene tree `ab|cd` (no
incomplete lineage sorting needed), the printed weights give `ac|bd` a larger expected weight than
`ab|cd`. -/
theorem printed_not_prop2 :
    ∃ (π : Nucleotide → ℝ) (ℓa ℓb ℓc ℓd ℓx : ℝ), IsPosDistribution π ∧ 0 < ℓa ∧ 0 < ℓb ∧ 0 < ℓc ∧
      0 < ℓd ∧ 0 < ℓx ∧
      expectedSiteWeight π (f84Rate π 0) ℓa ℓb ℓc ℓd ℓx (f84PrintedWeight π) <
        expectedSiteWeight π (f84Rate π 0) ℓa ℓb ℓc ℓd ℓx (toACBD (f84PrintedWeight π)) := by
  have hπ : IsPosDistribution prop2_πex :=
    ⟨fun x => by cases x <;> norm_num [prop2_πex], by rw [prop2_sum4]; norm_num [prop2_πex]⟩
  have hlam : 0 < f84Lambda prop2_πex 0 := prop2_f84Lambda_pos hπ le_rfl
  have hex : ∀ r : ℝ, 1 < r → ∃ ℓ : ℝ, 0 < ℓ ∧ Real.exp (-(f84Lambda prop2_πex 0 * ℓ)) = r⁻¹ :=
    fun r hr => by
      obtain ⟨s, hs⟩ : r ∈ Set.range Real.exp := by
        rw [Real.range_exp]
        exact lt_trans one_pos hr
      refine ⟨s / f84Lambda prop2_πex 0, div_pos (Real.one_lt_exp_iff.mp (hs ▸ hr)) hlam, ?_⟩
      rw [show f84Lambda prop2_πex 0 * (s / f84Lambda prop2_πex 0) = s by field_simp,
        Real.exp_neg, hs]
  obtain ⟨ℓ₁, h₁, e₁⟩ := hex (20 / 19) (by norm_num)
  obtain ⟨ℓ₂, h₂, e₂⟩ := hex (5 / 3) (by norm_num)
  obtain ⟨ℓ₃, h₃, e₃⟩ := hex (100 / 99) (by norm_num)
  refine ⟨prop2_πex, ℓ₁, ℓ₁, ℓ₂, ℓ₂, ℓ₃, hπ, h₁, h₁, h₂, h₂, h₃, ?_⟩
  have hE := fun w => prop2_E_of (π := prop2_πex) (fun ℓ x y => prop2_transition_f84 hπ 0 ℓ x y)
    ℓ₁ ℓ₁ ℓ₂ ℓ₂ ℓ₃ w
  rw [hE, hE, prop2_printed_eq]
  unfold toACBD
  beta_reduce
  rw [prop2_E_add, prop2_E_add, prop2_E_mul_ab, prop2_E_mul_ab, prop2_E_mul_ac, prop2_E_mul_ac]
  simp only [prop2_sum4, prop2_f84P_zero, e₁, e₂, e₃]
  norm_num [prop2_πex, prop2_wR, prop2_wY]

/-! ### LM models -/

/-- The total rate `λ` of the lumped two-state chain of LM1 (Lemma 1): `Q*` is `λ` times the
matrix of eq. S36. -/
def lm1LumpedRate (π : Nucleotide → ℝ) (α β : ℝ) : ℝ :=
  α + (π A - π G) * (π C - π T) / (piR π * piY π) * β

/-! ### LM1: the two-state chain of the classes (eq. S36-S42) -/

/-- The transition probabilities of the two-state chain of the classes, with frequency `p` of `R`
(`true`), along a branch of length `s` in units of its total rate: `e^{-s} [a = b] +
(1 - e^{-s}) Π(b)`. -/
private def prop2_K (p s : ℝ) (a b : Bool) : ℝ :=
  Real.exp (-s) * (if a = b then 1 else 0) + (1 - Real.exp (-s)) * (if b then p else 1 - p)

/-- The matrix of eq. S36 with total rate one: from `R` (`true`) to `Y` at rate `1 - p`, from `Y`
to `R` at rate `p`. -/
private def prop2_two (p : ℝ) : Matrix Bool Bool ℝ :=
  fun a b => if a = b then -(if a then 1 - p else p) else (if b then p else 1 - p)

/-- The derivative of the two-state transition probabilities. -/
private theorem prop2_hasDerivAt_K (p t : ℝ) (a b : Bool) :
    HasDerivAt (fun s => prop2_K p s a b)
      (Real.exp (-t) * (-1) * (if a = b then 1 else 0) +
        -(Real.exp (-t) * (-1)) * (if b then p else 1 - p)) t :=
  (((hasDerivAt_neg t).exp).mul_const _).add ((((hasDerivAt_neg t).exp).const_sub 1).mul_const _)

/-- **The two-state chain** (eq. S36): `exp (s Q*)` for the matrix of eq. S36 with total rate one
is `prop2_K`, by the uniqueness of the solution of the forward equation. -/
private theorem prop2_exp_two (p s : ℝ) :
    NormedSpace.exp (s • prop2_two p) = Matrix.of fun a b => prop2_K p s a b := by
  refine (Matrix.exp_smul_eq_of_hasDerivAt
    (P := fun s => Matrix.of fun a b => prop2_K p s a b) ?_ ?_ s).symm
  · ext a b
    cases a <;> cases b <;> simp [prop2_K]
  · intro t
    refine hasDerivAt_pi.2 fun a => hasDerivAt_pi.2 fun b => ?_
    refine (prop2_hasDerivAt_K p t a b).congr_deriv ?_
    cases a <;> cases b <;> simp [Matrix.mul_apply, prop2_K, prop2_two] <;> ring

/-- `π_Y = 1 - π_R`. -/
private theorem prop2_piY_eq {π : Nucleotide → ℝ} (hπ : IsPosDistribution π) :
    piY π = 1 - piR π := by
  have := hπ.2
  rw [prop2_sum4] at this
  unfold piR piY
  linarith

/-- The lumped rate matrix of Lemma 1 is `λ` times the matrix of eq. S36 with total rate one, `λ`
the total rate `lm1LumpedRate`. -/
private theorem prop2_lumpedRate_eq {π : Nucleotide → ℝ} (hπ : IsPosDistribution π) (α β : ℝ) :
    lumpedRate π α β = lm1LumpedRate π α β • prop2_two (piR π) := by
  have hR := (prop2_piR_pos hπ).ne'
  have hY := (prop2_piY_pos hπ).ne'
  have hRY := prop2_piY_eq hπ
  have hY' : 1 - piR π ≠ 0 := hRY ▸ hY
  ext a b
  cases a <;> cases b <;> simp [lumpedRate, lm1LumpedRate, prop2_two, hRY] <;> field_simp <;> ring

/-- The transition matrices of the lumped chain of Lemma 1 (eq. S36-S37). -/
private theorem prop2_transition_lumped {π : Nucleotide → ℝ} (hπ : IsPosDistribution π)
    (α β t : ℝ) (a b : Bool) :
    transition (lumpedRate π α β) t a b = prop2_K (piR π) (lm1LumpedRate π α β * t) a b := by
  have h : transition (lumpedRate π α β) t =
      NormedSpace.exp ((lm1LumpedRate π α β * t) • prop2_two (piR π)) := by
    rw [transition, prop2_lumpedRate_eq hπ, smul_smul, mul_comm]
  rw [h, prop2_exp_two]
  rfl

/-- The lumped frequencies `Π*` of eq. S3. -/
private theorem prop2_lumpedFreq {π : Nucleotide → ℝ} (hπ : IsPosDistribution π) (u : Bool) :
    lumpedFreq π u = if u then piR π else 1 - piR π := by
  cases u
  · simp [lumpedFreq, prop2_piY_eq hπ]
  · simp [lumpedFreq]

/-- The law of the classes of one site at the leaves `a, b, c, d` of the gene tree `ab|cd`, for
the two-state chain with frequency `p` of `R` and total rate `c` (eq. S37-S43). -/
private def prop2_L (p c ℓa ℓb ℓc ℓd ℓx : ℝ) (ya yb yc yd : Bool) : ℝ :=
  ∑ u, ∑ v, (if u then p else 1 - p) * prop2_K p (c * ℓa) u ya * prop2_K p (c * ℓb) u yb *
    prop2_K p (c * ℓx) u v * prop2_K p (c * ℓc) v yc * prop2_K p (c * ℓd) v yd

/-- The pattern law of the lumped chain of Lemma 1 in closed form. -/
private theorem prop2_L_eq {π : Nucleotide → ℝ} (hπ : IsPosDistribution π) (α β : ℝ)
    (ℓa ℓb ℓc ℓd ℓx : ℝ) (ya yb yc yd : Bool) :
    quartetPatternProb (lumpedFreq π) (lumpedRate π α β) ℓa ℓb ℓc ℓd ℓx ya yb yc yd =
      prop2_L (piR π) (lm1LumpedRate π α β) ℓa ℓb ℓc ℓd ℓx ya yb yc yd := by
  simp only [quartetPatternProb, prop2_transition_lumped hπ, prop2_lumpedFreq hπ, prop2_L]

/-! ### Lumping the pattern law (Lemma 1) -/

/-- Grouping a sum by the classes of `κ`. -/
private theorem prop2_fiber {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (κ : α → β)
    (H : α → β → ℝ) : ∑ x, H x (κ x) = ∑ y, ∑ x ∈ univ.filter (κ · = y), H x y := by
  rw [← Finset.sum_fiberwise univ κ (fun x => H x (κ x))]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x hx => by
    rw [(Finset.mem_filter.1 hx).2]

/-- Grouping a sum of products by the classes of `κ`. -/
private theorem prop2_fiber_mul {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (κ : α → β) (f : α → ℝ) (H : β → ℝ) :
    ∑ x, f x * H (κ x) = ∑ y, (∑ x ∈ univ.filter (κ · = y), f x) * H y :=
  (prop2_fiber κ fun x y => f x * H y).trans (by simp only [Finset.sum_mul])

/-- Moving the sums over the four leaves inside those over the two internal nodes. -/
private theorem prop2_sum_leaves (Sa Sb Sc Sd : Finset Nucleotide) (π : Nucleotide → ℝ)
    (Pa Pb Px Pc Pd : Matrix Nucleotide Nucleotide ℝ) :
    ∑ xa ∈ Sa, ∑ xb ∈ Sb, ∑ xc ∈ Sc, ∑ xd ∈ Sd, ∑ u, ∑ v,
        π u * Pa u xa * Pb u xb * Px u v * Pc v xc * Pd v xd =
      ∑ u, ∑ v, π u * (∑ xa ∈ Sa, Pa u xa) * (∑ xb ∈ Sb, Pb u xb) * Px u v *
        (∑ xc ∈ Sc, Pc v xc) * (∑ xd ∈ Sd, Pd v xd) := by
  have hcomm : ∀ (s : Finset Nucleotide) (F : Nucleotide → Nucleotide → Nucleotide → ℝ),
      ∑ x ∈ s, ∑ u, ∑ v, F x u v = ∑ u, ∑ v, ∑ x ∈ s, F x u v :=
    fun _ _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)
  simp only [hcomm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  simp only [← Finset.mul_sum, ← Finset.sum_mul]

/-- **Lumping the pattern law** (Lemma 1, eq. S37-S43): if the probability of moving from `x`
into the class `c` is `exp (t Q*) (κ x) c`, and the classes have the frequencies `π*`, the law of
the classes of one site at the four leaves is the pattern law of `π*` and `Q*`. The leaves are
summed first, then the internal nodes are grouped by class. -/
private theorem prop2_lumped_site {π : Nucleotide → ℝ} {Q : Matrix Nucleotide Nucleotide ℝ}
    {κ : Nucleotide → Bool} {πs : Bool → ℝ} {Qs : Matrix Bool Bool ℝ}
    (hQ : ∀ t x c, External.KemenySnell1976.toBlock (transition Q t) κ x c =
      transition Qs t (κ x) c)
    (hπ : ∀ c, ∑ x ∈ univ.filter (κ · = c), π x = πs c) (ℓa ℓb ℓc ℓd ℓx : ℝ)
    (ya yb yc yd : Bool) :
    ∑ xa ∈ univ.filter (κ · = ya), ∑ xb ∈ univ.filter (κ · = yb),
      ∑ xc ∈ univ.filter (κ · = yc), ∑ xd ∈ univ.filter (κ · = yd),
        quartetPatternProb π Q ℓa ℓb ℓc ℓd ℓx xa xb xc xd =
      quartetPatternProb πs Qs ℓa ℓb ℓc ℓd ℓx ya yb yc yd := by
  simp only [External.KemenySnell1976.toBlock] at hQ
  unfold quartetPatternProb
  rw [prop2_sum_leaves]
  simp only [hQ]
  calc _ = ∑ u, π u * ∑ t, transition Qs ℓx (κ u) t *
        (transition Qs ℓa (κ u) ya * transition Qs ℓb (κ u) yb *
          (transition Qs ℓc t yc * transition Qs ℓd t yd)) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        calc _ = ∑ v, transition Q ℓx u v * (π u * transition Qs ℓa (κ u) ya *
              transition Qs ℓb (κ u) yb *
                (transition Qs ℓc (κ v) yc * transition Qs ℓd (κ v) yd)) :=
              Finset.sum_congr rfl fun v _ => by ring
          _ = _ := by
              rw [prop2_fiber_mul κ (transition Q ℓx u) (fun t => π u * transition Qs ℓa (κ u) ya *
                transition Qs ℓb (κ u) yb * (transition Qs ℓc t yc * transition Qs ℓd t yd))]
              simp only [hQ]
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun t _ => by ring
    _ = ∑ s, πs s * ∑ t, transition Qs ℓx s t *
        (transition Qs ℓa s ya * transition Qs ℓb s yb *
          (transition Qs ℓc t yc * transition Qs ℓd t yd)) := by
        rw [prop2_fiber_mul κ π (fun s => ∑ t, transition Qs ℓx s t *
          (transition Qs ℓa s ya * transition Qs ℓb s yb *
            (transition Qs ℓc t yc * transition Qs ℓd t yd)))]
        simp only [hπ]
    _ = _ := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ => by ring

/-- **The two sites of a pair are independent** (eq. S43): the law of the classes of a pair of
sites is the product of the lumped laws of the two sites. -/
private theorem prop2_lumped_pair {π : Nucleotide → ℝ} {Q : Matrix Nucleotide Nucleotide ℝ}
    {κ : Nucleotide → Bool} {πs : Bool → ℝ} {Qs : Matrix Bool Bool ℝ}
    (hQ : ∀ t x c, External.KemenySnell1976.toBlock (transition Q t) κ x c =
      transition Qs t (κ x) c)
    (hπ : ∀ c, ∑ x ∈ univ.filter (κ · = c), π x = πs c) (ℓa ℓb ℓc ℓd ℓx : ℝ)
    (ya yb yc yd : Bool × Bool) :
    ∑ xa ∈ univ.filter (fun x : Nucleotide × Nucleotide => (κ x.1, κ x.2) = ya),
      ∑ xb ∈ univ.filter (fun x : Nucleotide × Nucleotide => (κ x.1, κ x.2) = yb),
      ∑ xc ∈ univ.filter (fun x : Nucleotide × Nucleotide => (κ x.1, κ x.2) = yc),
      ∑ xd ∈ univ.filter (fun x : Nucleotide × Nucleotide => (κ x.1, κ x.2) = yd),
        quartetPairProb π Q ℓa ℓb ℓc ℓd ℓx xa xb xc xd =
      quartetPatternProb πs Qs ℓa ℓb ℓc ℓd ℓx ya.1 yb.1 yc.1 yd.1 *
        quartetPatternProb πs Qs ℓa ℓb ℓc ℓd ℓx ya.2 yb.2 yc.2 yd.2 := by
  have hF : ∀ y : Bool × Bool,
      univ.filter (fun x : Nucleotide × Nucleotide => (κ x.1, κ x.2) = y) =
        univ.filter (κ · = y.1) ×ˢ univ.filter (κ · = y.2) := by
    intro y
    ext x
    simp [Prod.ext_iff]
  rw [← prop2_lumped_site hQ hπ, ← prop2_lumped_site hQ hπ]
  simp only [hF, Finset.sum_product, quartetPairProb, Finset.sum_mul_sum]

/-- Grouping the four leaves of a sum by the classes of `κ`. -/
private theorem prop2_regroup {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (κ : α → β)
    (P : α → α → α → α → ℝ) (W : β → β → β → β → ℝ) :
    ∑ xa, ∑ xb, ∑ xc, ∑ xd, P xa xb xc xd * W (κ xa) (κ xb) (κ xc) (κ xd) =
      ∑ ya, ∑ yb, ∑ yc, ∑ yd, (∑ xa ∈ univ.filter (κ · = ya), ∑ xb ∈ univ.filter (κ · = yb),
        ∑ xc ∈ univ.filter (κ · = yc), ∑ xd ∈ univ.filter (κ · = yd), P xa xb xc xd) *
          W ya yb yc yd := by
  let κ4 : α × α × α × α → β × β × β × β := fun x => (κ x.1, κ x.2.1, κ x.2.2.1, κ x.2.2.2)
  have hF : ∀ y : β × β × β × β, univ.filter (κ4 · = y) =
      univ.filter (κ · = y.1) ×ˢ (univ.filter (κ · = y.2.1) ×ˢ
        (univ.filter (κ · = y.2.2.1) ×ˢ univ.filter (κ · = y.2.2.2))) := by
    intro y
    ext x
    simp [κ4, Prod.ext_iff]
  have h := prop2_fiber κ4 (fun x y => P x.1 x.2.1 x.2.2.1 x.2.2.2 * W y.1 y.2.1 y.2.2.1 y.2.2.2)
  simp only [hF] at h
  simp only [κ4, Finset.sum_product, ← Finset.sum_mul, Fintype.sum_prod_type] at h
  exact h

/-- The expected weight of a pair of sites, for weights that depend on the classes only, from the
laws of the classes of the two sites. -/
private theorem prop2_lm_regroup {π π' : Nucleotide → ℝ} {Q : Matrix Nucleotide Nucleotide ℝ}
    {κ : Nucleotide → Bool} {α β : ℝ} (hπ' : IsPosDistribution π')
    (hQ : ∀ t x c, External.KemenySnell1976.toBlock (transition Q t) κ x c =
      transition (lumpedRate π' α β) t (κ x) c)
    (hπ : ∀ c, ∑ x ∈ univ.filter (κ · = c), π x = lumpedFreq π' c) (ℓa ℓb ℓc ℓd ℓx : ℝ)
    (W : Bool × Bool → Bool × Bool → Bool × Bool → Bool × Bool → ℝ) :
    expectedPairWeight π Q ℓa ℓb ℓc ℓd ℓx (fun xa xb xc xd =>
        W (κ xa.1, κ xa.2) (κ xb.1, κ xb.2) (κ xc.1, κ xc.2) (κ xd.1, κ xd.2)) =
      ∑ ya, ∑ yb, ∑ yc, ∑ yd,
        prop2_L (piR π') (lm1LumpedRate π' α β) ℓa ℓb ℓc ℓd ℓx ya.1 yb.1 yc.1 yd.1 *
          prop2_L (piR π') (lm1LumpedRate π' α β) ℓa ℓb ℓc ℓd ℓx ya.2 yb.2 yc.2 yd.2 *
            W ya yb yc yd := by
  refine (prop2_regroup (fun x : Nucleotide × Nucleotide => (κ x.1, κ x.2))
    (quartetPairProb π Q ℓa ℓb ℓc ℓd ℓx) W).trans ?_
  simp only [prop2_lumped_pair hQ hπ, prop2_L_eq hπ']

/-! ### LM1: the expected weights of a pair of sites (eq. S43-S46) -/

/-- A sum over four pairs of a product of a function of the first coordinates and a function of
the second ones. -/
private theorem prop2_sum_prod4 {β : Type*} [Fintype β] (F G : β → β → β → β → ℝ) :
    ∑ ya : β × β, ∑ yb : β × β, ∑ yc : β × β, ∑ yd : β × β,
        F ya.1 yb.1 yc.1 yd.1 * G ya.2 yb.2 yc.2 yd.2 =
      (∑ a, ∑ b, ∑ c, ∑ d, F a b c d) * (∑ a, ∑ b, ∑ c, ∑ d, G a b c d) := by
  simp only [Fintype.sum_prod_type, Finset.sum_mul_sum]

/-- The expected weight of a pair of independent sites, for the weights `f₁ g₂ + f₂ g₁ -
4q (f₁ + g₁)` of fig. S2, where `f`, `g` depend on the classes of one site and the indices are the
sites (eq. S44). -/
private theorem prop2_pair_gen (L f g : Bool → Bool → Bool → Bool → ℝ) (q : ℝ) :
    ∑ ya : Bool × Bool, ∑ yb : Bool × Bool, ∑ yc : Bool × Bool, ∑ yd : Bool × Bool,
      L ya.1 yb.1 yc.1 yd.1 * L ya.2 yb.2 yc.2 yd.2 *
        (f ya.1 yb.1 yc.1 yd.1 * g ya.2 yb.2 yc.2 yd.2 +
          f ya.2 yb.2 yc.2 yd.2 * g ya.1 yb.1 yc.1 yd.1 -
          4 * q * (f ya.1 yb.1 yc.1 yd.1 + g ya.1 yb.1 yc.1 yd.1)) =
      2 * (∑ a, ∑ b, ∑ c, ∑ d, L a b c d * f a b c d) *
          (∑ a, ∑ b, ∑ c, ∑ d, L a b c d * g a b c d) -
        4 * q * ((∑ a, ∑ b, ∑ c, ∑ d, L a b c d * f a b c d) * (∑ a, ∑ b, ∑ c, ∑ d, L a b c d) +
          (∑ a, ∑ b, ∑ c, ∑ d, L a b c d * g a b c d) * (∑ a, ∑ b, ∑ c, ∑ d, L a b c d)) := by
  have h1 := prop2_sum_prod4 (fun a b c d => L a b c d * f a b c d)
    (fun a b c d => L a b c d * g a b c d)
  have h2 := prop2_sum_prod4 (fun a b c d => L a b c d * g a b c d)
    (fun a b c d => L a b c d * f a b c d)
  have h3 := prop2_sum_prod4 (fun a b c d => L a b c d * f a b c d) L
  have h4 := prop2_sum_prod4 (fun a b c d => L a b c d * g a b c d) L
  calc _ = ∑ ya : Bool × Bool, ∑ yb : Bool × Bool, ∑ yc : Bool × Bool, ∑ yd : Bool × Bool,
        (L ya.1 yb.1 yc.1 yd.1 * f ya.1 yb.1 yc.1 yd.1 *
            (L ya.2 yb.2 yc.2 yd.2 * g ya.2 yb.2 yc.2 yd.2) +
          L ya.1 yb.1 yc.1 yd.1 * g ya.1 yb.1 yc.1 yd.1 *
            (L ya.2 yb.2 yc.2 yd.2 * f ya.2 yb.2 yc.2 yd.2) -
          4 * q * (L ya.1 yb.1 yc.1 yd.1 * f ya.1 yb.1 yc.1 yd.1 * L ya.2 yb.2 yc.2 yd.2) -
          4 * q * (L ya.1 yb.1 yc.1 yd.1 * g ya.1 yb.1 yc.1 yd.1 * L ya.2 yb.2 yc.2 yd.2)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [h1, h2, h3, h4]
        ring

/-- The sums of the law of the classes of one site (eq. S37-S42): its total mass is `1`, and the
classes at two leaves differ with probability `2 p (1 - p) (1 - e^{-c d})`, `d` the length of the
path between them. -/
private theorem prop2_L_sums (p c ℓa ℓb ℓc ℓd ℓx : ℝ) :
    (∑ a, ∑ b, ∑ c', ∑ d, prop2_L p c ℓa ℓb ℓc ℓd ℓx a b c' d = 1) ∧
    (∑ a, ∑ b, ∑ c', ∑ d, prop2_L p c ℓa ℓb ℓc ℓd ℓx a b c' d * (if a ≠ b then 1 else 0) =
      2 * p * (1 - p) * (1 - Real.exp (-(c * ℓa)) * Real.exp (-(c * ℓb)))) ∧
    (∑ a, ∑ b, ∑ c', ∑ d, prop2_L p c ℓa ℓb ℓc ℓd ℓx a b c' d * (if c' ≠ d then 1 else 0) =
      2 * p * (1 - p) * (1 - Real.exp (-(c * ℓc)) * Real.exp (-(c * ℓd)))) ∧
    (∑ a, ∑ b, ∑ c', ∑ d, prop2_L p c ℓa ℓb ℓc ℓd ℓx a b c' d * (if a ≠ c' then 1 else 0) =
      2 * p * (1 - p) *
        (1 - Real.exp (-(c * ℓa)) * Real.exp (-(c * ℓc)) * Real.exp (-(c * ℓx)))) ∧
    (∑ a, ∑ b, ∑ c', ∑ d, prop2_L p c ℓa ℓb ℓc ℓd ℓx a b c' d * (if b ≠ d then 1 else 0) =
      2 * p * (1 - p) *
        (1 - Real.exp (-(c * ℓb)) * Real.exp (-(c * ℓd)) * Real.exp (-(c * ℓx)))) ∧
    (∑ a, ∑ b, ∑ c', ∑ d, prop2_L p c ℓa ℓb ℓc ℓd ℓx a b c' d * (if a ≠ d then 1 else 0) =
      2 * p * (1 - p) *
        (1 - Real.exp (-(c * ℓa)) * Real.exp (-(c * ℓd)) * Real.exp (-(c * ℓx)))) ∧
    (∑ a, ∑ b, ∑ c', ∑ d, prop2_L p c ℓa ℓb ℓc ℓd ℓx a b c' d * (if b ≠ c' then 1 else 0) =
      2 * p * (1 - p) *
        (1 - Real.exp (-(c * ℓb)) * Real.exp (-(c * ℓc)) * Real.exp (-(c * ℓx)))) := by
  simp only [prop2_L, prop2_K, Fintype.sum_bool, ne_eq, Bool.true_eq_false, Bool.false_eq_true,
    not_true_eq_false, not_false_eq_true, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]
  generalize Real.exp (-(c * ℓa)) = ea
  generalize Real.exp (-(c * ℓb)) = eb
  generalize Real.exp (-(c * ℓc)) = ec
  generalize Real.exp (-(c * ℓd)) = ed
  generalize Real.exp (-(c * ℓx)) = ex
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- `e^{-c(ℓ₁ + ℓ₂ + ℓ₃ + ℓ₄)}` branch by branch. -/
private theorem prop2_exp4 (c ℓ₁ ℓ₂ ℓ₃ ℓ₄ : ℝ) :
    Real.exp (-c * (ℓ₁ + ℓ₂ + ℓ₃ + ℓ₄)) = Real.exp (-(c * ℓ₁)) * Real.exp (-(c * ℓ₂)) *
      Real.exp (-(c * ℓ₃)) * Real.exp (-(c * ℓ₄)) := by
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  ring_nf

/-- `e^{-c(ℓ₁ + ℓ₂ + ℓ₃ + ℓ₄ + 2ℓ₅)}` branch by branch. -/
private theorem prop2_exp5 (c ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ₅ : ℝ) :
    Real.exp (-c * (ℓ₁ + ℓ₂ + ℓ₃ + ℓ₄ + 2 * ℓ₅)) = Real.exp (-(c * ℓ₁)) * Real.exp (-(c * ℓ₂)) *
      Real.exp (-(c * ℓ₃)) * Real.exp (-(c * ℓ₄)) * Real.exp (-(c * ℓ₅)) ^ 2 := by
  rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  ring_nf

/-- **The LM computation** (eq. S44-S45) for the two-state chain with frequency `p` of `R` and
total rate `c`: the weights of fig. S2 have expected value `8 p² q² e^{-c(ℓa + ℓb + ℓc + ℓd)} -
8 p² q²` for `ab|cd` and `8 p² q² e^{-c(ℓa + ℓb + ℓc + ℓd + 2ℓx)} - 8 p² q²` for `ac|bd` and
`ad|bc`, with `q = 1 - p`. -/
private theorem prop2_lm_core (p c ℓa ℓb ℓc ℓd ℓx : ℝ) :
    (∑ ya : Bool × Bool, ∑ yb : Bool × Bool, ∑ yc : Bool × Bool, ∑ yd : Bool × Bool,
      prop2_L p c ℓa ℓb ℓc ℓd ℓx ya.1 yb.1 yc.1 yd.1 *
        prop2_L p c ℓa ℓb ℓc ℓd ℓx ya.2 yb.2 yc.2 yd.2 * lmWeight id (p * (1 - p)) ya yb yc yd) =
      8 * (p * (1 - p)) ^ 2 * Real.exp (-c * (ℓa + ℓb + ℓc + ℓd)) - 8 * (p * (1 - p)) ^ 2 ∧
    (∑ ya : Bool × Bool, ∑ yb : Bool × Bool, ∑ yc : Bool × Bool, ∑ yd : Bool × Bool,
      prop2_L p c ℓa ℓb ℓc ℓd ℓx ya.1 yb.1 yc.1 yd.1 *
        prop2_L p c ℓa ℓb ℓc ℓd ℓx ya.2 yb.2 yc.2 yd.2 * lmWeight id (p * (1 - p)) ya yc yb yd) =
      8 * (p * (1 - p)) ^ 2 * Real.exp (-c * (ℓa + ℓb + ℓc + ℓd + 2 * ℓx)) -
        8 * (p * (1 - p)) ^ 2 ∧
    (∑ ya : Bool × Bool, ∑ yb : Bool × Bool, ∑ yc : Bool × Bool, ∑ yd : Bool × Bool,
      prop2_L p c ℓa ℓb ℓc ℓd ℓx ya.1 yb.1 yc.1 yd.1 *
        prop2_L p c ℓa ℓb ℓc ℓd ℓx ya.2 yb.2 yc.2 yd.2 * lmWeight id (p * (1 - p)) ya yd yb yc) =
      8 * (p * (1 - p)) ^ 2 * Real.exp (-c * (ℓa + ℓb + ℓc + ℓd + 2 * ℓx)) -
        8 * (p * (1 - p)) ^ 2 := by
  obtain ⟨h1, hab, hcd, hac, hbd, had, hbc⟩ := prop2_L_sums p c ℓa ℓb ℓc ℓd ℓx
  refine ⟨?_, ?_, ?_⟩
  · refine (prop2_pair_gen (prop2_L p c ℓa ℓb ℓc ℓd ℓx) (fun a b _ _ => if a ≠ b then 1 else 0)
      (fun _ _ c' d => if c' ≠ d then 1 else 0) (p * (1 - p))).trans ?_
    simp only [hab, hcd, h1, prop2_exp4]
    ring
  · refine (prop2_pair_gen (prop2_L p c ℓa ℓb ℓc ℓd ℓx) (fun a _ c' _ => if a ≠ c' then 1 else 0)
      (fun _ b _ d => if b ≠ d then 1 else 0) (p * (1 - p))).trans ?_
    simp only [hac, hbd, h1, prop2_exp5]
    ring
  · refine (prop2_pair_gen (prop2_L p c ℓa ℓb ℓc ℓd ℓx) (fun a _ _ d => if a ≠ d then 1 else 0)
      (fun _ b c' _ => if b ≠ c' then 1 else 0) (p * (1 - p))).trans ?_
    simp only [had, hbc, h1, prop2_exp5]
    ring

/-- **Proposition 2 for a strongly two-lumpable model** (eq. S36-S46): if the probability of
moving from `x` into the class `c` is that of the lumped chain of Lemma 1 for the frequencies
`π'`, and `π` gives the classes the frequencies `Π*` of `π'`, the weights of fig. S2 for these
classes have the expected values of eq. S44-S45. -/
private theorem prop2_lm {π π' : Nucleotide → ℝ} {Q : Matrix Nucleotide Nucleotide ℝ}
    {κ : Nucleotide → Bool} {α β : ℝ} (hπ' : IsPosDistribution π')
    (hQ : ∀ t x c, External.KemenySnell1976.toBlock (transition Q t) κ x c =
      transition (lumpedRate π' α β) t (κ x) c)
    (hπ : ∀ c, ∑ x ∈ univ.filter (κ · = c), π x = lumpedFreq π' c) (ℓa ℓb ℓc ℓd ℓx : ℝ) :
    expectedPairWeight π Q ℓa ℓb ℓc ℓd ℓx (lmWeight κ (piR π' * piY π')) =
        8 * piR π' ^ 2 * piY π' ^ 2 * Real.exp (-lm1LumpedRate π' α β * (ℓa + ℓb + ℓc + ℓd)) -
          8 * piR π' ^ 2 * piY π' ^ 2 ∧
    expectedPairWeight π Q ℓa ℓb ℓc ℓd ℓx (toACBD (lmWeight κ (piR π' * piY π'))) =
        8 * piR π' ^ 2 * piY π' ^ 2 *
          Real.exp (-lm1LumpedRate π' α β * (ℓa + ℓb + ℓc + ℓd + 2 * ℓx)) -
          8 * piR π' ^ 2 * piY π' ^ 2 ∧
    expectedPairWeight π Q ℓa ℓb ℓc ℓd ℓx (toADBC (lmWeight κ (piR π' * piY π'))) =
        8 * piR π' ^ 2 * piY π' ^ 2 *
          Real.exp (-lm1LumpedRate π' α β * (ℓa + ℓb + ℓc + ℓd + 2 * ℓx)) -
          8 * piR π' ^ 2 * piY π' ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := prop2_lm_core (piR π') (lm1LumpedRate π' α β) ℓa ℓb ℓc ℓd ℓx
  have hRY := prop2_piY_eq hπ'
  refine ⟨?_, ?_, ?_⟩
  · refine (prop2_lm_regroup hπ' hQ hπ ℓa ℓb ℓc ℓd ℓx
      (lmWeight id (piR π' * piY π'))).trans ?_
    rw [hRY, h1]
    ring
  · refine (prop2_lm_regroup hπ' hQ hπ ℓa ℓb ℓc ℓd ℓx
      (fun ya yb yc yd => lmWeight id (piR π' * piY π') ya yc yb yd)).trans ?_
    rw [hRY, h2]
    ring
  · refine (prop2_lm_regroup hπ' hQ hπ ℓa ℓb ℓc ℓd ℓx
      (fun ya yb yc yd => lmWeight id (piR π' * piY π') ya yd yb yc)).trans ?_
    rw [hRY, h3]
    ring

/-- The classes `R`, `Y` have the frequencies `Π*` of eq. S3. -/
private theorem prop2_fib_RY (π : Nucleotide → ℝ) (c : Bool) :
    ∑ x ∈ univ.filter (classRY · = c), π x = lumpedFreq π c := by
  rw [Finset.sum_filter, prop2_sum4]
  cases c <;> simp [classRY, IsPurine, lumpedFreq, piR, piY]

/-- The total rate `λ` of the lumped chain of LM1 is positive: `λ π_Y` is the rate from `A` into
`Y`, a sum of two positive rates of eq. S1. -/
private theorem prop2_lm1LumpedRate_pos {π : Nucleotide → ℝ} {α β γ δ : ℝ}
    (h : IsLM1Param π α β γ δ) : 0 < lm1LumpedRate π α β := by
  have hR := prop2_piR_pos h.1
  have hY := prop2_piY_pos h.1
  have h1 := h.2 A C (by decide)
  have h2 := h.2 A T (by decide)
  have e : lm1Off π α β γ δ A C + lm1Off π α β γ δ A T = piY π * lm1LumpedRate π α β := by
    simp only [lm1Off, lm1LumpedRate, lmOmega, lmPhi]
    unfold piR piY at *
    field_simp
    ring
  have : 0 < piY π * lm1LumpedRate π α β := e ▸ add_pos h1 h2
  exact pos_of_mul_pos_right this hY.le

/-- **Eq. S44** (`eq:S44`): under LM1 the expected weight of `ab|cd` on the gene tree `ab|cd` is
`8 π_R² π_Y² e^{-λ(ℓa + ℓb + ℓc + ℓd)} - 8 π_R² π_Y²`. -/
theorem eq_S44 {π : Nucleotide → ℝ} {α β γ δ : ℝ} (h : IsLM1Param π α β γ δ)
    (ℓa ℓb ℓc ℓd ℓx : ℝ) :
    expectedPairWeight π (lm1Rate π α β γ δ) ℓa ℓb ℓc ℓd ℓx (lm1Weight π) =
      8 * piR π ^ 2 * piY π ^ 2 * Real.exp (-lm1LumpedRate π α β * (ℓa + ℓb + ℓc + ℓd)) -
        8 * piR π ^ 2 * piY π ^ 2 :=
  (prop2_lm h.1 (lemma1 (α := α) (β := β) (γ := γ) (δ := δ) h.1).2.2.2.2.1 (prop2_fib_RY π)
    ℓa ℓb ℓc ℓd ℓx).1

/-- **Eq. S45** (`eq:S45`): the expected weight of `ac|bd` (and of `ad|bc`) is
`8 π_R² π_Y² e^{-λ(ℓa + ℓb + ℓc + ℓd + 2ℓx)} - 8 π_R² π_Y²`. -/
theorem eq_S45 {π : Nucleotide → ℝ} {α β γ δ : ℝ} (h : IsLM1Param π α β γ δ)
    (ℓa ℓb ℓc ℓd ℓx : ℝ) :
    expectedPairWeight π (lm1Rate π α β γ δ) ℓa ℓb ℓc ℓd ℓx (toACBD (lm1Weight π)) =
        8 * piR π ^ 2 * piY π ^ 2 *
          Real.exp (-lm1LumpedRate π α β * (ℓa + ℓb + ℓc + ℓd + 2 * ℓx)) -
          8 * piR π ^ 2 * piY π ^ 2 ∧
    expectedPairWeight π (lm1Rate π α β γ δ) ℓa ℓb ℓc ℓd ℓx (toADBC (lm1Weight π)) =
        8 * piR π ^ 2 * piY π ^ 2 *
          Real.exp (-lm1LumpedRate π α β * (ℓa + ℓb + ℓc + ℓd + 2 * ℓx)) -
          8 * piR π ^ 2 * piY π ^ 2 :=
  (prop2_lm h.1 (lemma1 (α := α) (β := β) (γ := γ) (δ := δ) h.1).2.2.2.2.1 (prop2_fib_RY π)
    ℓa ℓb ℓc ℓd ℓx).2

/-- **Proposition 2 under LM1** (`prop2`, eq. S46), by lumping (Lemma 1) and the independence of the
two sites. -/
theorem prop2_lm1 {π : Nucleotide → ℝ} {α β γ δ : ℝ} (h : IsLM1Param π α β γ δ)
    (ℓa ℓb ℓc ℓd ℓx : ℝ) :
    expectedPairWeight π (lm1Rate π α β γ δ) ℓa ℓb ℓc ℓd ℓx (lm1Weight π) -
        8 * piR π ^ 2 * piY π ^ 2 * Real.exp (-lm1LumpedRate π α β * (ℓa + ℓb + ℓc + ℓd)) *
          (1 - Real.exp (-(2 * lm1LumpedRate π α β) * ℓx)) =
      expectedPairWeight π (lm1Rate π α β γ δ) ℓa ℓb ℓc ℓd ℓx (toACBD (lm1Weight π)) ∧
    expectedPairWeight π (lm1Rate π α β γ δ) ℓa ℓb ℓc ℓd ℓx (toACBD (lm1Weight π)) =
      expectedPairWeight π (lm1Rate π α β γ δ) ℓa ℓb ℓc ℓd ℓx (toADBC (lm1Weight π)) := by
  obtain ⟨h2, h3⟩ := eq_S45 h ℓa ℓb ℓc ℓd ℓx
  rw [eq_S44 h, h2, h3]
  refine ⟨?_, rfl⟩
  rw [show -lm1LumpedRate π α β * (ℓa + ℓb + ℓc + ℓd + 2 * ℓx) =
      -lm1LumpedRate π α β * (ℓa + ℓb + ℓc + ℓd) + -(2 * lm1LumpedRate π α β) * ℓx by ring,
    Real.exp_add]
  ring

/-- The rate matrix of eq. S47: two independent sites, each lumped to `R`/`Y` with the rates of
eq. S36, as one chain on `RR, RY, YR, YY` (`(true, true) = RR`). -/
def coupledRate (pR pY : ℝ) : Matrix (Bool × Bool) (Bool × Bool) ℝ :=
  fun u v =>
    let r : Bool → Bool → ℝ := fun s t => if s = t then 0 else if t then pR else pY
    if u = v then -(r u.1 (!u.1) + r u.2 (!u.2))
    else if u.2 = v.2 then r u.1 v.1
    else if u.1 = v.1 then r u.2 v.2
    else 0

/-! ### LM1: the chain of eq. S47 -/

/-- **The chain of eq. S47** on `RR, RY, YR, YY`: `exp (s Q)` for the matrix of eq. S47 with total
rate one is the product of two independent two-state chains. -/
private theorem prop2_exp_coupled (p s : ℝ) :
    NormedSpace.exp (s • coupledRate p (1 - p)) =
      Matrix.of fun (u v : Bool × Bool) => prop2_K p s u.1 v.1 * prop2_K p s u.2 v.2 := by
  refine (Matrix.exp_smul_eq_of_hasDerivAt (P := fun s =>
    Matrix.of fun (u v : Bool × Bool) => prop2_K p s u.1 v.1 * prop2_K p s u.2 v.2) ?_ ?_ s).symm
  · ext ⟨a, b⟩ ⟨c, d⟩
    cases a <;> cases b <;> cases c <;> cases d <;> simp [prop2_K]
  · intro t
    refine hasDerivAt_pi.2 fun u => hasDerivAt_pi.2 fun v => ?_
    refine ((prop2_hasDerivAt_K p t u.1 v.1).mul (prop2_hasDerivAt_K p t u.2 v.2)).congr_deriv ?_
    obtain ⟨a, b⟩ := u
    obtain ⟨c, d⟩ := v
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp [Matrix.mul_apply, Fintype.sum_prod_type, prop2_K, coupledRate] <;>
      ring

/-- The transition matrices of the chain of eq. S47. -/
private theorem prop2_transition_coupled {π : Nucleotide → ℝ} (hπ : IsPosDistribution π)
    (c t : ℝ) (u v : Bool × Bool) :
    transition (c • coupledRate (piR π) (piY π)) t u v =
      prop2_K (piR π) (c * t) u.1 v.1 * prop2_K (piR π) (c * t) u.2 v.2 := by
  have h : transition (c • coupledRate (piR π) (piY π)) t =
      NormedSpace.exp ((c * t) • coupledRate (piR π) (1 - piR π)) := by
    rw [transition, smul_smul, mul_comm, prop2_piY_eq hπ]
  rw [h, prop2_exp_coupled]
  rfl

/-- **The pattern law of the chain of eq. S47** is the product of the laws of two independent
sites of the two-state chain (eq. S47-S48). -/
private theorem prop2_coupled_law {π : Nucleotide → ℝ} (hπ : IsPosDistribution π) (c : ℝ)
    (ℓa ℓb ℓc ℓd ℓx : ℝ) (ya yb yc yd : Bool × Bool) :
    quartetPatternProb (fun u : Bool × Bool => lumpedFreq π u.1 * lumpedFreq π u.2)
        (c • coupledRate (piR π) (piY π)) ℓa ℓb ℓc ℓd ℓx ya yb yc yd =
      prop2_L (piR π) c ℓa ℓb ℓc ℓd ℓx ya.1 yb.1 yc.1 yd.1 *
        prop2_L (piR π) c ℓa ℓb ℓc ℓd ℓx ya.2 yb.2 yc.2 yd.2 := by
  simp only [quartetPatternProb, prop2_transition_coupled hπ, prop2_lumpedFreq hπ, prop2_L,
    Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

/-- The lumped pair of LM1 is the chain of eq. S47 (`eq:S47`): the law of the classes of a pair of
sites on the quartet tree is the pattern law of the coupled chain. -/
theorem lumpedPair_eq_coupled {π : Nucleotide → ℝ} {α β γ δ : ℝ} (h : IsLM1Param π α β γ δ)
    (ℓa ℓb ℓc ℓd ℓx : ℝ) (ya yb yc yd : Bool × Bool) :
    (∑ xa ∈ univ.filter (fun x : Nucleotide × Nucleotide => (classRY x.1, classRY x.2) = ya),
      ∑ xb ∈ univ.filter (fun x : Nucleotide × Nucleotide => (classRY x.1, classRY x.2) = yb),
      ∑ xc ∈ univ.filter (fun x : Nucleotide × Nucleotide => (classRY x.1, classRY x.2) = yc),
      ∑ xd ∈ univ.filter (fun x : Nucleotide × Nucleotide => (classRY x.1, classRY x.2) = yd),
        quartetPairProb π (lm1Rate π α β γ δ) ℓa ℓb ℓc ℓd ℓx xa xb xc xd) =
      quartetPatternProb (fun u : Bool × Bool => lumpedFreq π u.1 * lumpedFreq π u.2)
        (lm1LumpedRate π α β • coupledRate (piR π) (piY π)) ℓa ℓb ℓc ℓd ℓx ya yb yc yd := by
  rw [prop2_lumped_pair (lemma1 (α := α) (β := β) (γ := γ) (δ := δ) h.1).2.2.2.2.1
      (prop2_fib_RY π),
    prop2_coupled_law h.1, prop2_L_eq h.1, prop2_L_eq h.1]

/-- The computation with the chain of eq. S47: under its pattern law, the weights of fig. S2 for
the classes have the expected gap `8 π_R² π_Y² e^{-λ(ℓa + ℓb + ℓc + ℓd)} (1 - e^{-2λ ℓx})` between
`ab|cd` and `ac|bd`. -/
private theorem prop2_coupled_gap {π : Nucleotide → ℝ} (hπ : IsPosDistribution π) (lam : ℝ)
    (ℓa ℓb ℓc ℓd ℓx : ℝ) :
    (∑ ya, ∑ yb, ∑ yc, ∑ yd,
        quartetPatternProb (fun u : Bool × Bool => lumpedFreq π u.1 * lumpedFreq π u.2)
          (lam • coupledRate (piR π) (piY π)) ℓa ℓb ℓc ℓd ℓx ya yb yc yd *
        (lmWeight id (piR π * piY π) ya yb yc yd - lmWeight id (piR π * piY π) ya yc yb yd)) =
      8 * piR π ^ 2 * piY π ^ 2 * Real.exp (-lam * (ℓa + ℓb + ℓc + ℓd)) *
        (1 - Real.exp (-(2 * lam) * ℓx)) := by
  obtain ⟨h1, h2, -⟩ := prop2_lm_core (piR π) lam ℓa ℓb ℓc ℓd ℓx
  simp only [prop2_coupled_law hπ, mul_sub, Finset.sum_sub_distrib]
  rw [prop2_piY_eq hπ, h1, h2, show -lam * (ℓa + ℓb + ℓc + ℓd + 2 * ℓx) =
      -lam * (ℓa + ℓb + ℓc + ℓd) + -(2 * lam) * ℓx by ring, Real.exp_add]
  ring

/-- **Eq. S48** (`eq:S48`), the alternative proof of Proposition 2 under LM1 (supplement, after
eq. S46): coupling two independent sites of the two-state chain into the chain of eq. S47 on
`RR, RY, YR, YY`, the expected weights of a pair of sites satisfy
`E[w(ab|cd) - w(ac|bd)] = 8 π_R² π_Y² e^{-λ(ℓa + ℓb + ℓc + ℓd)} (1 - e^{-2λ ℓx})`. The weights of
LM1 depend only on the classes `R`, `Y` of the bases, so the expectation sums the law of the pair
over the fibers of the classes; by eq. S47 (`lumpedPair_eq_coupled`) these sums are the pattern
law of the coupled chain, and the computation with that chain gives the gap. -/
theorem prop2_lm1_coupled {π : Nucleotide → ℝ} {α β γ δ : ℝ} (h : IsLM1Param π α β γ δ)
    (ℓa ℓb ℓc ℓd ℓx : ℝ) :
    expectedPairWeight π (lm1Rate π α β γ δ) ℓa ℓb ℓc ℓd ℓx (lm1Weight π) -
        expectedPairWeight π (lm1Rate π α β γ δ) ℓa ℓb ℓc ℓd ℓx (toACBD (lm1Weight π)) =
      8 * piR π ^ 2 * piY π ^ 2 * Real.exp (-lm1LumpedRate π α β * (ℓa + ℓb + ℓc + ℓd)) *
        (1 - Real.exp (-(2 * lm1LumpedRate π α β) * ℓx)) := by
  set κ : Nucleotide × Nucleotide → Bool × Bool := fun x => (classRY x.1, classRY x.2)
  -- the weights of LM1 depend only on the classes
  have hw : expectedPairWeight π (lm1Rate π α β γ δ) ℓa ℓb ℓc ℓd ℓx (lm1Weight π) -
      expectedPairWeight π (lm1Rate π α β γ δ) ℓa ℓb ℓc ℓd ℓx (toACBD (lm1Weight π)) =
      ∑ xa, ∑ xb, ∑ xc, ∑ xd, quartetPairProb π (lm1Rate π α β γ δ) ℓa ℓb ℓc ℓd ℓx xa xb xc xd *
        (fun ya yb yc yd => lmWeight id (piR π * piY π) ya yb yc yd -
          lmWeight id (piR π * piY π) ya yc yb yd) (κ xa) (κ xb) (κ xc) (κ xd) := by
    simp only [expectedPairWeight, ← Finset.sum_sub_distrib, ← mul_sub]
    rfl
  -- summing the law of the pair over the fibers of the classes, which eq. S47 computes
  rw [hw]
  refine (prop2_regroup κ (quartetPairProb π (lm1Rate π α β γ δ) ℓa ℓb ℓc ℓd ℓx)
    (fun ya yb yc yd => lmWeight id (piR π * piY π) ya yb yc yd -
      lmWeight id (piR π * piY π) ya yc yb yd)).trans ?_
  simp only [κ, lumpedPair_eq_coupled h]
  exact prop2_coupled_gap h.1 _ ℓa ℓb ℓc ℓd ℓx

/-! ### LM2 and LM3: relabelling the bases -/

/-- **Relabelling the states of a rate matrix relabels its transition matrices**: if
`Q' i j = Q (σ i) (σ j)`, the permutation matrix of `σ` intertwines `Q'` and `Q`, so
`exp (t Q') i j = exp (t Q) (σ i) (σ j)`. -/
private theorem prop2_transition_relabel {n : Type*} [Fintype n] [DecidableEq n]
    (σ : Equiv.Perm n) {Q Q' : Matrix n n ℝ} (hQ : ∀ i j, Q' i j = Q (σ i) (σ j)) (t : ℝ)
    (x y : n) : transition Q' t x y = transition Q t (σ x) (σ y) := by
  let V : Matrix n n ℝ := Matrix.of fun i j => if σ i = j then 1 else 0
  have hV : Q' * V = V * Q := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply,
      Fintype.sum_equiv σ _ (fun m => Q (σ i) m * if m = j then 1 else 0)
        (fun k => by simp only [V, Matrix.of_apply, hQ])]
    simp [V]
  have h := congrFun (congrFun (Matrix.exp_smul_mul_eq_mul_exp_smul hV t) x) (σ y)
  simp only [V, Matrix.mul_apply, Matrix.of_apply, σ.injective.eq_iff, mul_ite, mul_one,
    mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte] at h
  exact h

/-- Relabelling the bases of the pattern law by an involution `σ`: the rate matrix `Q'` with
`Q' i j = Q (σ i) (σ j)` and the frequencies `π` give the pattern law of `Q` and `π ∘ σ` at the
relabelled bases. -/
private theorem prop2_pattern_relabel {σ : Equiv.Perm Nucleotide} (hσ : ∀ x, σ (σ x) = x)
    {π : Nucleotide → ℝ} {Q Q' : Matrix Nucleotide Nucleotide ℝ}
    (hQ : ∀ i j, Q' i j = Q (σ i) (σ j)) (ℓa ℓb ℓc ℓd ℓx : ℝ) (xa xb xc xd : Nucleotide) :
    quartetPatternProb π Q' ℓa ℓb ℓc ℓd ℓx xa xb xc xd =
      quartetPatternProb (π ∘ σ) Q ℓa ℓb ℓc ℓd ℓx (σ xa) (σ xb) (σ xc) (σ xd) := by
  unfold quartetPatternProb
  refine Fintype.sum_equiv σ _ _ fun u => Fintype.sum_equiv σ _ _ fun v => ?_
  simp only [prop2_transition_relabel σ hQ, Function.comp_apply, hσ]

/-- **The pattern law and the weights relabel together**: the expected weight of a pair of sites
is unchanged when the rate matrix, the frequencies and the weights are relabelled by `σ`. -/
private theorem prop2_pair_relabel {σ : Equiv.Perm Nucleotide} (hσ : ∀ x, σ (σ x) = x)
    {π : Nucleotide → ℝ} {Q Q' : Matrix Nucleotide Nucleotide ℝ}
    (hQ : ∀ i j, Q' i j = Q (σ i) (σ j)) (ℓa ℓb ℓc ℓd ℓx : ℝ)
    (w w' : Nucleotide × Nucleotide → Nucleotide × Nucleotide → Nucleotide × Nucleotide →
      Nucleotide × Nucleotide → ℝ)
    (hw : ∀ xa xb xc xd, w xa xb xc xd = w' (σ xa.1, σ xa.2) (σ xb.1, σ xb.2) (σ xc.1, σ xc.2)
      (σ xd.1, σ xd.2)) :
    expectedPairWeight π Q' ℓa ℓb ℓc ℓd ℓx w = expectedPairWeight (π ∘ σ) Q ℓa ℓb ℓc ℓd ℓx w' := by
  unfold expectedPairWeight
  exact Fintype.sum_equiv (σ.prodCongr σ) _ _ fun xa => Fintype.sum_equiv (σ.prodCongr σ) _ _
    fun xb => Fintype.sum_equiv (σ.prodCongr σ) _ _ fun xc =>
      Fintype.sum_equiv (σ.prodCongr σ) _ _ fun xd => by
        rw [hw]
        simp only [quartetPairProb, prop2_pattern_relabel hσ hQ]
        rfl

/-- **Proposition 2 under LM2** (`prop2`), by relabelling: LM2 is LM1 at the frequencies
`π ∘ swapGT` with `G` and `T` exchanged, and the pattern law and the weights relabel together. -/
theorem prop2_lm2 {π : Nucleotide → ℝ} {α β γ δ : ℝ} (h : IsLM1Param (π ∘ swapGT) α β γ δ)
    (ℓa ℓb ℓc ℓd ℓx : ℝ) :
    expectedPairWeight π (lm2Rate π α β γ δ) ℓa ℓb ℓc ℓd ℓx (lm2Weight π) -
        8 * (π A + π T) ^ 2 * (π C + π G) ^ 2 *
          Real.exp (-lm1LumpedRate (π ∘ swapGT) α β * (ℓa + ℓb + ℓc + ℓd)) *
          (1 - Real.exp (-(2 * lm1LumpedRate (π ∘ swapGT) α β) * ℓx)) =
      expectedPairWeight π (lm2Rate π α β γ δ) ℓa ℓb ℓc ℓd ℓx (toACBD (lm2Weight π)) ∧
    expectedPairWeight π (lm2Rate π α β γ δ) ℓa ℓb ℓc ℓd ℓx (toACBD (lm2Weight π)) =
      expectedPairWeight π (lm2Rate π α β γ δ) ℓa ℓb ℓc ℓd ℓx (toADBC (lm2Weight π)) := by
  have hσ : Function.Involutive swapGT := fun x => by cases x <;> rfl
  have e := fun w w' hw => prop2_pair_relabel (σ := hσ.toPerm swapGT) hσ (π := π)
    (Q := lm1Rate (π ∘ swapGT) α β γ δ) (Q' := lm2Rate π α β γ δ) (fun _ _ => rfl)
    ℓa ℓb ℓc ℓd ℓx w w' hw
  rw [e (lm2Weight π) (lm1Weight (π ∘ swapGT)) (fun _ _ _ _ => rfl),
    e (toACBD (lm2Weight π)) (toACBD (lm1Weight (π ∘ swapGT))) (fun _ _ _ _ => rfl),
    e (toADBC (lm2Weight π)) (toADBC (lm1Weight (π ∘ swapGT))) (fun _ _ _ _ => rfl)]
  exact prop2_lm1 h ℓa ℓb ℓc ℓd ℓx

/-- **Proposition 2 under LM3** (`prop2`), by relabelling: LM3 is LM1 at the frequencies
`π ∘ swapGC` with `G` and `C` exchanged, and the pattern law and the weights relabel together. -/
theorem prop2_lm3 {π : Nucleotide → ℝ} {α β γ δ : ℝ} (h : IsLM1Param (π ∘ swapGC) α β γ δ)
    (ℓa ℓb ℓc ℓd ℓx : ℝ) :
    expectedPairWeight π (lm3Rate π α β γ δ) ℓa ℓb ℓc ℓd ℓx (lm3Weight π) -
        8 * (π A + π C) ^ 2 * (π G + π T) ^ 2 *
          Real.exp (-lm1LumpedRate (π ∘ swapGC) α β * (ℓa + ℓb + ℓc + ℓd)) *
          (1 - Real.exp (-(2 * lm1LumpedRate (π ∘ swapGC) α β) * ℓx)) =
      expectedPairWeight π (lm3Rate π α β γ δ) ℓa ℓb ℓc ℓd ℓx (toACBD (lm3Weight π)) ∧
    expectedPairWeight π (lm3Rate π α β γ δ) ℓa ℓb ℓc ℓd ℓx (toACBD (lm3Weight π)) =
      expectedPairWeight π (lm3Rate π α β γ δ) ℓa ℓb ℓc ℓd ℓx (toADBC (lm3Weight π)) := by
  have hσ : Function.Involutive swapGC := fun x => by cases x <;> rfl
  have e := fun w w' hw => prop2_pair_relabel (σ := hσ.toPerm swapGC) hσ (π := π)
    (Q := lm1Rate (π ∘ swapGC) α β γ δ) (Q' := lm3Rate π α β γ δ) (fun _ _ => rfl)
    ℓa ℓb ℓc ℓd ℓx w w' hw
  rw [e (lm3Weight π) (lm1Weight (π ∘ swapGC)) (fun _ _ _ _ => rfl),
    e (toACBD (lm3Weight π)) (toACBD (lm1Weight (π ∘ swapGC))) (fun _ _ _ _ => rfl),
    e (toADBC (lm3Weight π)) (toADBC (lm1Weight (π ∘ swapGC))) (fun _ _ _ _ => rfl)]
  exact prop2_lm1 h ℓa ℓb ℓc ℓd ℓx

/-- **Proposition 2** (`prop2`, eq. S21 and the form of eq. S17), for single sites: for JC69 and
F84 with their weights, there are `α, β, γ > 0` such that on every gene tree `ab|cd` the expected
weight of `ab|cd` exceeds those of `ac|bd` and `ad|bc`, which are equal, by
`γ e^{-α(ℓa + ℓb + ℓc + ℓd)} (1 - e^{-β ℓx})`. -/
theorem prop2_site {π : Nucleotide → ℝ} {Q : Matrix Nucleotide Nucleotide ℝ}
    {w : Nucleotide → Nucleotide → Nucleotide → Nucleotide → ℝ}
    (h : (π = uniformFreq ∧ Q = jc69Rate ∧ w = jcWeight) ∨
      ∃ κ, 0 ≤ κ ∧ IsPosDistribution π ∧ Q = f84Rate π κ ∧ w = f84Weight π) :
    ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ ∀ ℓa ℓb ℓc ℓd ℓx : ℝ,
      expectedSiteWeight π Q ℓa ℓb ℓc ℓd ℓx w -
          γ * Real.exp (-α * (ℓa + ℓb + ℓc + ℓd)) * (1 - Real.exp (-β * ℓx)) =
        expectedSiteWeight π Q ℓa ℓb ℓc ℓd ℓx (toACBD w) ∧
      expectedSiteWeight π Q ℓa ℓb ℓc ℓd ℓx (toACBD w) =
        expectedSiteWeight π Q ℓa ℓb ℓc ℓd ℓx (toADBC w) := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨κ, hκ, hπ, rfl, rfl⟩
  · exact ⟨4 / 3, 4 / 3, 3 / 4, by norm_num, by norm_num, by norm_num, prop2_jc69⟩
  · have hlam := prop2_f84Lambda_pos hπ hκ
    have := hπ.1 A
    have := hπ.1 G
    have := hπ.1 C
    have := hπ.1 T
    refine ⟨f84Lambda π κ * (1 + κ), f84Lambda π κ, 8 * π A * π C * π G * π T * piR π * piY π,
      by positivity, hlam, by unfold piR piY; positivity, prop2_f84 hπ⟩

/-- **Proposition 2** (`prop2`, eq. S21, S17), for pairs of sites under the LM models. -/
theorem prop2_pair {π : Nucleotide → ℝ} {Q : Matrix Nucleotide Nucleotide ℝ}
    {w : Nucleotide × Nucleotide → Nucleotide × Nucleotide → Nucleotide × Nucleotide →
      Nucleotide × Nucleotide → ℝ}
    (h : ∃ α β γ δ,
      (IsLM1Param π α β γ δ ∧ Q = lm1Rate π α β γ δ ∧ w = lm1Weight π) ∨
      (IsLM1Param (π ∘ swapGT) α β γ δ ∧ Q = lm2Rate π α β γ δ ∧ w = lm2Weight π) ∨
      (IsLM1Param (π ∘ swapGC) α β γ δ ∧ Q = lm3Rate π α β γ δ ∧ w = lm3Weight π)) :
    ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ ∀ ℓa ℓb ℓc ℓd ℓx : ℝ,
      expectedPairWeight π Q ℓa ℓb ℓc ℓd ℓx w -
          γ * Real.exp (-α * (ℓa + ℓb + ℓc + ℓd)) * (1 - Real.exp (-β * ℓx)) =
        expectedPairWeight π Q ℓa ℓb ℓc ℓd ℓx (toACBD w) ∧
      expectedPairWeight π Q ℓa ℓb ℓc ℓd ℓx (toACBD w) =
        expectedPairWeight π Q ℓa ℓb ℓc ℓd ℓx (toADBC w) := by
  obtain ⟨α, β, γ, δ, ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩⟩ := h
  · have hl := prop2_lm1LumpedRate_pos h
    have hR := prop2_piR_pos h.1
    have hY := prop2_piY_pos h.1
    exact ⟨lm1LumpedRate π α β, 2 * lm1LumpedRate π α β, 8 * piR π ^ 2 * piY π ^ 2, hl,
      by positivity, by positivity, prop2_lm1 h⟩
  · have hl := prop2_lm1LumpedRate_pos h
    have hA : 0 < π A := h.1.1 A
    have hT : 0 < π T := h.1.1 G
    have hC : 0 < π C := h.1.1 C
    have hG : 0 < π G := h.1.1 T
    exact ⟨lm1LumpedRate (π ∘ swapGT) α β, 2 * lm1LumpedRate (π ∘ swapGT) α β,
      8 * (π A + π T) ^ 2 * (π C + π G) ^ 2, hl, by positivity, by positivity, prop2_lm2 h⟩
  · have hl := prop2_lm1LumpedRate_pos h
    have hA : 0 < π A := h.1.1 A
    have hC : 0 < π C := h.1.1 G
    have hG : 0 < π G := h.1.1 C
    have hT : 0 < π T := h.1.1 T
    exact ⟨lm1LumpedRate (π ∘ swapGC) α β, 2 * lm1LumpedRate (π ∘ swapGC) α β,
      8 * (π A + π C) ^ 2 * (π G + π T) ^ 2, hl, by positivity, by positivity, prop2_lm3 h⟩

/-- **Premise 2 of Theorem 1** (`thm1:premises`): the weights are bounded, `|w| ≤ 2` for every
CASTER scheme with frequencies summing to one (JC69: `1`; F84: `|φ_R φ_Y + φ_Y φ_R| ≤ 2`;
LM: `|δδ' + δ'δ - 4p(δ + δ')| ≤ 2`, `p ≤ 1/4`). -/
theorem weights_bounded {π : Nucleotide → ℝ} (hπ : IsPosDistribution π) :
    (∀ xa xb xc xd, |jcWeight xa xb xc xd| ≤ 2) ∧ (∀ xa xb xc xd, |f84Weight π xa xb xc xd| ≤ 2) ∧
      (∀ xa xb xc xd, |lm1Weight π xa xb xc xd| ≤ 2) ∧
      (∀ xa xb xc xd, |lm2Weight π xa xb xc xd| ≤ 2) ∧
      (∀ xa xb xc xd, |lm3Weight π xa xb xc xd| ≤ 2) := by
  have hA := hπ.1 A
  have hG := hπ.1 G
  have hC := hπ.1 C
  have hT := hπ.1 T
  have hs := hπ.2
  rw [prop2_sum4] at hs
  have hphiR : ∀ x y, |phiR π x y| ≤ 1 := by
    intro x y
    unfold phiR
    split_ifs <;> rw [abs_le] <;> constructor <;>
      nlinarith [mul_pos hA hG, sq_nonneg (π A - π G),
        mul_nonneg (add_pos hA hG).le (by linarith : (0 : ℝ) ≤ 1 - π A - π G)]
  have hphiY : ∀ x y, |phiY π x y| ≤ 1 := by
    intro x y
    unfold phiY
    split_ifs <;> rw [abs_le] <;> constructor <;>
      nlinarith [mul_pos hC hT, sq_nonneg (π C - π T),
        mul_nonneg (add_pos hC hT).le (by linarith : (0 : ℝ) ≤ 1 - π C - π T)]
  have hlm : ∀ (κ : Nucleotide → Bool) (p : ℝ), 0 ≤ p → p ≤ 1 / 4 →
      ∀ xa xb xc xd, |lmWeight κ p xa xb xc xd| ≤ 2 := by
    intro κ p h0 h1 xa xb xc xd
    unfold lmWeight differFst differSnd
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  refine ⟨fun xa xb xc xd => ?_, fun xa xb xc xd => ?_, hlm _ _ ?_ ?_, hlm _ _ ?_ ?_,
    hlm _ _ ?_ ?_⟩
  · unfold jcWeight
    split_ifs <;> norm_num
  · rw [f84Weight_eq_phi]
    have h1 := abs_add_le (phiR π xa xb * phiY π xc xd) (phiY π xa xb * phiR π xc xd)
    rw [abs_mul, abs_mul] at h1
    nlinarith [hphiR xa xb, hphiR xc xd, hphiY xa xb, hphiY xc xd, abs_nonneg (phiR π xa xb),
      abs_nonneg (phiR π xc xd), abs_nonneg (phiY π xa xb), abs_nonneg (phiY π xc xd)]
  · unfold piR piY
    positivity
  · unfold piR piY
    nlinarith [sq_nonneg (π A + π G - π C - π T)]
  · positivity
  · nlinarith [sq_nonneg (π A + π T - π C - π G)]
  · positivity
  · nlinarith [sq_nonneg (π A + π C - π G - π T)]

end Caster
