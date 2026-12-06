module

public import Caster.Defs
public import Caster.BridgeData

/-! # CASTER (Zhang, Nielsen, Mirarab 2025): the proofs of the statements of record

Restates each theorem of `Caster.Challenge` word for word, in the namespace `CasterChallenge`, and
proves it from the library's corresponding theorem (formalize-math-paper, Phase 6), through the
agreement of the Challenge's definitions with those of the library (`Caster.Bridge`,
`Caster.BridgeTrees`, `Caster.BridgeData`). It is the entry point of the library.

* `theorem1_site`, `theorem1_pair`: `Caster.theorem1_site`, `Caster.theorem1_pair`
  (`Caster.Consistency`). The law of the data of one gene, read on the library's bases, is the
  library's (`Caster.Bridge.map_siteGeneLaw`), and so is CASTER's score; so the event of Theorem 1
  has the library's probability (`Caster.Bridge.prob_siteEvent_eq`,
  `Caster.Bridge.prob_pairEvent_eq`).
* `prop2_site`, `prop2_pair`, `printed_not_prop2`: `Caster.prop2_site`, `Caster.prop2_pair`,
  `Caster.printed_not_prop2` (`Caster.Prop2`), through the expected weights of the library
  (`Caster.Bridge.expectedSiteWeight_eq`, `Caster.Bridge.expectedPairWeight_eq`).
* `lemma1`: `Caster.lemma1` (`Caster.Models`), whose lumpability is Kemeny and Snell's
  (`External.KemenySnell1976.IsLumpable`): reindexing the states preserves it
  (`Caster.Bridge.isLumpable_of`, `Caster.Bridge.toBlock_eq`).
* `figS1_unique_false`, `figS1_unique`: `Caster.figS1_unique_false`, `Caster.figS1_unique`
  (`Caster.FigS1`), through the gaps of the library (`Caster.Bridge.felsenstein_eq`,
  `Caster.Bridge.farris_eq`).
-/

@[expose] public noncomputable section

namespace CasterChallenge

open Finset MeasureTheory ProbabilityTheory Filter Topology Nucleotide
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **Theorem 1**, for CASTER-site: on a binary species tree `σ`, with genes independent and
identically distributed (each with its sources of the coalescent, its parameters drawn from `ν`
satisfying Remark 2, and one site on its gene tree), the probability that the unrooted species tree
is the only binary tree that maximizes CASTER's score tends to one. -/
theorem theorem1_site {σ : SpeciesTree X} (hσ : σ.IsBinary) {Ω' : Type*} [MeasurableSpace Ω']
    {ν : Measure Ω'} {ρ : Ω' → MSCRateField X} {s : Ω' → SiteScheme}
    (hρ : IsRateLaw ν ρ) (hs : IsSiteSchemeLaw s) :
    Tendsto (fun k => Measure.infinitePi (fun _ : ℕ => siteGeneLaw σ ν ρ s)
        {g | IsUniqueMax (siteScore s k g) (unroot σ.clusters)}) atTop (𝓝 1) := by
  exact (Caster.theorem1_site (Caster.Bridge.isBinary_toLibSpeciesTree hσ)
    (Caster.Bridge.isRateLaw_toLib hρ) (Caster.Bridge.isSiteSchemeLaw_toLib hs)).congr
    fun k => (Caster.Bridge.prob_siteEvent_eq hρ hs k).symm

/-- **Theorem 1**, for CASTER-pair under the LM models. -/
theorem theorem1_pair {σ : SpeciesTree X} (hσ : σ.IsBinary) {Ω' : Type*} [MeasurableSpace Ω']
    {ν : Measure Ω'} {ρ : Ω' → MSCRateField X} {s : Ω' → PairScheme}
    (hρ : IsRateLaw ν ρ) (hs : IsPairSchemeLaw s) :
    Tendsto (fun k => Measure.infinitePi (fun _ : ℕ => pairGeneLaw σ ν ρ s)
        {g | IsUniqueMax (pairScore s k g) (unroot σ.clusters)}) atTop (𝓝 1) := by
  exact (Caster.theorem1_pair (Caster.Bridge.isBinary_toLibSpeciesTree hσ)
    (Caster.Bridge.isRateLaw_toLib hρ) (Caster.Bridge.isPairSchemeLaw_toLib hs)).congr
    fun k => (Caster.Bridge.prob_pairEvent_eq hρ hs k).symm

/-- **Proposition 2**, for single sites under JC69 and F84 with their weights. -/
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
  obtain ⟨α, β, γ, hα, hβ, hγ, h'⟩ := Caster.prop2_site (Caster.Bridge.siteCaster_toLib h)
  refine ⟨α, β, γ, hα, hβ, hγ, fun ℓa ℓb ℓc ℓd ℓx => ?_⟩
  simp only [Caster.Bridge.expectedSiteWeight_eq, Caster.Bridge.toLibWeight_toACBD,
    Caster.Bridge.toLibWeight_toADBC]
  exact h' ℓa ℓb ℓc ℓd ℓx

/-- **Proposition 2**, for pairs of sites under the LM models with their weights. -/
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
  obtain ⟨α, β, γ, hα, hβ, hγ, h'⟩ := Caster.prop2_pair (Caster.Bridge.pairCaster_toLib h)
  refine ⟨α, β, γ, hα, hβ, hγ, fun ℓa ℓb ℓc ℓd ℓx => ?_⟩
  simp only [Caster.Bridge.expectedPairWeight_eq, Caster.Bridge.toLibPairWeight_toACBD,
    Caster.Bridge.toLibPairWeight_toADBC]
  exact h' ℓa ℓb ℓc ℓd ℓx

/-- **Lemma 1**: lumping LM1 into purines and pyrimidines, for every branch length the transition
matrix is lumpable (Kemeny and Snell) and the lumped chain has the transition matrix of `Q*`, whose
stationary distribution is `Π*` (eq. S3). -/
theorem lemma1 {π : Nucleotide → ℝ} {α β γ δ : ℝ} (hπ : IsPosDistribution π) :
    (∀ t : ℝ, IsLumpable (transition (lm1Rate π α β γ δ) t) classRY) ∧
    (∀ (t : ℝ) (x : Nucleotide) (c : Bool),
      toBlock (transition (lm1Rate π α β γ δ) t) classRY x c =
        lumpedTransition (lumpedRate π α β) t (classRY x) c) ∧
    ∀ v, ∑ u, lumpedFreq π u * lumpedRate π α β u v = 0 := by
  obtain ⟨-, -, -, hl, hb, hs⟩ := Caster.lemma1 (α := α) (β := β) (γ := γ) (δ := δ)
    (Caster.Bridge.isPosDistribution_toLibFreq hπ)
  have ht : ∀ t, Matrix.reindex Caster.Bridge.nucEquiv Caster.Bridge.nucEquiv
      (transition (lm1Rate π α β γ δ) t) =
        Phylogenetics.transition (Caster.lm1Rate (Caster.Bridge.toLibFreq π) α β γ δ) t := by
    intro t
    rw [← Caster.Bridge.lm1Rate_eq]
    exact Caster.Bridge.toLibMatrix_transition _ t
  refine ⟨fun t => Caster.Bridge.isLumpable_of Caster.Bridge.nucEquiv ?_, fun t x c => ?_,
    fun v => ?_⟩
  · rw [ht, Caster.Bridge.classRY_comp]
    exact hl t
  · rw [Caster.Bridge.toBlock_eq Caster.Bridge.nucEquiv, ht, Caster.Bridge.classRY_comp, hb]
    cases x <;> rfl
  · rw [Caster.Bridge.lumpedFreq_eq, Caster.Bridge.lumpedRate_eq]
    exact hs v

/-- **The F84 weights printed in Fig. 1D fail Proposition 2**: with some positive frequencies,
`κ = 0` (F81) and a gene tree `ab|cd`, the printed weights give `ac|bd` a larger expected weight
than `ab|cd`. -/
theorem printed_not_prop2 :
    ∃ (π : Nucleotide → ℝ) (ℓa ℓb ℓc ℓd ℓx : ℝ), IsPosDistribution π ∧ 0 < ℓa ∧ 0 < ℓb ∧ 0 < ℓc ∧
      0 < ℓd ∧ 0 < ℓx ∧
      expectedSiteWeight π (f84Rate π 0) ℓa ℓb ℓc ℓd ℓx (f84PrintedWeight π) <
        expectedSiteWeight π (f84Rate π 0) ℓa ℓb ℓc ℓd ℓx (toACBD (f84PrintedWeight π)) := by
  obtain ⟨π, ℓa, ℓb, ℓc, ℓd, ℓx, hπ, ha, hb, hc, hd, hx, hlt⟩ := Caster.printed_not_prop2
  refine ⟨π ∘ Caster.Bridge.nucEquiv, ℓa, ℓb, ℓc, ℓd, ℓx,
    Caster.Bridge.isPosDistribution_comp hπ, ha, hb, hc, hd, hx, ?_⟩
  rw [Caster.Bridge.expectedSiteWeight_eq, Caster.Bridge.expectedSiteWeight_eq,
    Caster.Bridge.f84Rate_eq, Caster.Bridge.toLibWeight_toACBD,
    Caster.Bridge.toLibWeight_f84PrintedWeight, Caster.Bridge.toLibFreq_comp]
  exact hlt

/-- **Fig. S1's uniqueness claim fails on its range**: a weight other than `-1/2` has positive
gaps on both zone trees for every `r ∈ [1, 12)`. -/
theorem figS1_unique_false :
    ∃ x : ℝ, x ≠ -1 / 2 ∧ ∀ r, 1 ≤ r → r < 12 → 0 < felsenstein x r ∧ 0 < farris x r := by
  simp only [Caster.Bridge.felsenstein_eq, Caster.Bridge.farris_eq]
  exact Caster.figS1_unique_false

/-- **Fig. S1's uniqueness over all `r ≥ 1`**: `-1/2` is the only weight with positive gaps on
both zone trees for every `r ≥ 1`. -/
theorem figS1_unique (x : ℝ) :
    (∀ r, 1 ≤ r → 0 < felsenstein x r ∧ 0 < farris x r) ↔ x = -1 / 2 := by
  simp only [Caster.Bridge.felsenstein_eq, Caster.Bridge.farris_eq]
  exact Caster.figS1_unique x

end CasterChallenge
