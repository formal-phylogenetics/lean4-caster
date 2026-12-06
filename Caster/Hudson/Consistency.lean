module

public import Caster.Hudson.Equilibrium
public import Caster.Hudson.Genome
public import Caster.Linkage

/-!
# Consistency of CASTER-site under the coalescent with recombination

Zhang, Nielsen, Mirarab (2025), main text p. 8: "CASTER can be shown statistically consistent
under the Hudson coalescent model"; supplementary p. S5. The data are those of
`Caster.Hudson.Genome`: CASTER-site, each site a unit, with the parameters of the sites independent
and identically distributed.

* `hudsonGenomeLaw_equilibrium`: there is a constant `C` (that of `hudson_equilibrium`) such that
  the data of two sites `i < j` of a genome with total recombination rate `R > 0` between them are
  within `C / R` of independence on every measurable set: `hudson_equilibrium` for their
  genealogies, and `hudsonGenomeLaw_pair_le`.
* `caster_consistent_hudson` (`supp:hudson`): with recombination rates bounded below by `r₀ > 0`,
  the probability that the species tree is the only binary tree that maximizes CASTER-site's score
  over the `k` sites of a genome tends to one as `k` grows. The sites are linked (`IsLinked`) with
  `δ d = C / (r₀ d)` for `C ≥ 0`, since the total rate between the sites `i < j` is at least
  `r₀ (j - i)`, and `consistent_of_linked_weights` applies with premise 3 from `premise3_site`.
-/
@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory Filter Topology Phylogenetics Wastral
open scoped ENNReal

namespace Caster.Hudson

variable {X : Type*} [Fintype X] [DecidableEq X] {Ω' : Type*} [MeasurableSpace Ω']

/-- **Linkage equilibrium of the data of a genome**: there is a constant `C` such that for every
genome of `k` sites with recombination rates `r b ≥ 0` and every two sites `i < j` with total rate
`R = ∑_{i ≤ b < j} r b > 0` between them, the joint law of the parameters and patterns of the two
sites is within `C / R` of the product of their laws on every measurable set. -/
theorem hudsonGenomeLaw_equilibrium (σ : SpeciesTree X) {ν : Measure Ω'}
    {ρ : Ω' → MSCRateField X} {s : Ω' → SiteScheme} (hρ : IsRateLaw ν ρ)
    (hs : IsSiteSchemeLaw s) :
    ∃ C : ℝ, ∀ (k : ℕ) (r : ℕ → ℝ), (∀ b, 0 ≤ r b) → ∀ i j : Fin k, i < j →
      0 < ∑ b ∈ Finset.Ico (i : ℕ) j, r b →
      ∀ S : Set ((Ω' × (X → Nucleotide)) × (Ω' × (X → Nucleotide))), MeasurableSet S →
        |((hudsonGenomeLaw σ r ν ρ s k).map fun g => (g i, g j)).real S -
          (((siteGeneLaw σ ν ρ s).map fun e => (e.1.2, e.2)).prod
            ((siteGeneLaw σ ν ρ s).map fun e => (e.1.2, e.2))).real S| ≤
          C / ∑ b ∈ Finset.Ico (i : ℕ) j, r b := by
  obtain ⟨C, hC⟩ := hudson_equilibrium σ
  exact ⟨C, fun k r hr i j hij hR S hS =>
    hudsonGenomeLaw_pair_le σ hr hρ hs hij.ne (fun S' hS' => hC k r hr i j hij hR S' hS') hS⟩

/-- **CASTER is statistically consistent under the Hudson coalescent** (`supp:hudson`), for
CASTER-site, where each site of the genome is a unit of the score. On a binary species tree `σ`,
take a genome whose sites have their genealogies from the multispecies coalescent with
recombination, with recombination rates between adjacent sites bounded below, `r b ≥ r₀ > 0`, and
whose parameters are independent and identically distributed with a law `ν` satisfying Remark 2,
independent of the genealogies (a single parameter fixed for the whole genome is the case of a Dirac
law `ν`). Then
the probability that the unrooted species tree is the only binary tree that maximizes CASTER-site's
score over the `k` sites of the genome tends to one as `k` grows. -/
theorem caster_consistent_hudson {σ : SpeciesTree X} (hσ : σ.IsBinary) {r : ℕ → ℝ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hr : ∀ b, r₀ ≤ r b) {ν : Measure Ω'} {ρ : Ω' → MSCRateField X}
    {s : Ω' → SiteScheme} (hρ : IsRateLaw ν ρ) (hs : IsSiteSchemeLaw s) :
    Tendsto (fun k => hudsonGenomeLaw σ r ν ρ s k {g | IsUniqueMax (fun T => ∑ i : Fin k,
        quartetSupport (fun q => quartetWeight (s (g i).1).w q (g i).2) T) (unroot σ.clusters)})
      atTop (𝓝 1) := by
  have := hρ.probability
  have hr0 : ∀ b, 0 ≤ r b := fun b => hr₀.le.trans (hr b)
  obtain ⟨C, hC⟩ := hudsonGenomeLaw_equilibrium σ hρ hs
  set μ : Measure (Ω' × (X → Nucleotide)) := (siteGeneLaw σ ν ρ s).map fun e => (e.1.2, e.2)
    with hμ_def
  have : IsProbabilityMeasure μ := by
    have := isProbabilityMeasure_siteGeneLaw (σ := σ) hρ hs
    rw [hμ_def]
    infer_instance
  set C' : ℝ := max C 0 with hC'
  set δ : ℕ → ℝ := fun d => C' / (r₀ * d) with hδ
  -- The data of two sites `i < j` are within `δ (j - i)` of independence.
  have hlt : ∀ (k : ℕ) (i j : Fin k), i < j → ∀ S, MeasurableSet S →
      |((hudsonGenomeLaw σ r ν ρ s k).map fun g => (g i, g j)).real S - (μ.prod μ).real S| ≤
        δ (Nat.dist i j) := by
    intro k i j hij S hS
    have hij' : (i : ℕ) < j := hij
    have hR : r₀ * ((j : ℕ) - (i : ℕ) : ℕ) ≤ ∑ b ∈ Finset.Ico (i : ℕ) j, r b := by
      have := Finset.card_nsmul_le_sum (Finset.Ico (i : ℕ) j) r r₀ fun b _ => hr b
      rwa [Nat.card_Ico, nsmul_eq_mul, mul_comm] at this
    have hpos : 0 < r₀ * ((j : ℕ) - (i : ℕ) : ℕ) :=
      mul_pos hr₀ (Nat.cast_pos.2 (Nat.sub_pos_of_lt hij'))
    refine (hC k r hr0 i j hij (hpos.trans_le hR) S hS).trans ?_
    rw [hδ, Nat.dist_eq_sub_of_le hij'.le]
    calc C / ∑ b ∈ Finset.Ico (i : ℕ) j, r b ≤ C' / ∑ b ∈ Finset.Ico (i : ℕ) j, r b :=
          div_le_div_of_nonneg_right (le_max_left C 0) (hpos.trans_le hR).le
      _ ≤ C' / (r₀ * ((j : ℕ) - (i : ℕ) : ℕ)) :=
          div_le_div_of_nonneg_left (le_max_right C 0) hpos hR
  have hG : IsLinked μ (fun k => hudsonGenomeLaw σ r ν ρ s k) δ := by
    refine ⟨fun k => isProbabilityMeasure_hudsonGenomeLaw σ hr0 hρ hs k,
      fun k i => hudsonGenomeLaw_map_eval σ hr0 hρ hs i, fun k i j hij S hS => ?_, ?_⟩
    · rcases lt_or_gt_of_ne hij with h | h
      · exact hlt k i j h S hS
      · have hm : Measurable fun g : Fin k → Ω' × (X → Nucleotide) => (g j, g i) :=
          (measurable_pi_apply j).prodMk (measurable_pi_apply i)
        have h1 : (hudsonGenomeLaw σ r ν ρ s k).map (fun g => (g i, g j)) =
            ((hudsonGenomeLaw σ r ν ρ s k).map fun g => (g j, g i)).map Prod.swap := by
          rw [Measure.map_map measurable_swap hm]
          rfl
        rw [h1, ← Measure.prod_swap (μ := μ) (ν := μ), Measure.map_apply measurable_swap hS,
          Measure.map_apply measurable_swap hS, Nat.dist_comm]
        exact hlt k j i h _ (measurable_swap hS)
    · exact tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.const_mul_atTop hr₀)
  set F : QuartetTree X → Ω' × (X → Nucleotide) → ℝ :=
    fun q e => quartetWeight (s e.1).w q e.2 with hF
  have hFm : ∀ q, Measurable (F q) := fun q =>
    measurable_from_prod_countable_left fun m => measurable_quartetWeight_param hs.measurable_w q m
  have hFB : ∀ q e, |F q e| ≤ Fintype.card (X × X × X × X) * 2 := fun q e =>
    abs_quartetWeight_le (by norm_num) (abs_siteWeight_le (hs.caster _)) q _
  have hproj : Measurable fun e : (MSCSources X × Ω') × (X → Nucleotide) => (e.1.2, e.2) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have hμ : ∀ q r : QuartetTree X, Displays (unroot σ.clusters) q → r ∈ q.alternatives →
      ∫ e, F r e ∂μ < ∫ e, F q e ∂μ := by
    intro q r hq hr
    rw [hμ_def, integral_map hproj.aemeasurable (hFm r).aestronglyMeasurable,
      integral_map hproj.aemeasurable (hFm q).aestronglyMeasurable]
    exact premise3_site hσ hρ hs hq hr
  exact consistent_of_linked_weights hσ hFm hFB hμ hG

end Caster.Hudson
