module

public import Caster.Hudson.PairsTree
public import Caster.Hudson.PairGenome

/-!
# Linkage equilibrium between two pairs of sites

Two pairs of sites `A = {i, i'}` and `B = {j, j'}`, with `i < i' < j < j'` and total recombination
rate `R = ∑_{i' ≤ b < j} r b` between them, have genealogies whose joint law is within `C / R` of
the product of the joint laws of the genealogies of `A` and of `B`, on every measurable set, with
`C` depending only on the species tree `σ` (`hudson_equilibrium_pairs`). For a genome of pairs of
sites (`Caster.Hudson.PairGenome`), the profiles of two of its pairs are so
(`hudson_equilibrium_pairProfile`), as `caster_pair_consistent_hudson` assumes.

## Proof

When `R < 2 |X|` the bound is above `1`. Otherwise the genealogies are read from the eventual
forests of the four sites in the root population (`map_profile_pair`), whose joint law is within
`∑ c(C) / R` of the product of the laws of the two pairs (`views_root_close`), and the bound passes
to images.
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory Phylogenetics Wastral

namespace Caster.Hudson

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **Linkage equilibrium between two pairs of sites**: there is a constant `C`, depending only on
the species tree `σ`, such that for every genome of `k` sites with recombination rates `r b ≥ 0`
and all sites `i < i' < j < j'` with total rate `R = ∑_{i' ≤ b < j} r b > 0` between `i'` and `j`,
the joint law of the clusters and heights of the genealogies of the four sites is within `C / R`
of the product of the joint laws for `{i, i'}` and for `{j, j'}`, on every measurable set.

The constant is `C = 2 |X| + ∑_C c(C)`, the sum over the clusters `C` of `σ`, with
`c(C) = 8 |X|² + 64 |X|⁴ + 32 |X|³ (e^{ℓ(C)} - 1)` and `ℓ(C)` the length of the branch above `C`
(`pairsCost`). It depends on the branch lengths of `σ` because the observation of a pair is its two
forests with the links between them, and recombination inside a pair keeps splitting its lineages
until the top of a population of finite length: the lineages so split coalesce again, and each
such coalescence can join material of `A` and of `B` on one lineage, so their number grows with
the time spent in the population. In the root population only the eventual forests matter, and
there the number of trees of the four sites bounds the cost. -/
theorem hudson_equilibrium_pairs (σ : SpeciesTree X) :
    ∃ C : ℝ, ∀ (k : ℕ) (r : ℕ → ℝ), (∀ b, 0 ≤ r b) → ∀ i i' j j' : Fin k,
      i < i' → i' < j → j < j' → 0 < ∑ b ∈ Finset.Ico (i' : ℕ) j, r b →
      ∀ S : Set ((((Finset X × Finset (Finset X)) × (Finset X → ℝ)) ×
          ((Finset X × Finset (Finset X)) × (Finset X → ℝ))) ×
          (((Finset X × Finset (Finset X)) × (Finset X → ℝ)) ×
          ((Finset X × Finset (Finset X)) × (Finset X → ℝ)))), MeasurableSet S →
        |((hudsonLaw X).map fun η =>
            (((genealogy σ r η i).profile, (genealogy σ r η i').profile),
              ((genealogy σ r η j).profile, (genealogy σ r η j').profile))).real S -
          (((hudsonLaw X).map fun η =>
              ((genealogy σ r η i).profile, (genealogy σ r η i').profile)).prod
            ((hudsonLaw X).map fun η =>
              ((genealogy σ r η j).profile, (genealogy σ r η j').profile))).real S| ≤
          C / ∑ b ∈ Finset.Ico (i' : ℕ) j, r b := by
  refine ⟨2 * Fintype.card X + ∑ C ∈ σ.clusters, pairsCost σ C,
    fun k r hr i i' j j' h₁ h₂ h₃ hR S hS => ?_⟩
  obtain ⟨x, -⟩ := σ.nonempty_of_mem univ σ.univ_mem
  have : Nonempty X := ⟨x⟩
  set R := ∑ b ∈ Finset.Ico (i' : ℕ) j, r b with hRdef
  set c := ∑ C ∈ σ.clusters, pairsCost σ C with hc
  have hN : (0 : ℝ) ≤ Fintype.card X := by positivity
  have hc0 : 0 ≤ c := Finset.sum_nonneg fun C _ => pairsCost_nonneg σ C
  -- the measurability of the observations
  have hG : GoodState fun η : Finset X → ℕ → ℝ × ℝ =>
      (enteringState (k := k) σ r η univ, speciesHeight σ univ) :=
    (goodState_enteringState_leavingState σ r x _ rfl).1.withTime measurable_const
  have hm : ∀ i₀ : Fin k, Measurable (rootObs σ r i₀) := fun i₀ =>
    hG.measurable_evObs r _ i₀ (measurable_pi_apply univ)
  set g := Prod.map (profileOfObs (X := X)) (profileOfObs (X := X))
  have hg : Measurable g := measurable_profileOfObs.prodMap measurable_profileOfObs
  -- the genealogies are read from the eventual root forests
  have hae : ∀ i₀ : Fin k, (fun η => (genealogy σ r η i₀).profile) =ᵐ[hudsonLaw X]
      profileOfObs ∘ rootObs σ r i₀ := fun i₀ =>
    (ae_card_rootObs σ hr i₀).mono fun η h => (profile_genealogy_of_card σ r i₀ η h).2
  have eP : (hudsonLaw X).map (fun η =>
      (((genealogy σ r η i).profile, (genealogy σ r η i').profile),
        ((genealogy σ r η j).profile, (genealogy σ r η j').profile))) =
      ((hudsonLaw X).map fun η =>
        ((rootObs σ r i η, rootObs σ r i' η), (rootObs σ r j η, rootObs σ r j' η))).map
        (Prod.map g g) := by
    rw [Measure.map_map (hg.prodMap hg)
      (((hm i).prodMk (hm i')).prodMk ((hm j).prodMk (hm j')))]
    refine Measure.map_congr ?_
    filter_upwards [hae i, hae i', hae j, hae j'] with η e1 e2 e3 e4
    simp only [Function.comp_apply, Prod.map, g, e1, e2, e3, e4]
  have eQ : ((hudsonLaw X).map fun η =>
      ((genealogy σ r η i).profile, (genealogy σ r η i').profile)).prod
      ((hudsonLaw X).map fun η =>
        ((genealogy σ r η j).profile, (genealogy σ r η j').profile)) =
      (((hudsonLaw X).map fun η => (rootObs σ r i η, rootObs σ r i' η)).prod
        ((hudsonLaw X).map fun η => (rootObs σ r j η, rootObs σ r j' η))).map
        (Prod.map g g) := by
    rw [map_profile_pair σ hr i i', map_profile_pair σ hr j j', Measure.map_prod_map _ _ hg hg]
  set P := (hudsonLaw X).map fun η =>
    (((genealogy σ r η i).profile, (genealogy σ r η i').profile),
      ((genealogy σ r η j).profile, (genealogy σ r η j').profile))
  set Q := ((hudsonLaw X).map fun η =>
      ((genealogy σ r η i).profile, (genealogy σ r η i').profile)).prod
    ((hudsonLaw X).map fun η => ((genealogy σ r η j).profile, (genealogy σ r η j').profile))
  have hP0 := measureReal_nonneg (μ := P) (s := S)
  have hQ0 := measureReal_nonneg (μ := Q) (s := S)
  have hP1 : P.real S ≤ 1 := measureReal_le_one
  have hQ1 : Q.real S ≤ 1 := measureReal_le_one
  by_cases hsmall : R < 2 * Fintype.card X
  · -- the bound is above `1`
    have h1 : 1 ≤ (2 * Fintype.card X + c) / R := by
      rw [le_div_iff₀ hR]
      linarith
    rw [abs_sub_le_iff]
    constructor <;> linarith
  · push Not at hsmall
    have hTV := (views_root_close σ hr h₁ h₂ h₃ hsmall).map (hg.prodMap hg)
    rw [← eP, ← eQ] at hTV
    obtain ⟨h1, h2⟩ := hTV S hS
    have hε : pairsErr σ (gapRate r i' j) univ = ENNReal.ofReal (c / R) := by
      rw [show gapRate r i' j = R from rfl, pairsErr,
        Finset.filter_true_of_mem fun C _ => subset_univ C,
        ← ENNReal.ofReal_sum_of_nonneg fun C _ => div_nonneg (pairsCost_nonneg σ C) hR.le,
        ← Finset.sum_div]
    rw [hε] at h1 h2
    have r1 : P.real S ≤ Q.real S + c / R := by
      have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _,
        ENNReal.ofReal_ne_top⟩) h1
      rwa [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (div_nonneg hc0 hR.le)] at this
    have r2 : Q.real S ≤ P.real S + c / R := by
      have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _,
        ENNReal.ofReal_ne_top⟩) h2
      rwa [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (div_nonneg hc0 hR.le)] at this
    have h3 : c / R ≤ (2 * Fintype.card X + c) / R :=
      div_le_div_of_nonneg_right (by linarith) hR.le
    rw [abs_sub_le_iff]
    constructor <;> linarith

/-- **Linkage equilibrium between two pairs of a genome of pairs**: for the pairs `i < j` of a
genome of `k` pairs of sites, with total rate `R = ∑_{2 i + 1 ≤ b < 2 j} r b > 0` between them, the
joint law of the profiles of their genealogies is within `C / R` of the product of their laws, with
`C` depending only on `σ` (`hudson_equilibrium_pairs`). -/
theorem hudson_equilibrium_pairProfile (σ : SpeciesTree X) {r : ℕ → ℝ} (hr : ∀ b, 0 ≤ r b) :
    ∃ C : ℝ, ∀ (k : ℕ) (i j : Fin k), i < j →
      0 < ∑ b ∈ Finset.Ico (2 * (i : ℕ) + 1) (2 * j), r b → ∀ S, MeasurableSet S →
        |((hudsonLaw X).map fun η => (pairProfile σ r η i, pairProfile σ r η j)).real S -
          ((pairGenealogyLaw σ r k i).prod (pairGenealogyLaw σ r k j)).real S| ≤
          C / ∑ b ∈ Finset.Ico (2 * (i : ℕ) + 1) (2 * j), r b := by
  obtain ⟨C, hC⟩ := hudson_equilibrium_pairs σ
  refine ⟨C, fun k i j hij hR S hS => ?_⟩
  have hij' : (i : ℕ) < j := hij
  exact hC (2 * k) r hr (pairFst i) (pairSnd i) (pairFst j) (pairSnd j)
    (Fin.lt_def.2 (show 2 * (i : ℕ) < 2 * i + 1 by omega))
    (Fin.lt_def.2 (show 2 * (i : ℕ) + 1 < 2 * j by omega))
    (Fin.lt_def.2 (show 2 * (j : ℕ) < 2 * j + 1 by omega)) hR S hS

end Caster.Hudson
