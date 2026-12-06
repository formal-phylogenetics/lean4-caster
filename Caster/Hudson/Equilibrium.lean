module

public import Caster.Hudson.PairTree

/-!
# Linkage equilibrium under the coalescent with recombination

Two sites `i < j` with total recombination rate `R = ∑_{i ≤ b < j} r b` between them have a joint
genealogy whose law is within `C / R` of the product of the laws of their genealogies, on every
measurable set, with `C = |X| + n (2|X|² + 4|X|⁴)`, where `n` is the number of clusters of the
species tree `σ` (`hudson_equilibrium`).

## Proof

When `R < |X|`, the bound is above `1`. When `R ≥ |X|`, in each population, given the state
entering it, the forests of the two sites leaving it are within `(2|X|² + 4|X|⁴) / R` of two
independent Kingman coalescents on the forests entering it (`tvClose_outPair`, `tvClose_evPair`).
The sources of distinct populations are independent, and the bounds of the populations add up
over the species tree (`pair_root_close`): the eventual forests of the two sites in the root
population are within `n (2|X|² + 4|X|⁴) / R` of the product of their laws. The genealogy of each
site is its eventual forest in the root population almost surely (`profile_genealogy_of_card`),
and has the law of the gene tree (`hudson_marginal`).

## The form of the bound

In one population, the forests of the two sites and two independent coalescents on them differ
only through the coalescences of two lineages that both carry both sites. The potential
`(2|X| ℓ + 2|X|³ (mᵢ + mⱼ)) / R`, with `ℓ` the number of lineages carrying both sites and `mᵢ`,
`mⱼ` the numbers of trees of the two sites, bounds the accumulated difference: a lineage carrying
both sites separates them at rate at least `R`, since every breakpoint `i ≤ b < j` lies inside the
span of its material; lineages carrying one of the sites coalesce into a lineage carrying both at a
rate at most `|X|²`; and the trees of each site coalesce at rate at least `1` while both sites have
two trees or more. Once one of the sites has a single tree, the two forests evolve independently.
The bound therefore does not depend on the lengths of the branches of `σ`. For two lineages in one
population the correlation of the two coalescence times is of order `1 / R`, so no faster decay
holds in general.

`C` depends neither on the number `k` of sites nor on the rates outside `[i, j)`: material at other
sites changes neither the coalescences of the lineages carrying `i` or `j` nor the rate at which a
lineage carrying both separates them. The hypothesis `R > 0` excludes perfectly linked sites, whose
genealogies are equal.
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory Phylogenetics Wastral

namespace Caster.Hudson

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The law of the clusters and heights of the gene tree of the multispecies coalescent on `σ`. -/
def geneLaw (σ : SpeciesTree X) :
    Measure ((Finset X × Finset (Finset X)) × (Finset X → ℝ)) :=
  (mscSourcesLaw X).map fun ω => (mscGeneTree σ ω).profile

/-- **Linkage equilibrium**: there is a constant `C`, depending only on the species tree `σ`, such
that for every genome of `k` sites with recombination rates `r b ≥ 0` and every two sites `i < j`
with total rate `R = ∑_{i ≤ b < j} r b > 0` between them, the joint law of the clusters and heights
of their genealogies is within `C / R` of the product of their laws on every measurable set. The
constant is `C = |X| + n (2|X|² + 4|X|⁴)`, with `n` the number of clusters of `σ`. -/
theorem hudson_equilibrium (σ : SpeciesTree X) :
    ∃ C : ℝ, ∀ (k : ℕ) (r : ℕ → ℝ), (∀ b, 0 ≤ r b) → ∀ i j : Fin k, i < j →
      0 < ∑ b ∈ Finset.Ico (i : ℕ) j, r b →
      ∀ S : Set (((Finset X × Finset (Finset X)) × (Finset X → ℝ)) ×
          ((Finset X × Finset (Finset X)) × (Finset X → ℝ))), MeasurableSet S →
        |((hudsonLaw X).map fun η => ((genealogy σ r η i).profile,
            (genealogy σ r η j).profile)).real S - ((geneLaw σ).prod (geneLaw σ)).real S| ≤
          C / ∑ b ∈ Finset.Ico (i : ℕ) j, r b := by
  set c₀ : ℝ := 2 * (Fintype.card X : ℝ) ^ 2 + 4 * (Fintype.card X : ℝ) ^ 4 with hc₀
  refine ⟨Fintype.card X + σ.clusters.card * c₀, fun k r hr i j hij hR S hS => ?_⟩
  obtain ⟨x, -⟩ := σ.nonempty_of_mem univ σ.univ_mem
  have : Nonempty X := ⟨x⟩
  set R := ∑ b ∈ Finset.Ico (i : ℕ) j, r b with hRdef
  have hN : (0 : ℝ) ≤ Fintype.card X := by positivity
  have hc₀0 : 0 ≤ c₀ := by positivity
  have hn : (0 : ℝ) ≤ σ.clusters.card := by positivity
  -- the measurability of the observations
  have hG : GoodState fun η : Finset X → ℕ → ℝ × ℝ =>
      (enteringState (k := k) σ r η univ, speciesHeight σ univ) :=
    (goodState_enteringState_leavingState σ r x _ rfl).1.withTime measurable_const
  have hmi : Measurable (rootObs σ r i) := hG.measurable_evObs r _ i (measurable_pi_apply univ)
  have hmj : Measurable (rootObs σ r j) := hG.measurable_evObs r _ j (measurable_pi_apply univ)
  have hpp : Measurable (Prod.map (profileOfObs (X := X)) (profileOfObs (X := X))) :=
    measurable_profileOfObs.prodMap measurable_profileOfObs
  -- the genealogies are read from the eventual root forests
  have hae : ∀ i' : Fin k, (fun η => (genealogy σ r η i').profile) =ᵐ[hudsonLaw X]
      profileOfObs ∘ rootObs σ r i' := fun i' =>
    (ae_card_rootObs σ hr i').mono fun η h => (profile_genealogy_of_card σ r i' η h).2
  have eP : (hudsonLaw X).map (fun η => ((genealogy σ r η i).profile,
      (genealogy σ r η j).profile)) =
      ((hudsonLaw X).map fun η => (rootObs σ r i η, rootObs σ r j η)).map
        (Prod.map profileOfObs profileOfObs) := by
    rw [Measure.map_map hpp (hmi.prodMk hmj)]
    refine Measure.map_congr ?_
    filter_upwards [hae i, hae j] with η h1 h2
    simp only [Function.comp_apply, Prod.map, h1, h2]
  have eG : ∀ i' : Fin k, geneLaw σ = ((hudsonLaw X).map (rootObs σ r i')).map profileOfObs :=
    fun i' => by
      rw [geneLaw, ← (hudson_marginal σ hr i').map_eq, Measure.map_congr (hae i')]
      exact (Measure.map_map measurable_profileOfObs
        (hG.measurable_evObs r _ i' (measurable_pi_apply univ))).symm
  have eQ : (geneLaw σ).prod (geneLaw σ) =
      (((hudsonLaw X).map (rootObs σ r i)).prod ((hudsonLaw X).map (rootObs σ r j))).map
        (Prod.map profileOfObs profileOfObs) := by
    rw [← Measure.map_prod_map _ _ measurable_profileOfObs measurable_profileOfObs, ← eG i, ← eG j]
  set P := (hudsonLaw X).map fun η => ((genealogy σ r η i).profile, (genealogy σ r η j).profile)
  set Q := (geneLaw σ).prod (geneLaw σ)
  have : IsProbabilityMeasure (geneLaw σ) := by unfold geneLaw; infer_instance
  have hP0 := measureReal_nonneg (μ := P) (s := S)
  have hQ0 := measureReal_nonneg (μ := Q) (s := S)
  have hP1 : P.real S ≤ 1 := measureReal_le_one
  have hQ1 : Q.real S ≤ 1 := measureReal_le_one
  by_cases hsmall : R < Fintype.card X
  · -- the bound is above `1`
    have h1 : 1 ≤ (Fintype.card X + σ.clusters.card * c₀) / R := by
      rw [le_div_iff₀ hR]
      nlinarith
    rw [abs_sub_le_iff]
    constructor <;> linarith
  · push Not at hsmall
    have hTV := (pair_root_close σ hr hij hsmall).map hpp
    rw [← eP, ← eQ] at hTV
    obtain ⟨h1, h2⟩ := hTV S hS
    have hε : pairDelta X r i j * σ.clusters.card = ENNReal.ofReal (c₀ / R * σ.clusters.card) := by
      rw [pairDelta, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
      rfl
    rw [hε] at h1 h2
    have r1 : P.real S ≤ Q.real S + c₀ / R * σ.clusters.card := by
      have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _,
        ENNReal.ofReal_ne_top⟩) h1
      rwa [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (by positivity)] at this
    have r2 : Q.real S ≤ P.real S + c₀ / R * σ.clusters.card := by
      have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _,
        ENNReal.ofReal_ne_top⟩) h2
      rwa [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (by positivity)] at this
    have h3 : c₀ / R * σ.clusters.card ≤ (Fintype.card X + σ.clusters.card * c₀) / R := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hR]
      nlinarith
    rw [abs_sub_le_iff]
    constructor <;> linarith

end Caster.Hudson
