module

public import Caster.Hudson.Genome

/-!
# Substitution-unit distances in a genealogy

For a rate field `ρ` on the species tree `σ` (`Wastral.MSCRateField`), the distance in substitution
units (SU) between two taxa in a timed tree with the profile `P` (`TreeProfile`) is the total SU
length of the edges whose cluster holds exactly one of them (`profileDist`), each edge with the SU
length `profileSuLength σ ρ P` of the variable-rate model, the integral of the rate along its
lineage. Each length enters through `max 0`, so the distance is nonnegative for every profile; on
the profile of a timed tree whose heights increase towards the root and with `ρ ≥ 0`, it is the
path length of the input gene tree.

* `profileDist_nonneg`, `measurable_profileDist`: it is nonnegative, and measurable in the profile
  when the rates are measurable in the height.
* `integral_profileDist_genealogy`: under the coalescent with recombination, every function of the
  distances in the genealogy of one site has the same expectation for all the sites
  (`hudson_marginal`).
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory Phylogenetics Wastral

namespace Caster.Hudson

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **The SU distance between `x` and `y`** in a timed tree with the profile `P`: the SU lengths
(at least `0`) of the edges whose cluster holds exactly one of them. -/
def profileDist (σ : SpeciesTree X) (ρ : MSCRateField X) (P : TreeProfile X) (x y : X) : ℝ :=
  ∑ C ∈ P.1.2.filter (fun C => (x ∈ C ∧ y ∉ C) ∨ (y ∈ C ∧ x ∉ C)),
    max 0 (profileSuLength σ ρ P C)

theorem profileDist_nonneg (σ : SpeciesTree X) (ρ : MSCRateField X) (P : TreeProfile X)
    (x y : X) : 0 ≤ profileDist σ ρ P x y :=
  Finset.sum_nonneg fun _ _ => le_max_left _ _

/-- The SU distance is measurable in the profile. -/
theorem measurable_profileDist (σ : SpeciesTree X) {ρ : MSCRateField X}
    (hρ : ∀ D, Measurable (ρ D)) (x y : X) :
    Measurable fun P : TreeProfile X => profileDist σ ρ P x y := by
  refine measurable_of_countable_fibers (N := fun P : TreeProfile X => P.1)
    (g := fun sh P => ∑ C ∈ sh.2.filter (fun C => (x ∈ C ∧ y ∉ C) ∨ (y ∈ C ∧ x ∉ C)),
      max 0 (profileSuLength σ ρ (sh, P.2) C))
    (fun sh => measurable_fst (measurableSet_singleton sh)) fun sh => ?_
  refine Finset.measurable_sum _ fun C _ => measurable_const.max ?_
  have hg : Measurable (Function.uncurry fun (_ : Unit) (h : ℝ) => ρ (mscBranchAt σ C h) h) :=
    measurable_rate_mscBranchAt σ C (Ω' := Unit) (ρ := fun _ => ρ)
      fun D => (hρ D).comp measurable_snd
  exact (measurable_intervalIntegral_prod (measurable_pi_apply C)
    (TimedTree.measurable_parentHeightOf sh C) hg).comp
      ((measurable_snd).prodMk (measurable_const (a := ())))

/-- **The sites have the same law of distances**: under the coalescent with recombination, a
measurable function of the SU distances of the genealogy of a site has the same expectation for
every site. -/
theorem integral_profileDist_genealogy (σ : SpeciesTree X) {ρ : MSCRateField X}
    (hρ : ∀ D, Measurable (ρ D)) {k : ℕ} {r : ℕ → ℝ} (hr : ∀ b, 0 ≤ r b) (i j : Fin k)
    {g : ℝ → ℝ} (hg : Measurable g) (x y : X) :
    ∫ η, g (profileDist σ ρ (genealogy σ r η i).profile x y) ∂hudsonLaw X =
      ∫ η, g (profileDist σ ρ (genealogy σ r η j).profile x y) ∂hudsonLaw X := by
  have : Nonempty X := ⟨x⟩
  have hm := hg.comp (measurable_profileDist σ hρ x y)
  have h1 := ((hudson_marginal σ hr i).comp hm).integral_eq
  have h2 := ((hudson_marginal σ hr j).comp hm).integral_eq
  exact h1.trans h2.symm

end Caster.Hudson
