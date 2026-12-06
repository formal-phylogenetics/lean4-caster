module

public import Caster.Hudson.QuartetDist
public import Caster.Hudson.PairUnit.Generator
public import Caster.Hudson.PairUnit.Premise

/-!
# Lemma B: the genealogies of a pair unit under the coalescent with recombination

Zhang, Nielsen, Mirarab (2025), supplementary p. S5 (`supp:hudson`). A pair unit is a genome of two
sites with recombination rate `R` between them, under the multispecies coalescent with
recombination on the species tree `σ` (`Caster.Hudson.Model`), and a rate field `ρ` (SU per CU).
On a quartet `e 0, …, e 3` of species whose induced rooted quartet tree is the `PairTree` `T`
(`QuartetFit`), the SU distances in the genealogies of the two sites (`profileDist`) have the
Laplace functionals of the chain of `Caster.Hudson.PairUnit.Chain` (`hudson_laplace`), so their
law is a `PairUnitLaw T ⟨R, R, R⟩` (`hudsonPairUnitLaw`), to which premise 3 applies.

## The fit of the quartet

`QuartetFit σ ρ e T` says that the species tree `σ` induces on `e 0, …, e 3` the rooted shape of
`T` with the cherry `e 0, e 1`, and that `ρ` is constant on the segments of `T`:

* along the lineage of `e 0` from the node of `e 0, e 1` to the next node of the quartet, the rate
  is that of the segments `T.pop1`; along the lineage of `e 2` from the second node (`e 0, e 1, e 2`
  in the caterpillar, `e 2, e 3` in the balanced tree) to the root of the quartet, that of
  `T.pop2`; above the root of the quartet, that of `T.rootSegs`, then `T.rootRate`;
* `T.pend s` is the SU length of the lineage of `e s` from its leaf to the first node of the
  quartet above it.

The rate field is otherwise any measurable field with nonnegative, locally integrable rates.
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory Phylogenetics Wastral
open Caster.Hudson.PairUnit

namespace Caster.Hudson

variable {X : Type} [Fintype X] [DecidableEq X]

/-! ### The quartet -/

/-- The height of the node of the cherry `e 0, e 1`. -/
def cherryHeight (σ : SpeciesTree X) (e : Fin 4 ↪ X) : ℝ := speciesHeight σ {e 0, e 1}

/-- The height of the second node of the quartet: `e 2, e 3` in the balanced tree, `e 0, e 1, e 2`
in the caterpillar. -/
def secondHeight (σ : SpeciesTree X) (e : Fin 4 ↪ X) (T : PairTree) : ℝ :=
  if T.balanced then speciesHeight σ {e 2, e 3} else speciesHeight σ {e 0, e 1, e 2}

/-- The height of the root of the quartet. -/
def quartetRootHeight (σ : SpeciesTree X) (e : Fin 4 ↪ X) : ℝ :=
  speciesHeight σ {e 0, e 1, e 2, e 3}

/-- The top of the population above the cherry: the root of the quartet in the balanced tree, the
second node in the caterpillar. -/
def cherryTop (σ : SpeciesTree X) (e : Fin 4 ↪ X) (T : PairTree) : ℝ :=
  if T.balanced then quartetRootHeight σ e else secondHeight σ e T

/-- The first node of the quartet above the leaf `e s`. -/
def pendantTop (σ : SpeciesTree X) (e : Fin 4 ↪ X) (T : PairTree) (s : Fin 4) : ℝ :=
  if (s : ℕ) < 2 then cherryHeight σ e
  else if s = 2 ∨ T.balanced then secondHeight σ e T else quartetRootHeight σ e

/-- **The quartet `e` of `σ` fits the `PairTree` `T` under the rate field `ρ`**: the induced rooted
quartet tree has the shape of `T`, with the cherry `e 0, e 1`, and the rates along the lineages
of the quartet are those of the segments of `T`. -/
structure QuartetFit (σ : SpeciesTree X) (ρ : MSCRateField X) (e : Fin 4 ↪ X) (T : PairTree) :
    Prop where
  valid : T.Valid
  cherry : ∃ C ∈ σ.clusters, e 0 ∈ C ∧ e 1 ∈ C ∧ e 2 ∉ C ∧ e 3 ∉ C
  second : if T.balanced then ∃ C ∈ σ.clusters, e 2 ∈ C ∧ e 3 ∈ C ∧ e 0 ∉ C ∧ e 1 ∉ C
    else ∃ C ∈ σ.clusters, e 0 ∈ C ∧ e 1 ∈ C ∧ e 2 ∈ C ∧ e 3 ∉ C
  length1 : segLength T.pop1 = cherryTop σ e T - cherryHeight σ e
  rate1 : ∀ h, cherryHeight σ e ≤ h → h < cherryTop σ e T →
    ρ (mscBranchAt σ {e 0} h) h = segRateD 0 T.pop1 (h - cherryHeight σ e)
  length2 : segLength T.pop2 = quartetRootHeight σ e - secondHeight σ e T
  rate2 : ∀ h, secondHeight σ e T ≤ h → h < quartetRootHeight σ e →
    ρ (mscBranchAt σ {e 2} h) h = segRateD 0 T.pop2 (h - secondHeight σ e T)
  rateRoot : ∀ h, quartetRootHeight σ e ≤ h →
    ρ (mscBranchAt σ {e 0} h) h = segRateD T.rootRate T.rootSegs (h - quartetRootHeight σ e)
  pend : ∀ s, T.pend s =
    ∫ h in speciesHeight σ {e s}..pendantTop σ e T s, ρ (mscBranchAt σ {e s} h) h

/-! ### Lemma B -/

/-- **Lemma B** (`supp:hudson`): for a pair unit of two sites with recombination rate `R`, on a
quartet that fits `T`, the Laplace functional of the SU distances `d₁(x, y)` in the genealogy of
the first site and `d₂(z, w)` in that of the second is the value `pairValue` of the chain. -/
theorem hudson_laplace (σ : SpeciesTree X) {ρ : MSCRateField X} (hρ0 : ∀ D h, 0 ≤ ρ D h)
    (hρm : ∀ D, Measurable (ρ D)) (hρi : ∀ D a b, IntervalIntegrable (ρ D) volume a b)
    {e : Fin 4 ↪ X} {T : PairTree} (hfit : QuartetFit σ ρ e T) {R : ℝ} (hR : 0 ≤ R) {lam : ℝ}
    (hlam : 0 ≤ lam) {x y z w : Fin 4} (harr : IsArrangement x y z w) :
    ∫ η, Real.exp (-lam *
        (profileDist σ ρ (genealogy σ (fun _ => R) η (0 : Fin 2)).profile (e x) (e y) +
          profileDist σ ρ (genealogy σ (fun _ => R) η (1 : Fin 2)).profile (e z) (e w)))
      ∂hudsonLaw X = pairValue T ⟨R, R, R⟩ lam x y z w := by
  sorry

/-- **The law of the genealogies of a pair unit is described by the chain**: the SU distances on
the quartet `e` in the genealogies of the two sites of a genome with recombination rate `R`
between them, under the multispecies coalescent with recombination, form a `PairUnitLaw`. -/
def hudsonPairUnitLaw (σ : SpeciesTree X) {ρ : MSCRateField X} (hρ0 : ∀ D h, 0 ≤ ρ D h)
    (hρm : ∀ D, Measurable (ρ D)) (hρi : ∀ D a b, IntervalIntegrable (ρ D) volume a b)
    {e : Fin 4 ↪ X} {T : PairTree} (hfit : QuartetFit σ ρ e T) {R : ℝ} (hR : 0 ≤ R) :
    PairUnitLaw T ⟨R, R, R⟩ where
  Ω := Finset X → ℕ → ℝ × ℝ
  μ := hudsonLaw X
  d₁ η u v := profileDist σ ρ (genealogy σ (fun _ => R) η (0 : Fin 2)).profile (e u) (e v)
  d₂ η u v := profileDist σ ρ (genealogy σ (fun _ => R) η (1 : Fin 2)).profile (e u) (e v)
  meas₁ _ _ := (measurable_profileDist σ hρm _ _).comp
    ((measurable_pi_apply (0 : Fin 2)).comp (measurable_genealogy (σ := σ) (r := fun _ => R)))
  meas₂ _ _ := (measurable_profileDist σ hρm _ _).comp
    ((measurable_pi_apply (1 : Fin 2)).comp (measurable_genealogy (σ := σ) (r := fun _ => R)))
  nonneg₁ _ _ _ := profileDist_nonneg _ _ _ _ _
  nonneg₂ _ _ _ := profileDist_nonneg _ _ _ _ _
  laplace _ hlam _ _ _ _ harr := hudson_laplace σ hρ0 hρm hρi hfit hR hlam harr
  marginal _ _ u v := integral_profileDist_genealogy σ hρm (fun _ => hR) 0 1
    (Real.measurable_exp.comp (measurable_const.mul measurable_id)) (e u) (e v)

end Caster.Hudson
