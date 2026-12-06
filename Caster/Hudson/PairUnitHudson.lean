module

public import Caster.Hudson.AtomAssembly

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
`QuartetFit` and the heights of the nodes of the quartet are in `Caster.Hudson.AtomQuartet`.

## The proof

The atoms of the pair unit are the first site of `e x`, `e y` and the second site of `e z`,
`e w`. Almost surely, `d₁(x, y) + d₂(z, w)` is the SU length of the pendant branches plus the SU
lengths of the atoms apart from their partners in the populations holding two species of the
quartet or more (`ae_dist_decomp`). Integrating out the sources of these populations from the
root down (`rootChainPeel`, `lowerPeel_cat`, `lowerPeel_bal`), each population is the transfer of
the chain between its bottom and its top, by the first-step equations of the chain and of the
coalescent with recombination.
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory Phylogenetics Wastral
open Caster.Hudson.PairUnit
open scoped ENNReal

namespace Caster.Hudson

variable {X : Type} [Fintype X] [DecidableEq X]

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
  have hne : Nonempty X := ⟨e 0⟩
  have hT := hfit.valid
  -- a uniformization rate for the chain and the coalescent with recombination
  set Λ : ℝ := max (6 + 2 * R) ((((2 * Fintype.card X).choose 2 : ℕ) : ℝ) +
    ((2 * Fintype.card X : ℕ) : ℝ) * ((List.range 2).map fun _ => R).sum)
  have hΛ : 6 + 2 * R ≤ Λ := le_max_left _ _
  have hΛs : ∀ s : State X 2, s.Valid → rate (fun _ => R) s ≤ Λ :=
    fun s hs => (rate_le (fun _ => hR) hs).trans (le_max_right _ _)
  -- the value of the chain below the pendant branches
  have hf : ∀ b, 0 ≤ rootFun T lam R b 0 ∧ rootFun T lam R b 0 ≤ 1 := fun b =>
    rootFun_mem hT hlam hR b 0
  set V : ℝ := if T.balanced then
      popOp (atomsOf x y z w {0, 1}) lam R T.pop1
        (popOp (atomsOf x y z w {2, 3}) lam R T.pop2 (fun b => rootFun T lam R b 0)) Cfg.init
    else popOp (atomsOf x y z w {0, 1}) lam R T.pop1
      (popOp (atomsOf x y z w {0, 1, 2}) lam R T.pop2 (fun b => rootFun T lam R b 0)) Cfg.init
  have hV : 0 ≤ V := by
    simp only [V]
    split_ifs
    · exact (popOp_mem hlam hR hT.segs1 (popOp_mem hlam hR hT.segs2 hf) _).1
    · exact (popOp_mem hlam hR hT.segs1 (popOp_mem hlam hR hT.segs2 hf) _).1
  have hpair : pairValue T ⟨R, R, R⟩ lam x y z w = Real.exp (-lam * ∑ s, T.pend s) * V := by
    have hroot : popOp univ lam R T.rootSegs (rootVal R (lam * T.rootRate)) =
        fun b => rootFun T lam R b 0 := by
      funext b
      exact (rootFun_zero hT b).symm
    simp only [pairValue, image_atomOf harr, hroot]
    rfl
  -- the populations holding two species of the quartet or more
  set multi := σ.clusters.filter fun C => 2 ≤ (quartetIn e C).card
  set Kf : Finset X → (Finset X → ℕ → ℝ × ℝ) → ℝ≥0∞ := fun C η =>
    ENNReal.ofReal (Real.exp (-(lam * clusterKill (arrSp e x y z w) σ ρ R C η)))
  have hmulti : multi = insert univ (qpath σ e univ ∪
      (qpath σ e (secondSet T.balanced) ∪ qpath σ e {0, 1})) := by
    have hcases : ∀ (bal : Bool) (S : Finset (Fin 4)), AllowedQ bal S →
        (2 ≤ S.card ↔ S = {0, 1} ∨ S = secondSet bal ∨ S = univ) := by decide
    ext C
    simp only [multi, qpath, mem_filter, mem_insert, mem_union]
    constructor
    · rintro ⟨hC, h2⟩
      by_cases hCu : C = univ
      · exact Or.inl hCu
      · rcases (hcases _ _ (hfit.allowed hC)).1 h2 with h | h | h
        · exact Or.inr (Or.inr (Or.inr ⟨hC, h, hCu⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨hC, h, hCu⟩))
        · exact Or.inr (Or.inl ⟨hC, h, hCu⟩)
    · rintro (rfl | ⟨hC, h, -⟩ | ⟨hC, h, -⟩ | ⟨hC, h, -⟩)
      · exact ⟨σ.univ_mem, by rw [quartetIn_univ]; decide⟩
      · exact ⟨hC, (hcases _ _ (hfit.allowed hC)).2 (Or.inr (Or.inr h))⟩
      · exact ⟨hC, (hcases _ _ (hfit.allowed hC)).2 (Or.inr (Or.inl h))⟩
      · exact ⟨hC, (hcases _ _ (hfit.allowed hC)).2 (Or.inl h)⟩
  have hdisj : ∀ {Q Q' : Finset (Fin 4)}, Q ≠ Q' → Disjoint (qpath σ e Q) (qpath σ e Q') :=
    fun hQ => disjoint_filter.2 fun D _ h1 h2 => hQ (h1.1.symm.trans h2.1)
  have hsecond : secondSet T.balanced ≠ {0, 1} ∧ secondSet T.balanced ≠ univ ∧
      ({0, 1} : Finset (Fin 4)) ≠ univ := by
    unfold secondSet
    split_ifs <;> decide
  have hKf : ∀ Q, ∀ C ∈ qpath σ e Q, Kf C = killFactor (arrSp e x y z w) σ ρ R lam C := by
    intro Q C hC
    funext η
    simp only [Kf, clusterKill, ite_eq_right (mem_filter.1 hC).2.2]
    rfl
  have hprod : ∀ η, ∏ C ∈ multi, Kf C η =
      ((∏ D ∈ qpath σ e {0, 1}, killFactor (arrSp e x y z w) σ ρ R lam D η) *
        (∏ D ∈ qpath σ e (secondSet T.balanced), killFactor (arrSp e x y z w) σ ρ R lam D η)) *
        (∏ D ∈ qpath σ e univ, killFactor (arrSp e x y z w) σ ρ R lam D η) * Kf univ η := by
    intro η
    rw [hmulti, prod_insert (by simp [qpath]),
      prod_union (disjoint_union_right.2 ⟨hdisj (Ne.symm hsecond.2.1), hdisj
        (Ne.symm hsecond.2.2)⟩), prod_union (hdisj hsecond.1)]
    rw [prod_congr rfl fun C hC => congrFun (hKf univ C hC) η,
      prod_congr rfl fun C hC => congrFun (hKf _ C hC) η,
      prod_congr rfl fun C hC => congrFun (hKf {0, 1} C hC) η]
    ring
  -- almost surely, the killed functional of the distances is a product over the populations
  have hae : ∀ᵐ η ∂hudsonLaw X, ENNReal.ofReal (Real.exp (-lam *
      (profileDist σ ρ (genealogy σ (fun _ => R) η (0 : Fin 2)).profile (e x) (e y) +
        profileDist σ ρ (genealogy σ (fun _ => R) η (1 : Fin 2)).profile (e z) (e w)))) =
      ENNReal.ofReal (Real.exp (-lam * ∑ s, T.pend s)) * ∏ C ∈ multi, Kf C η := by
    filter_upwards [ae_dist_decomp hfit hρ0 hρm hρi hR harr] with η hη
    have hη' : profileDist σ ρ (genealogy σ (fun _ => R) η (0 : Fin 2)).profile (e x) (e y) +
        profileDist σ ρ (genealogy σ (fun _ => R) η (1 : Fin 2)).profile (e z) (e w) =
        ∑ s, T.pend s + ∑ C ∈ multi, clusterKill (arrSp e x y z w) σ ρ R C η := hη
    rw [hη', mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    rw [Finset.mul_sum, Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
    simp only [Kf, neg_mul]
  -- the killed functional, from the root down
  have hP : Measurable fun η =>
      (∏ D ∈ qpath σ e {0, 1}, killFactor (arrSp e x y z w) σ ρ R lam D η) *
      (∏ D ∈ qpath σ e (secondSet T.balanced), killFactor (arrSp e x y z w) σ ρ R lam D η) :=
    (measurable_prod_killFactor hρi _ R lam).mul (measurable_prod_killFactor hρi _ R lam)
  have hmain : ∫⁻ η, ENNReal.ofReal (Real.exp (-lam *
      (profileDist σ ρ (genealogy σ (fun _ => R) η (0 : Fin 2)).profile (e x) (e y) +
        profileDist σ ρ (genealogy σ (fun _ => R) η (1 : Fin 2)).profile (e z) (e w))))
        ∂hudsonLaw X =
      ENNReal.ofReal (Real.exp (-lam * ∑ s, T.pend s)) * ENNReal.ofReal V := by
    rw [lintegral_congr_ae hae, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    simp_rw [hprod]
    rw [rootChainPeel (x := x) (y := y) (z := z) (w := w) hfit hρ0 hρi hR hlam hΛ hΛs hP
      (fun D _ hD η ω => by
        have h1 : ¬ quartetIn e D ⊆ {0, 1} := by rw [hD]; decide
        have h2 : ¬ quartetIn e D ⊆ secondSet T.balanced := by
          rw [hD]; unfold secondSet; split_ifs <;> decide
        rw [prod_killFactor_update R lam h1, prod_killFactor_update R lam h2])]
    simp only [V]
    cases hb : T.balanced
    · rw [ite_eq_right (by decide)]
      have := lowerPeel_cat hfit hb harr hρ0 hρi hR hlam hΛ hΛs
      rw [hb] at this
      exact this
    · rw [ite_eq_left rfl]
      have := lowerPeel_bal hfit hb harr hρ0 hρi hR hlam hΛ hΛs
      rw [hb] at this
      exact this
  -- back to the expectation
  have hmeas : Measurable fun η => Real.exp (-lam *
      (profileDist σ ρ (genealogy σ (fun _ => R) η (0 : Fin 2)).profile (e x) (e y) +
        profileDist σ ρ (genealogy σ (fun _ => R) η (1 : Fin 2)).profile (e z) (e w))) :=
    Real.measurable_exp.comp (measurable_const.mul
      (((measurable_profileDist σ hρm _ _).comp ((measurable_pi_apply (0 : Fin 2)).comp
        (measurable_genealogy (σ := σ) (r := fun _ => R)))).add
      ((measurable_profileDist σ hρm _ _).comp ((measurable_pi_apply (1 : Fin 2)).comp
        (measurable_genealogy (σ := σ) (r := fun _ => R))))))
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun η => (Real.exp_pos _).le)
    hmeas.aestronglyMeasurable, hmain, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le hV), hpair]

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
