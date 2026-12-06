module

public import Caster.Hudson.PairUnit.Margin

/-!
# Premise 3 for a pair unit in the limit of the rates

For a pair unit (`supp:hudson`) whose rate field is a limit of fields constant on segments:

* `lawWeight μ d₁ d₂ lam p t`: the expected LM weight of the topology `t` from the Laplace
  functionals of any law of the SU distances `d₁`, `d₂` of the two genealogies (Lemma A,
  `integral_pairWeight_law`); for a `PairUnitLaw` it is `chainWeight` (`lawWeight_eq_chainWeight`).
* `tendsto_lawWeight`: when the distances converge pointwise, so does `lawWeight` (dominated
  convergence, the integrands lying in `[0, 1]`).
* `premise3_limit`: premise 3 for the limit distances, with the limit of the margins.
-/

@[expose] public noncomputable section

open Finset MeasureTheory Set Filter Topology Phylogenetics

namespace Caster.Hudson.PairUnit

variable {Ω : Type} [MeasurableSpace Ω]

/-- **The expected LM weight of `t` from the Laplace functionals of a law of the distances.** -/
def lawWeight (μ : Measure Ω) (d₁ d₂ : Ω → Fin 4 → Fin 4 → ℝ) (lam p : ℝ) (t : QTopo) : ℝ :=
  -8 * p ^ 2 + 4 * p ^ 2 *
    ((∫ ω, Real.exp (-lam * (d₁ ω t.leaves.1 t.leaves.2.1 +
        d₂ ω t.leaves.2.2.1 t.leaves.2.2.2)) ∂μ) +
      ∫ ω, Real.exp (-lam * (d₁ ω t.leaves.2.2.1 t.leaves.2.2.2 +
        d₂ ω t.leaves.1 t.leaves.2.1)) ∂μ) +
  4 * p ^ 2 *
    (((∫ ω, Real.exp (-lam * d₁ ω t.leaves.1 t.leaves.2.1) ∂μ) -
        ∫ ω, Real.exp (-lam * d₂ ω t.leaves.1 t.leaves.2.1) ∂μ) +
      ((∫ ω, Real.exp (-lam * d₁ ω t.leaves.2.2.1 t.leaves.2.2.2) ∂μ) -
        ∫ ω, Real.exp (-lam * d₂ ω t.leaves.2.2.1 t.leaves.2.2.2) ∂μ))

section Integrable

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {lam : ℝ}

theorem norm_exp_neg_le (hlam : 0 ≤ lam) {a : ℝ} (ha : 0 ≤ a) : ‖Real.exp (-lam * a)‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  nlinarith

theorem integrable_exp_dist (hlam : 0 ≤ lam) {d : Ω → ℝ} (hd : Measurable d)
    (hd0 : ∀ ω, 0 ≤ d ω) : Integrable (fun ω => Real.exp (-lam * d ω)) μ :=
  Integrable.of_bound (Real.measurable_exp.comp (hd.const_mul _)).aestronglyMeasurable 1
    (ae_of_all _ fun ω => norm_exp_neg_le hlam (hd0 ω))

end Integrable

/-- **Lemma A integrated** against any law of the distances. -/
theorem integral_pairWeight_law {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d₁ d₂ : Ω → Fin 4 → Fin 4 → ℝ} (hm₁ : ∀ u v, Measurable fun ω => d₁ ω u v)
    (hm₂ : ∀ u v, Measurable fun ω => d₂ ω u v) (hn₁ : ∀ ω u v, 0 ≤ d₁ ω u v)
    (hn₂ : ∀ ω u v, 0 ≤ d₂ ω u v) {κ : Nucleotide → Bool} {p lam : ℝ} (hlam : 0 ≤ lam)
    (P₁ P₂ : Ω → (Fin 4 → Nucleotide) → ℝ) (h₁ : ∀ ω, ∑ X, P₁ ω X = 1)
    (h₂ : ∀ ω, ∑ Y, P₂ ω Y = 1)
    (hD₁ : ∀ ω u v, u ≠ v → ∑ X, P₁ ω X * (if κ (X u) ≠ κ (X v) then 1 else 0) =
      2 * p * (1 - Real.exp (-lam * d₁ ω u v)))
    (hD₂ : ∀ ω u v, u ≠ v → ∑ Y, P₂ ω Y * (if κ (Y u) ≠ κ (Y v) then 1 else 0) =
      2 * p * (1 - Real.exp (-lam * d₂ ω u v)))
    (t : QTopo) :
    ∫ ω, pairWeightTwo (P₁ ω) (P₂ ω) (lmWeight κ p) t ∂μ = lawWeight μ d₁ d₂ lam p t := by
  set x := t.leaves.1
  set y := t.leaves.2.1
  set z := t.leaves.2.2.1
  set w := t.leaves.2.2.2
  set E₁ : Fin 4 → Fin 4 → Ω → ℝ := fun u v ω => Real.exp (-lam * d₁ ω u v)
  set E₂ : Fin 4 → Fin 4 → Ω → ℝ := fun u v ω => Real.exp (-lam * d₂ ω u v)
  have hi₁ : ∀ u v, Integrable (E₁ u v) μ := fun u v =>
    integrable_exp_dist hlam (hm₁ u v) fun ω => hn₁ ω u v
  have hi₂ : ∀ u v, Integrable (E₂ u v) μ := fun u v =>
    integrable_exp_dist hlam (hm₂ u v) fun ω => hn₂ ω u v
  have hj : ∀ u v u' v', Integrable (fun ω => E₁ u v ω * E₂ u' v' ω) μ := fun u v u' v' => by
    refine (integrable_exp_dist (d := fun ω => d₁ ω u v + d₂ ω u' v') hlam
      ((hm₁ u v).add (hm₂ u' v')) fun ω => add_nonneg (hn₁ ω u v) (hn₂ ω u' v')).congr
      (ae_of_all _ fun ω => ?_)
    simp only [E₁, E₂]
    rw [← Real.exp_add]; ring_nf
  have hA : ∀ ω, pairWeightTwo (P₁ ω) (P₂ ω) (lmWeight κ p) t =
      -8 * p ^ 2 + 4 * p ^ 2 * (E₁ x y ω * E₂ z w ω + E₁ z w ω * E₂ x y ω) +
        4 * p ^ 2 * ((E₁ x y ω - E₂ x y ω) + (E₁ z w ω - E₂ z w ω)) := by
    intro ω
    rw [lemmaA (h₁ ω) (h₂ ω) (A₁ := fun u v => E₁ u v ω) (A₂ := fun u v => E₂ u v ω)
      (hD₁ ω) (hD₂ ω) t]
    ring
  have hP : Integrable (fun ω => E₁ x y ω * E₂ z w ω + E₁ z w ω * E₂ x y ω) μ :=
    (hj _ _ _ _).add (hj _ _ _ _)
  have hQ : Integrable (fun ω => (E₁ x y ω - E₂ x y ω) + (E₁ z w ω - E₂ z w ω)) μ :=
    ((hi₁ x y).sub (hi₂ x y)).add ((hi₁ z w).sub (hi₂ z w))
  have hc : Integrable (fun ω => -8 * p ^ 2 +
      4 * p ^ 2 * (E₁ x y ω * E₂ z w ω + E₁ z w ω * E₂ x y ω)) μ :=
    (integrable_const _).add (hP.const_mul _)
  have hd : Integrable (fun ω => 4 * p ^ 2 * (E₁ x y ω * E₂ z w ω + E₁ z w ω * E₂ x y ω)) μ :=
    hP.const_mul _
  have he : Integrable (fun ω => 4 * p ^ 2 * ((E₁ x y ω - E₂ x y ω) + (E₁ z w ω - E₂ z w ω)))
      μ := hQ.const_mul _
  have hL₁ : ∫ ω, E₁ x y ω * E₂ z w ω ∂μ =
      ∫ ω, Real.exp (-lam * (d₁ ω x y + d₂ ω z w)) ∂μ :=
    integral_congr_ae (ae_of_all _ fun ω => by
      simp only [E₁, E₂]; rw [← Real.exp_add]; ring_nf)
  have hL₂ : ∫ ω, E₁ z w ω * E₂ x y ω ∂μ =
      ∫ ω, Real.exp (-lam * (d₁ ω z w + d₂ ω x y)) ∂μ :=
    integral_congr_ae (ae_of_all _ fun ω => by
      simp only [E₁, E₂]; rw [← Real.exp_add]; ring_nf)
  rw [integral_congr_ae (ae_of_all _ hA), integral_add hc he, integral_add (integrable_const _) hd,
    integral_const, integral_const_mul, integral_const_mul,
    integral_add (hj _ _ _ _) (hj _ _ _ _),
    integral_add (f := fun ω => E₁ x y ω - E₂ x y ω) (g := fun ω => E₁ z w ω - E₂ z w ω)
      ((hi₁ x y).sub (hi₂ x y)) ((hi₁ z w).sub (hi₂ z w)),
    integral_sub (hi₁ x y) (hi₂ x y), integral_sub (hi₁ z w) (hi₂ z w), hL₁, hL₂]
  simp [lawWeight, x, y, z, w, E₁, E₂]

/-- For a law described by the chain, `lawWeight` is `chainWeight`. -/
theorem lawWeight_eq_chainWeight {T : PairTree} {ρ : Recomb} (L : PairUnitLaw T ρ) {lam : ℝ}
    (hlam : 0 ≤ lam) (p : ℝ) (t : QTopo) :
    lawWeight L.μ L.d₁ L.d₂ lam p t = chainWeight T ρ lam p t := by
  have harr : IsArrangement t.leaves.1 t.leaves.2.1 t.leaves.2.2.1 t.leaves.2.2.2 ∧
      IsArrangement t.leaves.2.2.1 t.leaves.2.2.2 t.leaves.1 t.leaves.2.1 := by
    cases t <;> exact ⟨by unfold IsArrangement; decide, by unfold IsArrangement; decide⟩
  simp only [lawWeight, chainWeight, L.laplace lam hlam _ _ _ _ harr.1,
    L.laplace lam hlam _ _ _ _ harr.2, L.marginal lam hlam, sub_self, add_zero, mul_zero]

/-- **The expected weights converge with the distances** (dominated convergence). -/
theorem tendsto_lawWeight {μ : Measure Ω} [IsProbabilityMeasure μ]
    {dn₁ dn₂ : ℕ → Ω → Fin 4 → Fin 4 → ℝ} {d₁ d₂ : Ω → Fin 4 → Fin 4 → ℝ}
    (hm₁ : ∀ n u v, Measurable fun ω => dn₁ n ω u v)
    (hm₂ : ∀ n u v, Measurable fun ω => dn₂ n ω u v) (hn₁ : ∀ n ω u v, 0 ≤ dn₁ n ω u v)
    (hn₂ : ∀ n ω u v, 0 ≤ dn₂ n ω u v)
    (hc₁ : ∀ ω u v, Tendsto (fun n => dn₁ n ω u v) atTop (𝓝 (d₁ ω u v)))
    (hc₂ : ∀ ω u v, Tendsto (fun n => dn₂ n ω u v) atTop (𝓝 (d₂ ω u v))) {lam : ℝ}
    (hlam : 0 ≤ lam) (p : ℝ) (t : QTopo) :
    Tendsto (fun n => lawWeight μ (dn₁ n) (dn₂ n) lam p t) atTop
      (𝓝 (lawWeight μ d₁ d₂ lam p t)) := by
  have key : ∀ (f : ℕ → Ω → ℝ) (g : Ω → ℝ), (∀ n, Measurable (f n)) → (∀ n ω, 0 ≤ f n ω) →
      (∀ ω, Tendsto (fun n => f n ω) atTop (𝓝 (g ω))) →
      Tendsto (fun n => ∫ ω, Real.exp (-lam * f n ω) ∂μ) atTop
        (𝓝 (∫ ω, Real.exp (-lam * g ω) ∂μ)) := by
    intro f g hf hf0 hfg
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => (Real.measurable_exp.comp ((hf n).const_mul _)).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun ω => norm_exp_neg_le hlam (hf0 n ω))
      (ae_of_all _ fun ω => ?_)
    exact (Real.continuous_exp.tendsto _).comp ((hfg ω).const_mul _)
  have k1 : ∀ u v u' v', Tendsto (fun n => ∫ ω, Real.exp (-lam * (dn₁ n ω u v +
      dn₂ n ω u' v')) ∂μ) atTop (𝓝 (∫ ω, Real.exp (-lam * (d₁ ω u v + d₂ ω u' v')) ∂μ)) :=
    fun u v u' v' => key (fun n ω => dn₁ n ω u v + dn₂ n ω u' v') _
      (fun n => (hm₁ n u v).add (hm₂ n u' v'))
      (fun n ω => add_nonneg (hn₁ n ω u v) (hn₂ n ω u' v'))
      (fun ω => (hc₁ ω u v).add (hc₂ ω u' v'))
  have k2 : ∀ u v, Tendsto (fun n => ∫ ω, Real.exp (-lam * dn₁ n ω u v) ∂μ) atTop
      (𝓝 (∫ ω, Real.exp (-lam * d₁ ω u v) ∂μ)) := fun u v =>
    key (fun n ω => dn₁ n ω u v) _ (fun n => hm₁ n u v) (fun n ω => hn₁ n ω u v)
      (fun ω => hc₁ ω u v)
  have k3 : ∀ u v, Tendsto (fun n => ∫ ω, Real.exp (-lam * dn₂ n ω u v) ∂μ) atTop
      (𝓝 (∫ ω, Real.exp (-lam * d₂ ω u v) ∂μ)) := fun u v =>
    key (fun n ω => dn₂ n ω u v) _ (fun n => hm₂ n u v) (fun n ω => hn₂ n ω u v)
      (fun ω => hc₂ ω u v)
  unfold lawWeight
  exact (tendsto_const_nhds.add (((k1 _ _ _ _).add (k1 _ _ _ _)).const_mul _)).add
    ((((k2 _ _).sub (k3 _ _)).add ((k2 _ _).sub (k3 _ _))).const_mul _)

/-- **Premise 3 in the limit** (`supp:hudson`): distances that are pointwise limits of distances
described by the chain on quartets `T n` (on one probability space) satisfy premise 3 with the
limit `B` of the margins. -/
theorem premise3_limit {μ : Measure Ω} [IsProbabilityMeasure μ] {T : ℕ → PairTree}
    (hT : ∀ n, (T n).Valid) {ρ : Recomb} (hρ : ρ.Valid)
    {dn₁ dn₂ : ℕ → Ω → Fin 4 → Fin 4 → ℝ} {d₁ d₂ : Ω → Fin 4 → Fin 4 → ℝ}
    (hm₁ : ∀ n u v, Measurable fun ω => dn₁ n ω u v)
    (hm₂ : ∀ n u v, Measurable fun ω => dn₂ n ω u v) (hn₁ : ∀ n ω u v, 0 ≤ dn₁ n ω u v)
    (hn₂ : ∀ n ω u v, 0 ≤ dn₂ n ω u v)
    (hlaplace : ∀ n lam, 0 ≤ lam → ∀ x y z w, IsArrangement x y z w →
      ∫ ω, Real.exp (-lam * (dn₁ n ω x y + dn₂ n ω z w)) ∂μ = pairValue (T n) ρ lam x y z w)
    (hmarginal : ∀ n lam, 0 ≤ lam → ∀ u v,
      ∫ ω, Real.exp (-lam * dn₁ n ω u v) ∂μ = ∫ ω, Real.exp (-lam * dn₂ n ω u v) ∂μ)
    (hc₁ : ∀ ω u v, Tendsto (fun n => dn₁ n ω u v) atTop (𝓝 (d₁ ω u v)))
    (hc₂ : ∀ ω u v, Tendsto (fun n => dn₂ n ω u v) atTop (𝓝 (d₂ ω u v)))
    (hm₁' : ∀ u v, Measurable fun ω => d₁ ω u v) (hm₂' : ∀ u v, Measurable fun ω => d₂ ω u v)
    {κ : Nucleotide → Bool} {p lam : ℝ} (hlam : 0 ≤ lam) {B : ℝ}
    (hB : Tendsto (fun n => pairBound (T n) lam) atTop (𝓝 B))
    (P₁ P₂ : Ω → (Fin 4 → Nucleotide) → ℝ) (h₁ : ∀ ω, ∑ X, P₁ ω X = 1)
    (h₂ : ∀ ω, ∑ Y, P₂ ω Y = 1)
    (hD₁ : ∀ ω u v, u ≠ v → ∑ X, P₁ ω X * (if κ (X u) ≠ κ (X v) then 1 else 0) =
      2 * p * (1 - Real.exp (-lam * d₁ ω u v)))
    (hD₂ : ∀ ω u v, u ≠ v → ∑ Y, P₂ ω Y * (if κ (Y u) ≠ κ (Y v) then 1 else 0) =
      2 * p * (1 - Real.exp (-lam * d₂ ω u v)))
    {t : QTopo} (ht : t ≠ .ab_cd) :
    ∫ ω, pairWeightTwo (P₁ ω) (P₂ ω) (lmWeight κ p) t ∂μ + 8 * p ^ 2 * B ≤
      ∫ ω, pairWeightTwo (P₁ ω) (P₂ ω) (lmWeight κ p) .ab_cd ∂μ := by
  have hn₁' : ∀ ω u v, 0 ≤ d₁ ω u v := fun ω u v =>
    ge_of_tendsto' (hc₁ ω u v) fun n => hn₁ n ω u v
  have hn₂' : ∀ ω u v, 0 ≤ d₂ ω u v := fun ω u v =>
    ge_of_tendsto' (hc₂ ω u v) fun n => hn₂ n ω u v
  rw [integral_pairWeight_law hm₁' hm₂' hn₁' hn₂' hlam P₁ P₂ h₁ h₂ hD₁ hD₂,
    integral_pairWeight_law hm₁' hm₂' hn₁' hn₂' hlam P₁ P₂ h₁ h₂ hD₁ hD₂]
  have hgap : ∀ n, lawWeight μ (dn₁ n) (dn₂ n) lam p t + 8 * p ^ 2 * pairBound (T n) lam ≤
      lawWeight μ (dn₁ n) (dn₂ n) lam p .ab_cd := by
    intro n
    let L : PairUnitLaw (T n) ρ :=
      { Ω := Ω, μ := μ, d₁ := dn₁ n, d₂ := dn₂ n, meas₁ := hm₁ n, meas₂ := hm₂ n,
        nonneg₁ := hn₁ n, nonneg₂ := hn₂ n, laplace := hlaplace n, marginal := hmarginal n }
    have e1 := lawWeight_eq_chainWeight L hlam p t
    have e2 := lawWeight_eq_chainWeight L hlam p .ab_cd
    have := chainWeight_gap (hT n) hρ hlam p ht
    simp only [L] at e1 e2
    rw [e1, e2]
    exact this
  have hl := tendsto_lawWeight (μ := μ) hm₁ hm₂ hn₁ hn₂ hc₁ hc₂ hlam p t
  have hr := tendsto_lawWeight (μ := μ) (t := .ab_cd) hm₁ hm₂ hn₁ hn₂ hc₁ hc₂ hlam p
  exact le_of_tendsto_of_tendsto (hl.add (hB.const_mul _)) hr (Eventually.of_forall hgap)

end Caster.Hudson.PairUnit
