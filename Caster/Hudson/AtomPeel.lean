module

public import Caster.Hudson.AtomTiling

/-!
# Peeling the populations of the species tree

The killed functional of the genealogies is a product over the populations of the species tree of
their killing factors (`killFactor`). Integrating out the sources of a population, from the top
down, replaces its factor by the transfer of the chain from the configuration entering it:

* `pathPeel`: along a path of populations each entered by the configuration leaving the one below
  it, from a top function `G z · t` of the chain at the top of the path down to its bottom;
* `rootPeel`: the root population, whose killed functional (`hudsonRoot`) is the root function of
  the chain.
-/

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

open Finset MeasureTheory ProbabilityTheory Phylogenetics Wastral
open Caster.Hudson.PairUnit
open scoped ENNReal

namespace Caster.Hudson

variable {X : Type*} [Fintype X] [DecidableEq X] (sp : Fin 4 → X)

/-- The atoms whose species are in `C`. -/
def atomsIn (C : Finset X) : Finset (Fin 4) := univ.filter fun a => sp a ∈ C

/-- **The killing factor of the population of a cluster** `C ≠ univ`: the factor of the SU lengths
of its atoms apart, at the rate of `C`. -/
def killFactor (σ : SpeciesTree X) (ρ : MSCRateField X) (R lam : ℝ) (C : Finset X)
    (η : Finset X → ℕ → ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(lam * killSum sp (atomsIn sp C) (ρ C)
    ((enteringState (k := 2) σ (fun _ => R) η C).cfg sp) (speciesHeight σ C)
    (speciesHeight σ C + σ.length C) (pairView 0 1 (leavingState (k := 2) σ (fun _ => R) η C)))))

/-- The killing factor of a population reads the sources of the populations inside it only. -/
theorem killFactor_update (σ : SpeciesTree X) (ρ : MSCRateField X) (R lam : ℝ) {C D : Finset X}
    (hC : C ∈ σ.clusters) (hD : ¬ D ⊆ C) (η : Finset X → ℕ → ℝ × ℝ) (ω : ℕ → ℝ × ℝ) :
    killFactor sp σ ρ R lam C (Function.update η D ω) = killFactor sp σ ρ R lam C η := by
  have h := leavingState_congr (k := 2) σ (fun _ => R) (η := Function.update η D ω) (η' := η) _
    rfl hC fun C' _ hsub => Function.update_of_ne (fun e => hD (by rw [← e]; exact hsub)) _ _
  unfold killFactor
  rw [h.1, h.2]

variable [Nonempty X]

theorem measurable_killFactor (σ : SpeciesTree X) {ρ : MSCRateField X}
    (hρi : ∀ D a b, IntervalIntegrable (ρ D) volume a b) (R lam : ℝ) (C : Finset X) :
    Measurable (killFactor sp σ ρ R lam C) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have hG := goodState_enteringState_leavingState (k := 2) σ (fun _ => R) x _
    (rfl : C.card = C.card)
  have hcfg : Measurable fun η => (enteringState (k := 2) σ (fun _ => R) η C).cfg sp := by
    have := (measurable_viewCfg (sp := sp)).comp (hG.1.measurable_pairView 0 1)
    simpa only [Function.comp_def, viewCfg_pairView] using this
  have hv := hG.2.measurable_pairView 0 1
  unfold killFactor
  refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (Measurable.neg
    (Measurable.const_mul ?_ lam)))
  exact measurable_of_countable_fibers
    (N := fun η => (enteringState (k := 2) σ (fun _ => R) η C).cfg sp)
    (g := fun b η => killSum sp (atomsIn sp C) (ρ C) b (speciesHeight σ C)
      (speciesHeight σ C + σ.length C) (pairView 0 1 (leavingState (k := 2) σ (fun _ => R) η C)))
    (fun b => hcfg (measurableSet_singleton b))
    fun b => (measurable_killSum (sp := sp) _ (hρi C) b _ _).comp hv

/-- **Peeling a path of populations**: along a path of populations (`path`) above its lowest one
`N`, each entered by the configuration leaving the one below it, when the transfer of each is
the chain function `G z` between its bottom and its top (`hFK`), the killed functional of the
populations of the path below `D'`, with `G z` of the configuration leaving `D'` at its top, is
`G z` of the configuration entering `N` at its bottom. -/
theorem pathPeel (σ : SpeciesTree X) {ρ : MSCRateField X}
    (hρi : ∀ D a b, IntervalIntegrable (ρ D) volume a b) {R : ℝ} (hR : 0 ≤ R) (lam : ℝ)
    {path : Finset (Finset X)} (hpath : ∀ D ∈ path, D ∈ σ.clusters ∧ D ≠ univ) {N : Finset X}
    (hN : N ∈ path) (hNmin : ∀ D ∈ path, N ⊆ D)
    (hstep : ∀ D ∈ path, D ≠ N → ∃ B ∈ path, B ∈ childClusters σ.clusters D ∧
      ∀ η, (enteringState (k := 2) σ (fun _ => R) η D).cfg sp =
        (leavingState (k := 2) σ (fun _ => R) η B).cfg sp)
    {ζ : Type*} [MeasurableSpace ζ] {G : ζ → Cfg → ℝ → ℝ}
    (hGm : ∀ c t, Measurable fun z => G z c t)
    (hFK : ∀ D ∈ path, ∀ (z : ζ) (s : State X 2), s.Valid → s.Covers D →
      hudsonKill sp R lam (speciesHeight σ D + σ.length D) (atomsIn sp D) (ρ D)
        (fun c => G z c (speciesHeight σ D + σ.length D)) (s, speciesHeight σ D) =
        ENNReal.ofReal (G z (s.cfg sp) (speciesHeight σ D)))
    {P : (Finset X → ℕ → ℝ × ℝ) → ℝ≥0∞} (hP : Measurable P)
    (hPdep : ∀ D ∈ path, ∀ η ω, P (Function.update η D ω) = P η)
    {Z : (Finset X → ℕ → ℝ × ℝ) → ζ} (hZ : Measurable Z)
    (hZdep : ∀ D ∈ path, ∀ η ω, Z (Function.update η D ω) = Z η) :
    ∀ (n : ℕ) {D' : Finset X}, D'.card = n → D' ∈ path →
      ∫⁻ η, P η * (∏ D ∈ path.filter (· ⊆ D'), killFactor sp σ ρ R lam D η) *
          ENNReal.ofReal (G (Z η) ((leavingState (k := 2) σ (fun _ => R) η D').cfg sp)
            (speciesHeight σ D' + σ.length D')) ∂hudsonLaw X =
        ∫⁻ η, P η * ENNReal.ofReal (G (Z η) ((enteringState (k := 2) σ (fun _ => R) η N).cfg sp)
          (speciesHeight σ N)) ∂hudsonLaw X := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro D' hn hD'
  obtain ⟨hD'c, hD'u⟩ := hpath D' hD'
  set below := path.filter fun D => D ⊆ D' ∧ D ≠ D'
  have hsplit : path.filter (· ⊆ D') = insert D' below := by
    ext D
    simp only [below, mem_filter, mem_insert]
    constructor
    · rintro ⟨hD, hsub⟩
      by_cases e : D = D'
      · exact Or.inl e
      · exact Or.inr ⟨hD, hsub, e⟩
    · rintro (rfl | ⟨hD, hsub, -⟩)
      · exact ⟨hD', subset_rfl⟩
      · exact ⟨hD, hsub⟩
  have hnot : D' ∉ below := fun h => (mem_filter.1 h).2.2 rfl
  -- peel `D'`
  have hpeel := lintegral_peel σ sp hR hD'c hD'u (atomsIn sp D') (hρi D') lam
    (g := fun c z => G z c (speciesHeight σ D' + σ.length D')) (fun c => hGm c _)
    (P := fun η => P η * ∏ D ∈ below, killFactor sp σ ρ R lam D η)
    (hP.mul (Finset.measurable_prod _ fun D _ => measurable_killFactor sp σ hρi R lam D))
    (fun η ω => by
      rw [hPdep D' hD' η ω]
      congr 1
      refine prod_congr rfl fun D hD => ?_
      have hD := mem_filter.1 hD
      exact killFactor_update sp σ ρ R lam (hpath D hD.1).1
        (fun h => hD.2.2 (Subset.antisymm hD.2.1 h)) η ω)
    hZ (hZdep D' hD') (Tr := fun z b => G z b (speciesHeight σ D'))
    (fun z s hs hcov => hFK D' hD' z s hs hcov)
  have hlhs : ∀ η, P η * (∏ D ∈ path.filter (· ⊆ D'), killFactor sp σ ρ R lam D η) *
      ENNReal.ofReal (G (Z η) ((leavingState (k := 2) σ (fun _ => R) η D').cfg sp)
        (speciesHeight σ D' + σ.length D')) =
      (P η * ∏ D ∈ below, killFactor sp σ ρ R lam D η) *
        killG sp (atomsIn sp D') (ρ D') lam (speciesHeight σ D' + σ.length D')
          (fun c => G (Z η) c (speciesHeight σ D' + σ.length D'))
          ((enteringState (k := 2) σ (fun _ => R) η D').cfg sp) (speciesHeight σ D')
          (pairView 0 1 (leavingState (k := 2) σ (fun _ => R) η D')) := by
    intro η
    rw [hsplit, prod_insert hnot]
    unfold killG killFactor
    rw [viewCfg_pairView, ENNReal.ofReal_mul (Real.exp_pos _).le]
    ring
  simp_rw [hlhs]
  rw [hpeel]
  by_cases hDN : D' = N
  · subst hDN
    have hbelow : below = ∅ := by
      refine filter_eq_empty_iff.2 fun D hD h => h.2 (Subset.antisymm h.1 (hNmin D hD))
    simp only [hbelow, prod_empty, mul_one]
  · obtain ⟨B, hB, hBc, hent⟩ := hstep D' hD' hDN
    have hBc' := mem_childClusters.1 hBc
    have hbelowB : below = path.filter (· ⊆ B) := by
      ext D
      simp only [below, mem_filter]
      constructor
      · rintro ⟨hD, hsub, hne⟩
        refine ⟨hD, ?_⟩
        obtain ⟨y, hy⟩ := σ.nonempty_of_mem N (hpath N hN).1
        rcases σ.laminar D (hpath D hD).1 B hBc'.1 with h | h | h
        · exact h
        · by_cases eB : D = B
          · exact eB ▸ subset_rfl
          · exact absurd (ssubset_of_subset_of_ne hsub hne)
              (hBc'.2.2 D (hpath D hD).1 (ssubset_of_subset_of_ne h (Ne.symm eB)))
        · exact absurd (hNmin B hB hy) (disjoint_left.1 h (hNmin D hD hy))
      · rintro ⟨hD, hsub⟩
        exact ⟨hD, hsub.trans hBc'.2.1.subset, fun e => not_subset_of_ssubset hBc'.2.1
          (e ▸ hsub)⟩
    have htop := speciesHeight_add_length σ hD'c hBc
    have := ih B.card (hn ▸ card_lt_card hBc'.2.1) rfl hB
    rw [← this, hbelowB]
    refine lintegral_congr fun η => ?_
    rw [hent η, htop]

/-- **Peeling the root population**: integrating out its sources, its killing factor becomes the
root function `Gr` of the configuration entering it, when `Gr` is its killed functional from
every valid state covering all the species. -/
theorem rootPeel (σ : SpeciesTree X) {ρ : MSCRateField X}
    (hρi : ∀ D a b, IntervalIntegrable (ρ D) volume a b) {R : ℝ} (lam : ℝ)
    {P : (Finset X → ℕ → ℝ × ℝ) → ℝ≥0∞} (hP : Measurable P)
    (hPdep : ∀ η ω, P (Function.update η univ ω) = P η) {Gr : Cfg → ℝ}
    (hFK : ∀ s : State X 2, s.Valid → s.Covers univ →
      hudsonRoot sp R lam univ (ρ univ) (s, speciesHeight σ univ) =
        ENNReal.ofReal (Gr (s.cfg sp))) :
    ∫⁻ η, P η * ENNReal.ofReal (Real.exp (-(lam * rootKill sp univ (ρ univ)
        ((enteringState (k := 2) σ (fun _ => R) η univ).cfg sp) (speciesHeight σ univ)
        (evPair (fun _ => R) ⊤ 0 1 (enteringState (k := 2) σ (fun _ => R) η univ,
          speciesHeight σ univ) (η univ))))) ∂hudsonLaw X =
      ∫⁻ η, P η * ENNReal.ofReal (Gr ((enteringState (k := 2) σ (fun _ => R) η univ).cfg sp))
        ∂hudsonLaw X := by
  obtain ⟨x⟩ := ‹Nonempty X›
  set t := speciesHeight σ univ
  set E : (Finset X → ℕ → ℝ × ℝ) → State X 2 := fun η => enteringState σ (fun _ => R) η univ
  have hEdep : ∀ η ω, E (Function.update η univ ω) = E η := fun η ω =>
    enteringState_congr σ _ fun C' _ hC' => Function.update_of_ne (ne_of_lt hC') _ _
  have hGq : GoodState fun q : (ℕ → ℝ × ℝ) × (Finset X → ℕ → ℝ × ℝ) => (E q.2, t) :=
    ((goodState_enteringState_leavingState σ (fun _ => R) x _ rfl).1.comp
      measurable_snd).withTime measurable_const
  have hGE : GoodState fun η : Finset X → ℕ → ℝ × ℝ => (E η, t) :=
    (goodState_enteringState_leavingState σ (fun _ => R) x _ rfl).1.withTime measurable_const
  have hcfg : Measurable fun η => (E η).cfg sp := by
    have := (measurable_viewCfg (sp := sp)).comp (hGE.measurable_pairView 0 1)
    simpa only [Function.comp_def, viewCfg_pairView] using this
  have hev : Measurable fun q : (ℕ → ℝ × ℝ) × (Finset X → ℕ → ℝ × ℝ) =>
      evPair (fun _ => R) ⊤ 0 1 (E q.2, t) q.1 :=
    hGq.measurable_evPair (fun _ => R) ⊤ 0 1 measurable_fst
  set G : (ℕ → ℝ × ℝ) → (Finset X → ℕ → ℝ × ℝ) → ℝ≥0∞ := fun ω η =>
    P η * ENNReal.ofReal (Real.exp (-(lam * rootKill sp univ (ρ univ) ((E η).cfg sp) t
      (evPair (fun _ => R) ⊤ 0 1 (E η, t) ω)))) with hGdef
  have hGm : Measurable fun q : (ℕ → ℝ × ℝ) × (Finset X → ℕ → ℝ × ℝ) => G q.1 q.2 := by
    simp only [hGdef]
    refine (hP.comp measurable_snd).mul (ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp (Measurable.neg (Measurable.const_mul ?_ lam))))
    exact measurable_of_countable_fibers
      (N := fun q : (ℕ → ℝ × ℝ) × (Finset X → ℕ → ℝ × ℝ) => (E q.2).cfg sp)
      (g := fun b (q : (ℕ → ℝ × ℝ) × (Finset X → ℕ → ℝ × ℝ)) =>
        rootKill sp univ (ρ univ) b t (evPair (fun _ => R) ⊤ 0 1 (E q.2, t) q.1))
      (fun b => (hcfg.comp measurable_snd) (measurableSet_singleton b))
      fun b => (measurable_rootKill (sp := sp) univ (hρi univ) b t).comp hev
  have hdep : ∀ ω η, G ω (Function.update η univ fun _ => (0, 0)) = G ω η := by
    intro ω η
    simp only [hGdef, hPdep, hEdep]
  calc _ = ∫⁻ η, G (η univ) η ∂hudsonLaw X := rfl
    _ = ∫⁻ η, ∫⁻ ω, G ω η ∂popSourceLaw ∂hudsonLaw X := lintegral_hudsonLaw_update univ hGm hdep
    _ = _ := by
        refine lintegral_congr fun η => ?_
        have hs := (valid_covers (k := 2) σ (fun _ => R) η _ rfl σ.univ_mem).1
        have hmo : Measurable fun ω => ENNReal.ofReal (Real.exp (-(lam * rootKill sp univ (ρ univ)
            ((E η).cfg sp) t (evPair (fun _ => R) ⊤ 0 1 (E η, t) ω)))) :=
          ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (Measurable.neg
            (Measurable.const_mul ((measurable_rootKill (sp := sp) univ (hρi univ) _ t).comp
              ((GoodState.const (Ω := ℕ → ℝ × ℝ) (E η, t)).measurable_evPair (fun _ => R) ⊤ 0 1
                measurable_id)) lam)))
        rw [hGdef]
        simp only
        rw [lintegral_const_mul _ hmo, ← hFK (E η) hs.1 hs.2]
        rfl

end Caster.Hudson
