module

public import Caster.Hudson.AtomFK

/-!
# The killed functional over the species tree

The sources of the populations of the species tree are independent: integrating out the source of
one population, given the others (`lintegral_hudsonLaw_update`), turns its killed functional into
the transfer of the chain from the configuration entering it (`lintegral_peel`).
-/

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

open Finset MeasureTheory ProbabilityTheory Phylogenetics Wastral
open Caster.Hudson.PairUnit
open scoped ENNReal

namespace Caster.Hudson

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **Integrating out the source of one population**: a function of the sources that reads the
source of `C` only through its first argument is integrated over the source of `C` first. -/
theorem lintegral_hudsonLaw_update (C : Finset X)
    {G : (ℕ → ℝ × ℝ) → (Finset X → ℕ → ℝ × ℝ) → ℝ≥0∞}
    (hG : Measurable fun q : (ℕ → ℝ × ℝ) × (Finset X → ℕ → ℝ × ℝ) => G q.1 q.2)
    (hdep : ∀ ω η, G ω (Function.update η C fun _ => (0, 0)) = G ω η) :
    ∫⁻ η, G (η C) η ∂hudsonLaw X = ∫⁻ η, ∫⁻ ω, G ω η ∂popSourceLaw ∂hudsonLaw X := by
  set W : (Finset X → ℕ → ℝ × ℝ) → (Finset X → ℕ → ℝ × ℝ) :=
    fun η => Function.update η C fun _ => (0, 0)
  have hW : Measurable W := measurable_update_left
  have hZ : Measurable fun η : Finset X → ℕ → ℝ × ℝ => η C := measurable_pi_apply C
  have hind : IndepFun (fun η : Finset X → ℕ → ℝ × ℝ => η C) W (hudsonLaw X) := by
    unfold hudsonLaw
    exact indepFun_eval_update C _
  have hmap : (hudsonLaw X).map (fun η => η C) = popSourceLaw := by
    unfold hudsonLaw
    exact (measurePreserving_eval (fun _ : Finset X => popSourceLaw) C).map_eq
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map hZ.aemeasurable hW.aemeasurable).1 hind
  have hG' : Measurable fun p : (ℕ → ℝ × ℝ) × (Finset X → ℕ → ℝ × ℝ) => G p.1 p.2 := hG
  calc ∫⁻ η, G (η C) η ∂hudsonLaw X = ∫⁻ η, G (η C) (W η) ∂hudsonLaw X := by
        simp only [W, hdep]
    _ = ∫⁻ p, G p.1 p.2 ∂(hudsonLaw X).map fun η => (η C, W η) :=
        (lintegral_map hG' (hZ.prodMk hW)).symm
    _ = ∫⁻ p, G p.1 p.2 ∂(popSourceLaw.prod ((hudsonLaw X).map W)) := by
        rw [hprod, hmap]
    _ = ∫⁻ w, ∫⁻ z, G z w ∂popSourceLaw ∂(hudsonLaw X).map W :=
        lintegral_prod_symm' _ hG'
    _ = ∫⁻ η, ∫⁻ z, G z (W η) ∂popSourceLaw ∂hudsonLaw X :=
        lintegral_map (hG'.lintegral_prod_left') hW
    _ = _ := by simp only [W, hdep]

/-- **Peeling a population**: integrating out the source of the population of `C`, its killed
functional becomes the transfer `Tr` of the chain from the configuration entering it, when `Tr` is
its killed functional from every valid state covering `C`. -/
theorem lintegral_peel [Nonempty X] (σ : SpeciesTree X) (sp : Fin 4 → X) {R : ℝ} (hR : 0 ≤ R)
    {C : Finset X} (hC : C ∈ σ.clusters) (hCu : C ≠ univ) (A : Finset (Fin 4)) {ρ' : ℝ → ℝ}
    (hρ' : ∀ a b, IntervalIntegrable ρ' volume a b) (lam : ℝ) {ζ : Type*} [MeasurableSpace ζ]
    {g : Cfg → ζ → ℝ} (hg : ∀ c, Measurable (g c)) {P : (Finset X → ℕ → ℝ × ℝ) → ℝ≥0∞}
    (hP : Measurable P) (hPdep : ∀ η ω, P (Function.update η C ω) = P η)
    {Z : (Finset X → ℕ → ℝ × ℝ) → ζ} (hZ : Measurable Z)
    (hZdep : ∀ η ω, Z (Function.update η C ω) = Z η) {Tr : (Cfg → ℝ) → Cfg → ℝ}
    (hTr : ∀ f : Cfg → ℝ, (∀ b, 0 ≤ f b ∧ f b ≤ 1) → ∀ s : State X 2, s.Valid → s.Covers C →
      hudsonKill sp R lam (speciesHeight σ C + σ.length C) A ρ' f (s, speciesHeight σ C) =
        ENNReal.ofReal (Tr f (s.cfg sp)))
    (hg01 : ∀ c z, 0 ≤ g c z ∧ g c z ≤ 1) :
    ∫⁻ η, P η * killG sp A ρ' lam (speciesHeight σ C + σ.length C) (fun c => g c (Z η))
        ((enteringState (k := 2) σ (fun _ => R) η C).cfg sp) (speciesHeight σ C)
        (pairView 0 1 (leavingState (k := 2) σ (fun _ => R) η C)) ∂hudsonLaw X =
      ∫⁻ η, P η * ENNReal.ofReal (Tr (fun c => g c (Z η))
        ((enteringState (k := 2) σ (fun _ => R) η C).cfg sp)) ∂hudsonLaw X := by
  obtain ⟨x⟩ := ‹Nonempty X›
  set T := speciesHeight σ C + σ.length C
  set t := speciesHeight σ C
  set E : (Finset X → ℕ → ℝ × ℝ) → State X 2 := fun η => enteringState σ (fun _ => R) η C
  have hL : ∀ η, leavingState (k := 2) σ (fun _ => R) η C =
      outPop (fun _ => R) T (E η, t) (η C) := by
    intro η
    rw [leavingState_eq, populationTop, ite_eq_right hCu]
  have hEdep : ∀ η ω, E (Function.update η C ω) = E η := fun η ω =>
    enteringState_congr σ _ fun C' _ hC' => Function.update_of_ne (ne_of_lt hC') _ _
  have hGE : GoodState fun η : Finset X → ℕ → ℝ × ℝ => (E η, t) :=
    (goodState_enteringState_leavingState σ (fun _ => R) x _ rfl).1.withTime measurable_const
  have hGq : GoodState fun q : (ℕ → ℝ × ℝ) × (Finset X → ℕ → ℝ × ℝ) => (E q.2, t) :=
    ((goodState_enteringState_leavingState σ (fun _ => R) x _ rfl).1.comp
      measurable_snd).withTime measurable_const
  have hv : Measurable fun q : (ℕ → ℝ × ℝ) × (Finset X → ℕ → ℝ × ℝ) =>
      pairView 0 1 (outPop (fun _ => R) T (E q.2, t) q.1) :=
    (hGq.outPop x _ T measurable_fst (measurable_const (a := (0 : ℝ)))).measurable_pairView 0 1
  have hcfg : Measurable fun η => (E η).cfg sp := by
    have := (measurable_viewCfg (sp := sp)).comp (hGE.measurable_pairView 0 1)
    simpa only [Function.comp_def, viewCfg_pairView] using this
  set G : (ℕ → ℝ × ℝ) → (Finset X → ℕ → ℝ × ℝ) → ℝ≥0∞ := fun ω η =>
    P η * killG sp A ρ' lam T (fun c => g c (Z η)) ((E η).cfg sp) t
      (pairView 0 1 (outPop (fun _ => R) T (E η, t) ω)) with hGdef
  have hGm : Measurable fun q : (ℕ → ℝ × ℝ) × (Finset X → ℕ → ℝ × ℝ) => G q.1 q.2 := by
    simp only [hGdef]
    refine (hP.comp measurable_snd).mul ?_
    refine measurable_of_countable_fibers (N := fun q : (ℕ → ℝ × ℝ) × (Finset X → ℕ → ℝ × ℝ) =>
      (E q.2).cfg sp)
      (g := fun b (q : (ℕ → ℝ × ℝ) × (Finset X → ℕ → ℝ × ℝ)) =>
        killG sp A ρ' lam T (fun c => g c (Z q.2)) b t
          (pairView 0 1 (outPop (fun _ => R) T (E q.2, t) q.1)))
      (fun b => (hcfg.comp measurable_snd) (measurableSet_singleton b))
      fun b => ?_
    unfold killG
    refine ENNReal.measurable_ofReal.comp (Measurable.mul ?_ ?_)
    · exact Real.measurable_exp.comp ((((measurable_killSum (sp := sp) A hρ' b t T).comp
        hv).const_mul lam).neg)
    · refine measurable_of_countable_fibers
        (N := fun q : (ℕ → ℝ × ℝ) × (Finset X → ℕ → ℝ × ℝ) =>
          viewCfg sp (pairView 0 1 (outPop (fun _ => R) T (E q.2, t) q.1)))
        (g := fun c (q : (ℕ → ℝ × ℝ) × (Finset X → ℕ → ℝ × ℝ)) => g c (Z q.2))
        (fun c => ((measurable_viewCfg (sp := sp)).comp hv) (measurableSet_singleton c))
        fun c => (hg c).comp (hZ.comp measurable_snd)
  have hdep : ∀ ω η, G ω (Function.update η C fun _ => (0, 0)) = G ω η := by
    intro ω η
    simp only [hGdef, hPdep, hZdep, hEdep]
  calc ∫⁻ η, P η * killG sp A ρ' lam T (fun c => g c (Z η)) ((E η).cfg sp) t
        (pairView 0 1 (leavingState (k := 2) σ (fun _ => R) η C)) ∂hudsonLaw X =
      ∫⁻ η, G (η C) η ∂hudsonLaw X := by
        refine lintegral_congr fun η => ?_
        rw [hL]
    _ = ∫⁻ η, ∫⁻ ω, G ω η ∂popSourceLaw ∂hudsonLaw X :=
        lintegral_hudsonLaw_update C hGm hdep
    _ = _ := by
        refine lintegral_congr fun η => ?_
        have hs := valid_covers (k := 2) σ (fun _ => R) η _ rfl hC
        have hmo : Measurable fun ω => killG sp A ρ' lam T (fun c => g c (Z η)) ((E η).cfg sp) t
            (pairView 0 1 (outPop (fun _ => R) T (E η, t) ω)) :=
          (measurable_killG (sp := sp) A hρ' lam T _ _ t).comp
            (((GoodState.const (Ω := ℕ → ℝ × ℝ) (E η, t)).outPop x _ T measurable_id
              (measurable_const (a := (0 : ℝ)))).measurable_pairView 0 1)
        rw [hGdef]
        simp only
        rw [lintegral_const_mul _ hmo, ← hTr (fun c => g c (Z η)) (fun c => hg01 c (Z η)) (E η)
          hs.1.1 hs.1.2]
        congr 1
        refine lintegral_congr_ae ?_
        filter_upwards [ae_outPopD_eq (fun _ => hR) T (st := (E η, t)) hs.1.1] with ω hω
        rw [hω]

/-! ### The configuration entering a population -/

theorem lins_foldr_append {k : ℕ} (L : List (State X k)) :
    (L.foldr State.append State.empty).lins = L.flatMap State.lins := by
  induction L with
  | nil => rfl
  | cons s L ih => simp [State.append, ih]

/-- **The configuration entering a population** reads, on the atoms of a child, the configuration
leaving the child. -/
theorem cfg_entering_child [Nonempty X] (σ : SpeciesTree X) (sp : Fin 4 → X) (R : ℝ)
    {C : Finset X} (hC : C ∈ σ.clusters) {B : Finset X} (hB : B ∈ childClusters σ.clusters C)
    (η : Finset X → ℕ → ℝ × ℝ) {a : Fin 4} (ha : sp a ∈ B) :
    (enteringState (k := 2) σ (fun _ => R) η C).cfg sp a =
      (leavingState (k := 2) σ (fun _ => R) η B).cfg sp a := by
  have hBc := mem_childClusters.1 hB
  have hBu : B ≠ univ := fun h => absurd hBc.2.1 (h ▸ not_ssubset_of_subset (subset_univ C))
  set LB := leavingState (k := 2) σ (fun _ => R) η B
  set EC := enteringState (k := 2) σ (fun _ => R) η C
  have hLB := (valid_covers (k := 2) σ (fun _ => R) η _ rfl hBc.1).2
  have hnfB := State.found_eq_none_of_covers hLB.1 hBu hLB.2
  have hEC := (valid_covers (k := 2) σ (fun _ => R) η _ rfl hC).1
  -- the lineage of the child carrying the atom
  have hla : ∃ l ∈ LB.lins, l.HasAtom sp a := by
    have hx : sp a ∈ lineageTaxa (LB.forest (atomSite a)) :=
      (hLB.2 (atomSite a)).symm.subset (Finset.mem_toList.2 ha)
    obtain ⟨T, hT, hxT⟩ := List.mem_flatMap.1 hx
    rw [State.forest_eq, hnfB, Option.toList_none, List.append_nil] at hT
    obtain ⟨l, hl, hlT⟩ := List.mem_filterMap.1 hT
    unfold Lineage.siteTree at hlT
    split_ifs at hlT with hj
    cases Option.some_inj.1 hlT
    exact ⟨l, hl, hj, List.mem_toFinset.2 hxT⟩
  obtain ⟨l, hl, hla⟩ := hla
  -- the lineages of the children are not complete
  have hcard : C.card ≠ 1 := by
    intro h1
    obtain ⟨y, hy⟩ := σ.nonempty_of_mem B hBc.1
    have := Finset.card_lt_card hBc.2.1
    have := Finset.card_pos.2 ⟨y, hy⟩
    omega
  have hpre : ∀ l' ∈ (preEntering (k := 2) σ (fun _ => R) η C).lins,
      ∃ B' ∈ childClusters σ.clusters C, l' ∈ (leavingState (k := 2) σ (fun _ => R) η B').lins := by
    intro l' hl'
    simp only [preEntering, State.append, hcard, ite_false, List.nil_append,
      lins_foldr_append, List.mem_flatMap, List.mem_map] at hl'
    obtain ⟨s', ⟨B', hB', rfl⟩, hl''⟩ := hl'
    exact ⟨B', Finset.mem_toList.1 hB', hl''⟩
  have hnc : ∀ l' ∈ (preEntering (k := 2) σ (fun _ => R) η C).lins, ∀ i ∈ l'.sites,
      ¬ l'.Complete i := by
    intro l' hl' i hi
    obtain ⟨B', hB', hl''⟩ := hpre l' hl'
    have hB'c := mem_childClusters.1 hB'
    have hB'u : B' ≠ univ := fun h => absurd hB'c.2.1 (h ▸ not_ssubset_of_subset (subset_univ C))
    exact State.not_complete_of_covers hB'u
      (valid_covers (k := 2) σ (fun _ => R) η _ rfl hB'c.1).2.2 hl'' hi
  have hmemE : l ∈ EC.lins := by
    rw [show EC = (preEntering (k := 2) σ (fun _ => R) η C).settle from
      enteringState_eq_settle _ _ _ _]
    simp only [State.settle, List.mem_filter, List.mem_map, decide_eq_true_eq]
    have hlpre : l ∈ (preEntering (k := 2) σ (fun _ => R) η C).lins := by
      simp only [preEntering, State.append, hcard, ite_false, List.nil_append,
        lins_foldr_append, List.mem_flatMap, List.mem_map]
      exact ⟨LB, ⟨B, Finset.mem_toList.2 hB, rfl⟩, hl⟩
    have hset := Lineage.settle_eq_self (hnc l hlpre)
    exact ⟨⟨l, hlpre, hset⟩, hset ▸ hLB.1.nonempty l hl⟩
  have hnfE : ∀ j, EC.found j = none := by
    intro j
    rw [show EC = (preEntering (k := 2) σ (fun _ => R) η C).settle from
      enteringState_eq_settle _ _ _ _]
    have hfind : (preEntering (k := 2) σ (fun _ => R) η C).lins.find?
        (fun l' => decide (j ∈ l'.sites ∧ l'.Complete j)) = none := by
      rw [List.find?_eq_none]
      intro l' hl'
      simp only [decide_eq_true_eq, not_and]
      exact fun hj => hnc l' hl' j hj
    simp only [State.settle, hfind]
    exact (preEntering_spec σ (fun _ => R) η hC (fun B' hB' =>
      (valid_covers (k := 2) σ (fun _ => R) η _ rfl
        (mem_childClusters.1 (Finset.mem_toList.1 hB')).1).2) j).2.2
  rw [State.cfg_eq_min_atoms hEC.1 hnfE hmemE hla, State.cfg_eq_min_atoms hLB.1 hnfB hl hla]

end Caster.Hudson
