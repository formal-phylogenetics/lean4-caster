module

public import Caster.Hudson.AtomMerge
public import Caster.Hudson.PairLump

/-!
# The killing of the atoms along a population

For a pair unit and a quartet of species, each atom is apart from its partner (the other atom of
its site) until their merge height in the genealogy of their site (`atomMerge`). Along a population
of rate `ρ'` (SU per CU), an atom apart from its partner accumulates its SU length, at the rate
`ρ'`, until it merges or the population ends; the factor `exp (-lam · ∑ …)` of these lengths
(`killFactor`) is read from the pair view of the state leaving the population.
-/

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

open Finset MeasureTheory ProbabilityTheory Phylogenetics Wastral
open scoped ENNReal
open Caster.Hudson.PairUnit

namespace Caster.Hudson

variable {X : Type*} [Fintype X] [DecidableEq X] (sp : Fin 4 → X)

/-! ### The merge height of an atom -/

/-- The forest of the site `j` of a view. -/
def viewForest (o : PairView X) (j : Fin 2) : ForestObs X := if j = 0 then o.1 else o.2.1

theorem viewForest_pairView (s : State X 2) (j : Fin 2) :
    viewForest (pairView 0 1 s) j = forestObs (s.forest j) := by
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> rfl

theorem atomSite_partner (a : Fin 4) : atomSite (partner a) = atomSite a := by
  fin_cases a <;> decide

theorem partner_ne (a : Fin 4) : partner a ≠ a := by
  fin_cases a <;> decide

theorem partner_partner (a : Fin 4) : partner (partner a) = a := by
  fin_cases a <;> decide

/-- **The merge height of an atom** with its partner, in a view. -/
def atomMerge (o : PairView X) (a : Fin 4) : WithTop ℝ :=
  mergeHt (viewForest o (atomSite a)) (sp a) (sp (partner a))

/-! ### Atoms together in a valid state -/

section Together

variable {sp} {s : State X 2}

/-- In a valid state, an atom is not both on a lineage and in the recorded tree of its site. -/
private theorem State.not_hasAtom_and_found (hs : s.Valid) {l : Lineage X 2} (hl : l ∈ s.lins)
    {a : Fin 4} (ha : l.HasAtom sp a) : ¬ s.FoundAtom sp a := by
  rintro ⟨T, hT, haT⟩
  have hmem : l.tree (atomSite a) ∈ s.forest (atomSite a) := State.tree_mem_forest hl ha.1
  have hT' : T ∈ s.forest (atomSite a) := by
    rw [State.forest_eq, hT]
    exact List.mem_append_right _ (by simp)
  have hv := hs.forest (atomSite a)
  have hc := hs.found _ T hT
  rw [State.forest_eq] at hmem hT' hv
  rw [hT] at hv hmem
  simp only [Option.toList_some] at hv hmem
  rcases List.mem_append.1 hmem with hm | hm
  · have hv' := (hv.perm List.perm_append_comm)
    simp only [List.singleton_append] at hv'
    exact Finset.disjoint_left.1 (disjoint_leafSet_of_validForest_cons hv' hm) haT ha.2
  · rw [List.mem_singleton] at hm
    rw [← hm] at hc
    -- the tree of the lineage holds all the species: it is the recorded one twice
    have hv' := hv
    unfold ValidForest lineageTaxa at hv'
    rw [List.flatMap_append, List.nodup_append] at hv'
    have hx : sp a ∈ ((s.lins.filterMap fun l => l.siteTree (atomSite a)).flatMap
        fun T => T.tree.leaves) := by
      refine List.mem_flatMap.2 ⟨l.tree (atomSite a), ?_, ?_⟩
      · exact List.mem_filterMap.2 ⟨l, hl, by simp [Lineage.siteTree, ha.1]⟩
      · exact List.mem_toFinset.1 ha.2
    have hx' : sp a ∈ ([T].flatMap fun T => T.tree.leaves) := by
      simpa using List.mem_toFinset.1 haT
    exact hv'.2.2 _ hx _ hx' rfl

theorem State.Together.symm {a a' : Fin 4} (h : s.Together sp a a') : s.Together sp a' a := by
  rcases h with ⟨l, hl, h1, h2⟩ | ⟨hj, h1, h2⟩
  · exact Or.inl ⟨l, hl, h2, h1⟩
  · exact Or.inr ⟨hj.symm, h2, h1⟩

theorem State.Together.trans (hs : s.Valid) {a b c : Fin 4} (h1 : s.Together sp a b)
    (h2 : s.Together sp b c) : s.Together sp a c := by
  rcases h1 with ⟨l, hl, ha, hb⟩ | ⟨hj, ha, hb⟩ <;>
    rcases h2 with ⟨l', hl', hb', hc⟩ | ⟨hj', hb', hc⟩
  · exact Or.inl ⟨l, hl, ha, State.eq_of_hasAtom hs hl' hl hb' hb ▸ hc⟩
  · exact absurd hb' (State.not_hasAtom_and_found hs hl hb)
  · exact absurd hb (State.not_hasAtom_and_found hs hl' hb')
  · exact Or.inr ⟨hj.trans hj', ha, hc⟩

private theorem State.Together.refl_left {a b : Fin 4} (h : s.Together sp a b) :
    s.Together sp a a := by
  rcases h with ⟨l, hl, ha, -⟩ | ⟨-, ha, -⟩
  · exact Or.inl ⟨l, hl, ha, ha⟩
  · exact Or.inr ⟨rfl, ha, ha⟩

theorem State.block_eq_of_together (hs : s.Valid) {a a' : Fin 4} (h : s.Together sp a a') :
    s.block sp a = s.block sp a' := by
  have haa := h.refl_left
  have ha'a' := h.symm.refl_left
  ext x
  simp only [State.block, mem_insert, mem_filter, mem_univ, true_and]
  constructor
  · rintro (rfl | hx)
    · exact Or.inr h.symm
    · exact Or.inr (h.symm.trans hs hx)
  · rintro (rfl | hx)
    · exact Or.inr h
    · exact Or.inr (h.trans hs hx)

/-- **Two atoms have one label exactly when they are together.** -/
theorem State.cfg_eq_iff (hs : s.Valid) {a a' : Fin 4} (hne : a ≠ a') :
    s.cfg sp a = s.cfg sp a' ↔ s.Together sp a a' := by
  constructor
  · intro he
    unfold State.cfg at he
    set m := (s.block sp a).min' (insert_nonempty _ _)
    have hm : m ∈ s.block sp a := min'_mem _ _
    have hm' : m ∈ s.block sp a' := he ▸ min'_mem _ _
    simp only [State.block, mem_insert, mem_filter, mem_univ, true_and] at hm hm'
    rcases hm with h | h <;> rcases hm' with h' | h'
    · exact absurd (h.symm.trans h') hne
    · exact h ▸ h'.symm
    · exact h' ▸ h
    · exact h.trans hs h'.symm
  · intro h
    unfold State.cfg
    congr 1
    exact State.block_eq_of_together hs h

/-- **An atom and its partner have one label exactly when one tree of their site holds both.** -/
theorem State.cfg_partner_iff (hs : s.Valid) (a : Fin 4) :
    s.cfg sp a = s.cfg sp (partner a) ↔
      TogetherF (forestObs (s.forest (atomSite a))) (sp a) (sp (partner a)) := by
  rw [State.cfg_eq_iff hs (partner_ne a).symm, ← viewTogether_pairView_iff]
  constructor
  · rintro (⟨-, c, hc, h1, h2⟩ | ⟨ℓ, hℓ, h1, h2⟩)
    · rw [viewRoots, show (pairView 0 1 s) = (forestObs (s.forest 0), forestObs (s.forest 1),
        pairLinks 0 1 s) from rfl] at hc
      refine ⟨c, ?_, h1, h2⟩
      rcases atomSite_eq_or a with h | h <;> simp only [h] at hc ⊢ <;> simpa using hc
    · obtain ⟨l, hl, h0, h1', rfl⟩ := mem_pairLinks.1 hℓ
      unfold linkHas at h1 h2
      rw [atomSite_partner] at h2
      refine ⟨(l.tree (atomSite a)).tree.leafSet,
        State.mem_roots.2 (Or.inl ⟨l, hl, ?_, rfl⟩), ?_, ?_⟩
      · rcases atomSite_eq_or a with h | h <;> rw [h] <;> assumption
      · rcases atomSite_eq_or a with h | h
        · rw [h]; rw [ite_eq_left h] at h1; exact h1
        · rw [h]; rw [ite_eq_right (by rw [h]; decide)] at h1; exact h1
      · rcases atomSite_eq_or a with h | h
        · rw [h]; rw [ite_eq_left h] at h2; exact h2
        · rw [h]; rw [ite_eq_right (by rw [h]; decide)] at h2; exact h2
  · rintro ⟨c, hc, h1, h2⟩
    refine Or.inl ⟨(atomSite_partner a).symm, c, ?_, h1, h2⟩
    rw [viewRoots]
    rcases atomSite_eq_or a with h | h <;> rw [h] at hc ⊢ <;> exact hc

end Together

/-! ### Good sources and the merge heights along a run -/

/-- Sources of a population with nonnegative waiting times. -/
def GoodSrc (ω : ℕ → ℝ × ℝ) : Prop := ∀ n, 0 ≤ (ω n).1

/-- Almost every source of a population is good. -/
theorem ae_goodSrc : ∀ᵐ ω ∂popSourceLaw, GoodSrc ω := by
  unfold GoodSrc
  rw [ae_all_iff]
  intro n
  have hmap : popSourceLaw.map (fun ω : ℕ → ℝ × ℝ => ω n) = (expMeasure 1).prod uniform01 :=
    Measure.infinitePi_map_eval _ n
  have h1 : ∀ᵐ p ∂(expMeasure 1).prod uniform01, 0 ≤ p.1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_nonneg_expMeasure 1)
  rw [← hmap] at h1
  exact ae_of_ae_map (measurable_pi_apply n).aemeasurable h1

private theorem GoodSrc.shift {ω : ℕ → ℝ × ℝ} (h : GoodSrc ω) : GoodSrc fun m => ω (m + 1) :=
  fun n => h (n + 1)

variable {k : ℕ}

/-- **An invariant of the steps with good sources** holds along the run. -/
private theorem runPop_good_inv {r : ℕ → ℝ} {top : WithTop ℝ} (P : State X k × ℝ → Prop)
    (hstep : ∀ st st' p, P st → 0 ≤ p.1 → stepPop r top p st = some st' → P st') :
    ∀ (n : ℕ) (st : State X k × ℝ) (ω : ℕ → ℝ × ℝ), GoodSrc ω → P st →
      P (runPop r top n st ω)
  | 0, _, _, _, h => h
  | n + 1, st, ω, hω, h => by
    rw [runPop]
    split
    · next st' hst' =>
      exact runPop_good_inv P hstep n st' _ hω.shift (hstep st st' (ω 0) h (hω 0) hst')
    · exact h

/-- The invariant holds at the state leaving the population, at some height. -/
theorem outPop_good_inv {r : ℕ → ℝ} {top : WithTop ℝ} (P : State X k × ℝ → Prop)
    (hstep : ∀ st st' p, P st → 0 ≤ p.1 → stepPop r top p st = some st' → P st')
    (st : State X k × ℝ) {ω : ℕ → ℝ × ℝ} (hω : GoodSrc ω) (h : P st) :
    ∃ t', P (outPop r top st ω, t') := by
  classical
  unfold outPop
  split_ifs with hs
  · exact ⟨_, runPop_good_inv P hstep _ st ω hω h⟩
  · exact ⟨st.2, h⟩

/-- **The merge heights along a run with good sources**: two species together at the start keep
their merge height; two species apart at the start are apart at the end or have a merge height
above the start. -/
theorem outPop_mergeHt {r : ℕ → ℝ} {top : WithTop ℝ} {s : State X k} (hs : s.Valid) (t : ℝ)
    {ω : ℕ → ℝ × ℝ} (hω : GoodSrc ω) (j : Fin k) (x y : X) :
    (TogetherF (forestObs (s.forest j)) x y →
      mergeHt (forestObs ((outPop r top (s, t) ω).forest j)) x y =
        mergeHt (forestObs (s.forest j)) x y) ∧
    (¬ TogetherF (forestObs (s.forest j)) x y →
      mergeHt (forestObs ((outPop r top (s, t) ω).forest j)) x y = ⊤ ∨
        ∃ h : ℝ, mergeHt (forestObs ((outPop r top (s, t) ω).forest j)) x y = h ∧ t ≤ h) := by
  set F0 := forestObs (s.forest j)
  let P : State X k × ℝ → Prop := fun st => t ≤ st.2 ∧ st.1.Valid ∧
    (TogetherF F0 x y → mergeHt (forestObs (st.1.forest j)) x y = mergeHt F0 x y) ∧
    (¬ TogetherF F0 x y → mergeHt (forestObs (st.1.forest j)) x y = ⊤ ∨
      ∃ h : ℝ, mergeHt (forestObs (st.1.forest j)) x y = h ∧ t ≤ h)
  have hstep : ∀ st st' p, P st → 0 ≤ p.1 → stepPop r top p st = some st' → P st' := by
    rintro ⟨s1, t1⟩ ⟨s2, t2⟩ p ⟨ht, hv, h1, h2⟩ hp hst
    obtain ⟨hrate, ht2, -⟩ := stepPop_eq_some_spec hst
    obtain ⟨e, he, hs2⟩ := exists_of_stepPop_eq_some hst
    simp only at ht2 hs2 hrate he
    have ht12 : t1 ≤ t2 := by rw [ht2]; exact le_add_of_nonneg_right (div_nonneg hp hrate.le)
    have hm := State.mergeHt_apply_settle hv he t2 j x y
    rw [← hs2] at hm
    refine ⟨ht.trans ht12, hs2 ▸ hv.apply_settle he t2, ?_, ?_⟩
    · intro hT
      have hT1 : TogetherF (forestObs (s1.forest j)) x y := by
        by_contra hn
        have := (mergeHt_eq_top_iff _ _ _).2 hn
        rw [h1 hT] at this
        exact (mergeHt_eq_top_iff _ _ _).1 this hT
      simp only at hm ⊢
      rw [hm, ite_eq_left hT1, h1 hT]
    · intro hT
      simp only at hm ⊢
      rw [hm]
      split_ifs with hT1 hT2
      · exact h2 hT
      · exact Or.inr ⟨t2, rfl, ht.trans ht12⟩
      · exact Or.inl rfl
  obtain ⟨t', -, -, h1, h2⟩ := outPop_good_inv P hstep (s, t) hω
    ⟨le_rfl, hs, fun _ => rfl, fun hT => Or.inl ((mergeHt_eq_top_iff _ _ _).2 hT)⟩
  exact ⟨h1, h2⟩

/-- The merge heights at every step of a run with good sources, as `outPop_mergeHt`. -/
theorem runPop_mergeHt {r : ℕ → ℝ} {top : WithTop ℝ} {s : State X k} (hs : s.Valid) (t : ℝ)
    {ω : ℕ → ℝ × ℝ} (hω : GoodSrc ω) (n : ℕ) (j : Fin k) (x y : X) :
    (TogetherF (forestObs (s.forest j)) x y →
      mergeHt (forestObs ((runPop r top n (s, t) ω).1.forest j)) x y =
        mergeHt (forestObs (s.forest j)) x y) ∧
    (¬ TogetherF (forestObs (s.forest j)) x y →
      mergeHt (forestObs ((runPop r top n (s, t) ω).1.forest j)) x y = ⊤ ∨
        ∃ h : ℝ, mergeHt (forestObs ((runPop r top n (s, t) ω).1.forest j)) x y = h ∧ t ≤ h) := by
  set F0 := forestObs (s.forest j)
  let P : State X k × ℝ → Prop := fun st => t ≤ st.2 ∧ st.1.Valid ∧
    (TogetherF F0 x y → mergeHt (forestObs (st.1.forest j)) x y = mergeHt F0 x y) ∧
    (¬ TogetherF F0 x y → mergeHt (forestObs (st.1.forest j)) x y = ⊤ ∨
      ∃ h : ℝ, mergeHt (forestObs (st.1.forest j)) x y = h ∧ t ≤ h)
  have hstep : ∀ st st' p, P st → 0 ≤ p.1 → stepPop r top p st = some st' → P st' := by
    rintro ⟨s1, t1⟩ ⟨s2, t2⟩ p ⟨ht, hv, h1, h2⟩ hp hst
    obtain ⟨hrate, ht2, -⟩ := stepPop_eq_some_spec hst
    obtain ⟨e, he, hs2⟩ := exists_of_stepPop_eq_some hst
    simp only at ht2 hs2 hrate he
    have ht12 : t1 ≤ t2 := by rw [ht2]; exact le_add_of_nonneg_right (div_nonneg hp hrate.le)
    have hm := State.mergeHt_apply_settle hv he t2 j x y
    rw [← hs2] at hm
    refine ⟨ht.trans ht12, hs2 ▸ hv.apply_settle he t2, ?_, ?_⟩
    · intro hT
      have hT1 : TogetherF (forestObs (s1.forest j)) x y := by
        by_contra hn
        have := (mergeHt_eq_top_iff _ _ _).2 hn
        rw [h1 hT] at this
        exact (mergeHt_eq_top_iff _ _ _).1 this hT
      simp only at hm ⊢
      rw [hm, ite_eq_left hT1, h1 hT]
    · intro hT
      simp only at hm ⊢
      rw [hm]
      split_ifs with hT1 hT2
      · exact h2 hT
      · exact Or.inr ⟨t2, rfl, ht.trans ht12⟩
      · exact Or.inl rfl
  obtain ⟨-, -, h1, h2⟩ := runPop_good_inv P hstep n (s, t) ω hω
    ⟨le_rfl, hs, fun _ => rfl, fun hT => Or.inl ((mergeHt_eq_top_iff _ _ _).2 hT)⟩
  exact ⟨h1, h2⟩

/-! ### The first step of an integral -/

private theorem lintegral_list_sum_measure {α β : Type*} [MeasurableSpace β] (L : List α)
    (μ : α → Measure β) (g : β → ℝ≥0∞) :
    ∫⁻ x, g x ∂(L.map μ).sum = (L.map fun a => ∫⁻ x, g x ∂μ a).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [lintegral_add_measure, ih]

private theorem list_sum_measure_apply {α β : Type*} [MeasurableSpace β] (L : List α)
    (μ : α → Measure β) (B : Set β) :
    (L.map μ).sum B = (L.map fun a => μ a B).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih]

/-- **The first step of the integral of an observable of the run, against a fast clock** `Λ` at
least the total rate. -/
theorem popSourceLaw_firstStep_lintegral [Nonempty X] {r : ℕ → ℝ} (hr : ∀ b, 0 ≤ r b)
    (top : WithTop ℝ) {β : Type*} [MeasurableSpace β] (Φ : State X k × ℝ → (ℕ → ℝ × ℝ) → β)
    {s : State X k} (φ₀ : β)
    (hshift : ∀ (t' : ℝ) (st' : State X k × ℝ) (ω : ℕ → ℝ × ℝ),
      stepPop r top (ω 0) (s, t') = some st' → Φ (s, t') ω = Φ st' fun m => ω (m + 1))
    (hnone : ∀ (t' : ℝ) (ω : ℕ → ℝ × ℝ), stepPop r top (ω 0) (s, t') = none →
      Φ (s, t') ω = φ₀)
    (hmeas : ∀ (Ω : Type) [MeasurableSpace Ω] (S : Ω → State X k × ℝ) (W : Ω → ℕ → ℝ × ℝ),
      GoodState S → Measurable W → Measurable fun q => Φ (S q) (W q))
    {Λ : ℝ} (hΛ : 0 < Λ) (hsΛ : rate r s ≤ Λ) {g : β → ℝ≥0∞} (hg : Measurable g) (t : ℝ) :
    ∫⁻ ω, g (Φ (s, t) ω) ∂popSourceLaw = ∫⁻ w, (if ((t + w : ℝ) : WithTop ℝ) < top then
      (((events r s).map fun p => ENNReal.ofReal p.2 *
          ∫⁻ ω, g (Φ ((s.apply p.1 (t + w)).settle, t + w) ω) ∂popSourceLaw).sum +
        ENNReal.ofReal (Λ - rate r s) * ∫⁻ ω, g (Φ (s, t + w) ω) ∂popSourceLaw) /
          ENNReal.ofReal Λ
      else g φ₀) ∂expMeasure Λ := by
  obtain ⟨x⟩ := ‹Nonempty X›
  set μ : State X k × ℝ → Measure β := fun st => popSourceLaw.map (Φ st) with hμdef
  have hm : ∀ st, Measurable (Φ st) := fun st =>
    hmeas (ℕ → ℝ × ℝ) (fun _ => st) id (GoodState.const st) measurable_id
  have hS : ∀ e : Event, GoodState fun w : ℝ => ((s.apply e (t + w)).settle, t + w) := fun e =>
    (GoodState.const (Ω := ℝ) (s, (0 : ℝ))).applySettle x e (measurable_const_add t)
  have hS0 : GoodState fun w : ℝ => (s, t + w) :=
    (GoodState.const (Ω := ℝ) (s, (0 : ℝ))).withTime (measurable_const_add t)
  set K : ℝ → Measure β := fun w => if ((t + w : ℝ) : WithTop ℝ) < top then
    (ENNReal.ofReal Λ)⁻¹ • (((events r s).map fun p =>
      ENNReal.ofReal p.2 • μ ((s.apply p.1 (t + w)).settle, t + w)).sum +
      ENNReal.ofReal (Λ - rate r s) • μ (s, t + w)) else Measure.dirac φ₀ with hKdef
  have hKB : ∀ w (B : Set β), MeasurableSet B → K w B = (if ((t + w : ℝ) : WithTop ℝ) < top then
      (((events r s).map fun p => ENNReal.ofReal p.2 *
          popSourceLaw {ω | Φ ((s.apply p.1 (t + w)).settle, t + w) ω ∈ B}).sum +
        ENNReal.ofReal (Λ - rate r s) * popSourceLaw {ω | Φ (s, t + w) ω ∈ B}) /
          ENNReal.ofReal Λ
      else B.indicator 1 φ₀) := by
    intro w B hB
    simp only [hKdef]
    split_ifs
    · rw [smul_apply, add_apply, smul_apply, smul_eq_mul,
        smul_eq_mul, ENNReal.div_eq_inv_mul]
      congr 2
      · rw [show ((events r s).map fun p => ENNReal.ofReal p.2 •
            μ ((s.apply p.1 (t + w)).settle, t + w)) =
            (events r s).map (fun p => ENNReal.ofReal p.2 •
              μ ((s.apply p.1 (t + w)).settle, t + w)) from rfl,
          list_sum_measure_apply]
        congr 1
        refine List.map_congr_left fun p _ => ?_
        rw [smul_apply, smul_eq_mul, hμdef, Measure.map_apply (hm _) hB]
        rfl
      · rw [hμdef]
        simp only [Measure.map_apply (hm _) hB]
        rfl
    · rw [Measure.dirac_apply' _ hB]
  have hP : ∀ (Ω : Type) [MeasurableSpace Ω] (S : Ω → State X k × ℝ), GoodState S →
      ∀ B : Set β, MeasurableSet B → Measurable fun q => popSourceLaw {ω | Φ (S q) ω ∈ B} :=
    fun Ω _ S hS' B hB => measurable_measure_prodMk_left
      ((hmeas (Ω × (ℕ → ℝ × ℝ)) _ _ (hS'.comp measurable_fst) measurable_snd) hB)
  have hK : Measurable K := by
    refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    have e : (fun w => K w B) = fun w => (if ((t + w : ℝ) : WithTop ℝ) < top then
        (((events r s).map fun p => ENNReal.ofReal p.2 *
            popSourceLaw {ω | Φ ((s.apply p.1 (t + w)).settle, t + w) ω ∈ B}).sum +
          ENNReal.ofReal (Λ - rate r s) * popSourceLaw {ω | Φ (s, t + w) ω ∈ B}) /
            ENNReal.ofReal Λ
        else B.indicator 1 φ₀) := funext fun w => hKB w B hB
    rw [e]
    refine Measurable.ite (Measurable.measurableSet_coe_lt (measurable_const_add t) top) ?_
      measurable_const
    refine Measurable.div_const (Measurable.add ?_ ((hP ℝ _ hS0 B hB).const_mul _)) _
    exact hudson_measurable_list_sum _ _ fun p _ => (hP ℝ _ (hS p.1) B hB).const_mul _
  have hμK : μ (s, t) = (expMeasure Λ).bind K := by
    ext B hB
    rw [Measure.bind_apply hB hK.aemeasurable, hμdef]
    simp only
    rw [Measure.map_apply (hm _) hB]
    rw [show popSourceLaw (Φ (s, t) ⁻¹' B) = popSourceLaw {ω | Φ (s, t) ω ∈ B} from rfl,
      popSourceLaw_firstStep_unif hr top Φ φ₀ hshift hnone hmeas hΛ hsΛ hB t]
    exact lintegral_congr fun w => (hKB w B hB).symm
  calc ∫⁻ ω, g (Φ (s, t) ω) ∂popSourceLaw = ∫⁻ y, g y ∂μ (s, t) := by
        rw [hμdef]
        exact (lintegral_map hg (hm _)).symm
    _ = ∫⁻ w, ∫⁻ y, g y ∂K w ∂expMeasure Λ := by
        rw [hμK, Measure.lintegral_bind hK.aemeasurable hg.aemeasurable]
    _ = _ := by
        refine lintegral_congr fun w => ?_
        simp only [hKdef]
        split_ifs
        · rw [lintegral_smul_measure, lintegral_add_measure, lintegral_smul_measure,
            lintegral_list_sum_measure, smul_eq_mul, smul_eq_mul, ENNReal.div_eq_inv_mul]
          congr 2
          · congr 1
            refine List.map_congr_left fun p _ => ?_
            rw [lintegral_smul_measure, smul_eq_mul, hμdef]
            simp only
            rw [lintegral_map hg (hm _)]
          · rw [hμdef]
            simp only
            rw [lintegral_map hg (hm _)]
        · rw [lintegral_dirac' _ hg]

/-! ### The killing of the atoms -/

/-- A merge height capped at the top `T` of the population. -/
def capTop : WithTop ℝ → ℝ → ℝ
  | none, T => T
  | some h, T => min h T

theorem capTop_top (T : ℝ) : capTop ⊤ T = T := rfl

theorem capTop_coe (h T : ℝ) : capTop (h : WithTop ℝ) T = min h T := rfl

/-- **The SU lengths of the atoms apart from their partners** in the configuration `b`, from the
height `t` to their merge heights in the view `v`, capped at the top `T`, at the rate `ρ'`. -/
def killSum (A : Finset (Fin 4)) (ρ' : ℝ → ℝ) (b : Cfg) (t T : ℝ) (v : PairView X) : ℝ :=
  ∑ a ∈ A.filter (fun a => b a ≠ b (partner a)),
    ∫ h in t..max t (capTop (atomMerge sp v a) T), ρ' h

/-- **The killed functional** of the view `v` leaving a population: the factor of the SU lengths of
the atoms apart in `b` from the height `t`, times `f` of the configuration of `v`. -/
def killG (A : Finset (Fin 4)) (ρ' : ℝ → ℝ) (lam T : ℝ) (f : Cfg → ℝ) (b : Cfg) (t : ℝ)
    (v : PairView X) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(lam * killSum sp A ρ' b t T v)) * f (viewCfg sp v))

variable {sp}

/-- **The killing over a first step**: when the atoms apart in `b` and together in `b₁` merge at
`t₁`, the atoms apart in `b₁` merge at `t₁` or later, and the atoms together in `b` stay together,
the lengths from `t` are those up to `t₁`, then those of `b₁` from `t₁`. -/
theorem killSum_shift {A : Finset (Fin 4)} {ρ' : ℝ → ℝ}
    (hρ' : ∀ a b, IntervalIntegrable ρ' volume a b) {b b₁ : Cfg} {t t₁ T : ℝ} (htt : t ≤ t₁)
    (ht₁ : t₁ ≤ T) {v : PairView X}
    (hi : ∀ a ∈ A, b a ≠ b (partner a) → b₁ a = b₁ (partner a) → atomMerge sp v a = t₁)
    (hii : ∀ a ∈ A, b₁ a ≠ b₁ (partner a) →
      atomMerge sp v a = ⊤ ∨ ∃ h : ℝ, atomMerge sp v a = h ∧ t₁ ≤ h)
    (hiii : ∀ a ∈ A, b a = b (partner a) → b₁ a = b₁ (partner a)) :
    killSum sp A ρ' b t T v =
      (A.filter fun a => b a ≠ b (partner a)).card * (∫ h in t..t₁, ρ' h) +
        killSum sp A ρ' b₁ t₁ T v := by
  unfold killSum
  -- the atoms apart in `b₁` are apart in `b`
  have hsub : A.filter (fun a => b₁ a ≠ b₁ (partner a)) ⊆
      A.filter (fun a => b a ≠ b (partner a)) := by
    intro a ha
    simp only [mem_filter] at ha ⊢
    exact ⟨ha.1, fun h => ha.2 (hiii a ha.1 h)⟩
  rw [← Finset.sum_sdiff hsub]
  have hcard := Finset.card_sdiff_add_card_eq_card hsub
  have h1 : ∀ a ∈ A.filter (fun a => b a ≠ b (partner a)) \
      A.filter (fun a => b₁ a ≠ b₁ (partner a)),
      ∫ h in t..max t (capTop (atomMerge sp v a) T), ρ' h = ∫ h in t..t₁, ρ' h := by
    intro a ha
    simp only [mem_sdiff, mem_filter, not_and, not_not] at ha
    rw [hi a ha.1.1 ha.1.2 (ha.2 ha.1.1), capTop_coe, min_eq_left ht₁, max_eq_right htt]
  have h2 : ∀ a ∈ A.filter (fun a => b₁ a ≠ b₁ (partner a)),
      ∫ h in t..max t (capTop (atomMerge sp v a) T), ρ' h =
        (∫ h in t..t₁, ρ' h) + ∫ h in t₁..max t₁ (capTop (atomMerge sp v a) T), ρ' h := by
    intro a ha
    simp only [mem_filter] at ha
    have hc : t₁ ≤ capTop (atomMerge sp v a) T := by
      rcases hii a ha.1 ha.2 with h | ⟨h, hh, hle⟩
      · rw [h, capTop_top]; exact ht₁
      · rw [hh, capTop_coe]; exact le_min hle ht₁
    rw [max_eq_right (htt.trans hc), max_eq_right hc]
    exact (intervalIntegral.integral_add_adjacent_intervals (hρ' _ _) (hρ' _ _)).symm
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [← hcard]
  push_cast
  ring

/-- **The killing when nothing happens before the top**: the atoms apart in `b` are apart in `v`. -/
private theorem killSum_stay {A : Finset (Fin 4)} {ρ' : ℝ → ℝ} {b : Cfg} {t T : ℝ} (ht : t ≤ T)
    {v : PairView X} (h : ∀ a ∈ A, b a ≠ b (partner a) → atomMerge sp v a = ⊤) :
    killSum sp A ρ' b t T v =
      (A.filter fun a => b a ≠ b (partner a)).card * ∫ h in t..T, ρ' h := by
  unfold killSum
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun a ha => ?_
  simp only [mem_filter] at ha
  rw [h a ha.1 ha.2, capTop_top, max_eq_right ht]

/-! ### Measurability of the killed functional -/

/-- The discrete part of a view: the taxa sets and clusters of its forests, and its links. -/
def viewDisc (o : PairView X) :
    (Finset (Finset X) × Finset (Finset X)) × (Finset (Finset X) × Finset (Finset X)) ×
      Finset (Finset X × Finset X) :=
  (o.1.1, o.2.1.1, o.2.2)

private theorem measurable_viewDisc : Measurable (viewDisc (X := X)) :=
  (measurable_fst.comp measurable_fst).prodMk
    ((measurable_fst.comp (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd))

/-- The view with the discrete part `d` and the heights of `o`. -/
def viewWith (d : (Finset (Finset X) × Finset (Finset X)) × (Finset (Finset X) ×
    Finset (Finset X)) × Finset (Finset X × Finset X)) (o : PairView X) : PairView X :=
  ((d.1, o.1.2), (d.2.1, o.2.1.2), d.2.2)

private theorem viewWith_viewDisc (o : PairView X) : viewWith (viewDisc o) o = o := rfl

private theorem measurable_capTop_atomMerge (d : (Finset (Finset X) × Finset (Finset X)) ×
    (Finset (Finset X) × Finset (Finset X)) × Finset (Finset X × Finset X)) (a : Fin 4)
    (T : ℝ) : Measurable fun o : PairView X => capTop (atomMerge sp (viewWith d o) a) T := by
  unfold atomMerge viewForest mergeHt
  rcases atomSite_eq_or a with h | h
  · simp only [h, ite_true, viewWith]
    by_cases hT : TogetherF (d.1, (0 : Finset X → ℝ)) (sp a) (sp (partner a))
    · have hT' : ∀ o : PairView X, TogetherF (d.1, o.1.2) (sp a) (sp (partner a)) := fun o => hT
      have hm : ∀ o : PairView X, mrcaClus (d.1, o.1.2) {sp a, sp (partner a)} =
          mrcaClus (d.1, (0 : Finset X → ℝ)) {sp a, sp (partner a)} := fun o => rfl
      simp only [hT', ite_true, capTop_coe, hm]
      exact ((measurable_pi_apply _).comp (measurable_snd.comp measurable_fst)).min
        measurable_const
    · have hT' : ∀ o : PairView X, ¬ TogetherF (d.1, o.1.2) (sp a) (sp (partner a)) :=
        fun o => hT
      simp only [hT', ite_false, capTop_top]
      exact measurable_const
  · simp only [h, show (1 : Fin 2) ≠ 0 by decide, ite_false, viewWith]
    by_cases hT : TogetherF (d.2.1, (0 : Finset X → ℝ)) (sp a) (sp (partner a))
    · have hT' : ∀ o : PairView X, TogetherF (d.2.1, o.2.1.2) (sp a) (sp (partner a)) :=
        fun o => hT
      have hm : ∀ o : PairView X, mrcaClus (d.2.1, o.2.1.2) {sp a, sp (partner a)} =
          mrcaClus (d.2.1, (0 : Finset X → ℝ)) {sp a, sp (partner a)} := fun o => rfl
      simp only [hT', ite_true, capTop_coe, hm]
      exact ((measurable_pi_apply _).comp
        (measurable_snd.comp (measurable_fst.comp measurable_snd))).min measurable_const
    · have hT' : ∀ o : PairView X, ¬ TogetherF (d.2.1, o.2.1.2) (sp a) (sp (partner a)) :=
        fun o => hT
      simp only [hT', ite_false, capTop_top]
      exact measurable_const

/-- **The killed functional is measurable in the view.** -/
theorem measurable_killG (A : Finset (Fin 4)) {ρ' : ℝ → ℝ}
    (hρ' : ∀ a b, IntervalIntegrable ρ' volume a b) (lam T : ℝ) (f : Cfg → ℝ) (b : Cfg)
    (t : ℝ) : Measurable (killG sp A ρ' lam T f b t) := by
  have hprim : Continuous fun u => ∫ h in t..u, ρ' h :=
    intervalIntegral.continuous_primitive hρ' t
  refine measurable_of_countable_fibers (N := viewDisc)
    (g := fun d o => killG sp A ρ' lam T f b t (viewWith d o))
    (fun d => measurable_viewDisc (measurableSet_singleton d)) fun d => ?_
  have hc : (fun o : PairView X => f (viewCfg sp (viewWith d o))) =
      fun _ => f (viewCfg sp (viewWith d (((∅, ∅), 0), ((∅, ∅), 0), ∅))) := rfl
  unfold killG killSum
  have hcm : Measurable fun o : PairView X => f (viewCfg sp (viewWith d o)) := by
    rw [hc]
    exact measurable_const
  refine ENNReal.measurable_ofReal.comp (Measurable.mul ?_ hcm)
  refine Real.measurable_exp.comp (Measurable.neg (Measurable.const_mul ?_ _))
  refine Finset.measurable_sum _ fun a _ => ?_
  exact hprim.measurable.comp (measurable_const.max (measurable_capTop_atomMerge (sp := sp) d a T))

/-! ### The killed functional of a population -/

variable (sp) in
/-- **The killed functional of a population** of top `T`, from the state `st.1` at the height
`st.2`: the expected factor of the SU lengths of its atoms apart, at the rate `ρ'`, until the top,
times `f` of the configuration leaving it. -/
def hudsonKill (R lam T : ℝ) (A : Finset (Fin 4)) (ρ' : ℝ → ℝ) (f : Cfg → ℝ)
    (st : State X 2 × ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, killG sp A ρ' lam T f (st.1.cfg sp) st.2
    (pairView 0 1 (outPopD (fun _ => R) T st ω)) ∂popSourceLaw

/-- **The killing from a later state**: if the atoms together in `s` stay together in `s₁`, and the
atoms that `s₁` brings together merge at `t₁`, the killed functional from `s₁` at `t₁` with the
configuration of `s` from `t` is the factor of the lengths of the atoms apart in `s` between `t`
and `t₁`, times the killed functional from `s₁` at `t₁`. -/
theorem lintegral_killG_shift {R : ℝ} (hR : 0 ≤ R) {A : Finset (Fin 4)} {ρ' : ℝ → ℝ}
    (hρ' : ∀ a b, IntervalIntegrable ρ' volume a b) {lam T : ℝ} {f : Cfg → ℝ}
    {s s₁ : State X 2} (hs : s.Valid) (hs₁ : s₁.Valid) {t t₁ : ℝ}
    (htt : t ≤ t₁) (ht₁ : t₁ ≤ T)
    (hpersist : ∀ a, TogetherF (forestObs (s.forest (atomSite a))) (sp a) (sp (partner a)) →
      TogetherF (forestObs (s₁.forest (atomSite a))) (sp a) (sp (partner a)))
    (hnew : ∀ a, ¬ TogetherF (forestObs (s.forest (atomSite a))) (sp a) (sp (partner a)) →
      TogetherF (forestObs (s₁.forest (atomSite a))) (sp a) (sp (partner a)) →
      mergeHt (forestObs (s₁.forest (atomSite a))) (sp a) (sp (partner a)) = t₁) :
    ∫⁻ ω, killG sp A ρ' lam T f (s.cfg sp) t
        (pairView 0 1 (outPopD (fun _ => R) T (s₁, t₁) ω)) ∂popSourceLaw =
      ENNReal.ofReal (Real.exp (-(lam *
        ((A.filter fun a => s.cfg sp a ≠ s.cfg sp (partner a)).card *
          ∫ h in t..t₁, ρ' h)))) * hudsonKill sp R lam T A ρ' f (s₁, t₁) := by
  rw [hudsonKill, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_goodSrc, ae_outPopD_eq (fun _ => hR) T (st := (s₁, t₁)) hs₁] with ω hω hD
  rw [hD]
  set v := pairView 0 1 (outPop (fun _ => R) T (s₁, t₁) ω)
  have hmerge := fun a => outPop_mergeHt (r := fun _ => R) (top := (T : WithTop ℝ)) hs₁ t₁ hω
    (atomSite a) (sp a) (sp (partner a))
  have hav : ∀ a, atomMerge sp v a = mergeHt (forestObs
      ((outPop (fun _ => R) T (s₁, t₁) ω).forest (atomSite a))) (sp a) (sp (partner a)) :=
    fun a => by rw [atomMerge, viewForest_pairView]
  have hshift := killSum_shift (sp := sp) (A := A) hρ' (b := s.cfg sp) (b₁ := s₁.cfg sp)
    (v := v) htt ht₁ (fun a _ h1 h2 => by
      rw [Ne, State.cfg_partner_iff hs] at h1
      rw [State.cfg_partner_iff hs₁] at h2
      rw [hav, (hmerge a).1 h2, hnew a h1 h2])
    (fun a _ h => by
      rw [Ne, State.cfg_partner_iff hs₁] at h
      rw [hav]
      exact (hmerge a).2 h)
    (fun a _ h => by
      rw [State.cfg_partner_iff hs] at h
      rw [State.cfg_partner_iff hs₁]
      exact hpersist a h)
  unfold killG
  rw [hshift, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  rw [← mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- The merge heights after an event: the atoms together stay together, and the atoms that the
event brings together merge at its height. -/
theorem State.persist_new {s : State X 2} (hs : s.Valid) {e : Event} (he : s.IsEvent e)
    (t : ℝ) (a : Fin 4) :
    (TogetherF (forestObs (s.forest (atomSite a))) (sp a) (sp (partner a)) →
      TogetherF (forestObs (((s.apply e t).settle).forest (atomSite a))) (sp a)
        (sp (partner a))) ∧
    (¬ TogetherF (forestObs (s.forest (atomSite a))) (sp a) (sp (partner a)) →
      TogetherF (forestObs (((s.apply e t).settle).forest (atomSite a))) (sp a)
        (sp (partner a)) →
      mergeHt (forestObs (((s.apply e t).settle).forest (atomSite a))) (sp a) (sp (partner a)) =
        t) := by
  have hm := State.mergeHt_apply_settle hs he t (atomSite a) (sp a) (sp (partner a))
  constructor
  · intro hT
    rw [ite_eq_left hT] at hm
    by_contra hn
    rw [(mergeHt_eq_top_iff _ _ _).2 hn] at hm
    exact (mergeHt_eq_top_iff _ _ _).1 hm.symm hT
  · intro hT hT'
    rw [hm, ite_eq_right hT, ite_eq_left hT']

/-- **The first step of the killed functional of a population** against a clock `Λ` at least the
total rate: the killing runs at `k ρ'` until the first tick, `k` the number of atoms apart. -/
theorem hudsonKill_firstStep [Nonempty X] {R : ℝ} (hR : 0 ≤ R) {A : Finset (Fin 4)}
    {ρ' : ℝ → ℝ} (hρ' : ∀ a b, IntervalIntegrable ρ' volume a b) (lam T : ℝ) (f : Cfg → ℝ)
    {s : State X 2} (hs : s.Valid) {Λ : ℝ} (hΛ : 0 < Λ)
    (hsΛ : rate (fun _ => R) s ≤ Λ) {t : ℝ} (ht : t ≤ T) :
    hudsonKill sp R lam T A ρ' f (s, t) = ∫⁻ w, (if ((t + w : ℝ) : WithTop ℝ) < (T : WithTop ℝ)
      then ENNReal.ofReal (Real.exp (-(lam *
          ((A.filter fun a => s.cfg sp a ≠ s.cfg sp (partner a)).card *
            ∫ h in t..t + w, ρ' h)))) *
        ((((events (fun _ => R) s).map fun p => ENNReal.ofReal p.2 *
            hudsonKill sp R lam T A ρ' f ((s.apply p.1 (t + w)).settle, t + w)).sum +
          ENNReal.ofReal (Λ - rate (fun _ => R) s) * hudsonKill sp R lam T A ρ' f (s, t + w)) /
            ENNReal.ofReal Λ)
      else ENNReal.ofReal (Real.exp (-(lam *
          ((A.filter fun a => s.cfg sp a ≠ s.cfg sp (partner a)).card * ∫ h in t..T, ρ' h))) *
        f (s.cfg sp))) ∂expMeasure Λ := by
  set k := (A.filter fun a => s.cfg sp a ≠ s.cfg sp (partner a)).card
  conv_lhs => unfold hudsonKill
  rw [popSourceLaw_firstStep_lintegral (fun _ => hR) (T : WithTop ℝ)
    (fun st ω => pairView 0 1 (outPopD (fun _ => R) T st ω)) (pairView 0 1 s)
    (fun t' st' ω h => by simp only [outPopD_of_step h])
    (fun t' ω h => by simp only [outPopD_of_none h])
    (fun Ω _ S W hS hW => hS.measurable_pairView_outPopD _ T hW 0 1) hΛ hsΛ
    (measurable_killG (sp := sp) A hρ' lam T f (s.cfg sp) t) t]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_nonneg_expMeasure Λ] with w hw
  by_cases hlt : ((t + w : ℝ) : WithTop ℝ) < (T : WithTop ℝ)
  · rw [ite_eq_left hlt, ite_eq_left hlt]
    have htw : t ≤ t + w := le_add_of_nonneg_right hw
    have htT : t + w ≤ T := (WithTop.coe_lt_coe.1 hlt).le
    set E := ENNReal.ofReal (Real.exp (-(lam * (k * ∫ h in t..t + w, ρ' h))))
    have hev : ∀ p ∈ events (fun _ => R) s,
        ∫⁻ ω, killG sp A ρ' lam T f (s.cfg sp) t (pairView 0 1 (outPopD (fun _ => R) T
          ((s.apply p.1 (t + w)).settle, t + w) ω)) ∂popSourceLaw =
        E * hudsonKill sp R lam T A ρ' f ((s.apply p.1 (t + w)).settle, t + w) := by
      intro p hp
      have he : s.IsEvent p.1 := isEvent_of_mem_events (List.mem_map_of_mem hp)
      exact lintegral_killG_shift (sp := sp) hR hρ' hs (hs.apply_settle he _) htw htT
        (fun a => (State.persist_new (sp := sp) hs he (t + w) a).1)
        (fun a => (State.persist_new (sp := sp) hs he (t + w) a).2)
    have hstay : ∫⁻ ω, killG sp A ρ' lam T f (s.cfg sp) t (pairView 0 1 (outPopD (fun _ => R) T
        (s, t + w) ω)) ∂popSourceLaw = E * hudsonKill sp R lam T A ρ' f (s, t + w) :=
      lintegral_killG_shift (sp := sp) hR hρ' hs hs htw htT (fun _ h => h)
        (fun _ h h' => absurd h' h)
    rw [List.map_congr_left fun p hp => by rw [hev p hp], hstay]
    have hc : ∀ p : Event × ℝ, ENNReal.ofReal p.2 *
        (E * hudsonKill sp R lam T A ρ' f ((s.apply p.1 (t + w)).settle, t + w)) =
        E * (ENNReal.ofReal p.2 *
          hudsonKill sp R lam T A ρ' f ((s.apply p.1 (t + w)).settle, t + w)) := fun p => by
      ring
    rw [List.map_congr_left fun p _ => hc p, List.sum_map_mul_left,
      mul_left_comm (ENNReal.ofReal (Λ - rate (fun _ => R) s)) E, ← mul_add,
      mul_div_assoc]
  · rw [ite_eq_right hlt, ite_eq_right hlt]
    unfold killG
    rw [viewCfg_pairView, killSum_stay ht fun a _ h => by
      rw [atomMerge, viewForest_pairView, mergeHt_eq_top_iff]
      rw [Ne, State.cfg_partner_iff hs] at h
      exact h]

/-- The killed lengths are measurable in the view. -/
theorem measurable_killSum (A : Finset (Fin 4)) {ρ' : ℝ → ℝ}
    (hρ' : ∀ a b, IntervalIntegrable ρ' volume a b) (b : Cfg) (t T : ℝ) :
    Measurable (killSum sp A ρ' b t T) := by
  have hprim : Continuous fun u => ∫ h in t..u, ρ' h :=
    intervalIntegral.continuous_primitive hρ' t
  refine measurable_of_countable_fibers (N := viewDisc)
    (g := fun d o => killSum sp A ρ' b t T (viewWith d o))
    (fun d => measurable_viewDisc (measurableSet_singleton d)) fun d => ?_
  unfold killSum
  refine Finset.measurable_sum _ fun a _ => ?_
  exact hprim.measurable.comp (measurable_const.max (measurable_capTop_atomMerge (sp := sp) d a T))

/-- The configuration of a view is measurable. -/
theorem measurable_viewCfg : Measurable (viewCfg (X := X) sp) := by
  refine measurable_of_countable_fibers (N := viewDisc)
    (g := fun d o => viewCfg sp (viewWith d o))
    (fun d => measurable_viewDisc (measurableSet_singleton d)) fun d => ?_
  have hc : (fun o : PairView X => viewCfg sp (viewWith d o)) =
      fun _ => viewCfg sp (viewWith d (((∅, ∅), 0), ((∅, ∅), 0), ∅)) := rfl
  rw [hc]
  exact measurable_const

end Caster.Hudson
