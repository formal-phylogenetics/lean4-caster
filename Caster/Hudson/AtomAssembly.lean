module

public import Caster.Hudson.AtomDecomp
public import Caster.Hudson.AtomLocal

/-!
# Peeling the populations of the quartet

The populations of the species tree holding two species of the quartet or more are the paths
above the nodes of the quartet (`qpath`) and the root. Their killed functional is peeled from the
root down (`rootChainPeel`, `qpathPeel`), each path being the transfer of a population of the
quartet tree (`fk_qpath`, `fk_rootFun`).
-/

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

open Finset MeasureTheory ProbabilityTheory Phylogenetics Wastral
open Caster.Hudson.PairUnit
open scoped ENNReal

namespace Caster.Hudson

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### The atoms of an arrangement -/

private theorem atomOf_arrIdx : ∀ x y z w : Fin 4, IsArrangement x y z w →
    ∀ a, atomOf x y z w (arrIdx x y z w a) = a := by
  unfold IsArrangement arrIdx atomOf
  decide +kernel

/-- The atoms of the species `Q` of the quartet, as in `pairValue`. -/
theorem image_atomOf {x y z w : Fin 4} (harr : IsArrangement x y z w) (Q : Finset (Fin 4)) :
    Q.image (atomOf x y z w) = univ.filter fun a => arrIdx x y z w a ∈ Q := by
  have hinv := atomOf_arrIdx x y z w harr
  have hbij := arrIdx_bijective harr
  ext a
  simp only [mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨a', rfl⟩ := hbij.2 s
    rwa [hinv]
  · intro h
    exact ⟨_, h, hinv a⟩

private theorem atomsIn_qpath (σ : SpeciesTree X) {e : Fin 4 ↪ X} {x y z w : Fin 4}
    {Q : Finset (Fin 4)} {D : Finset X} (hD : D ∈ qpath σ e Q) :
    atomsIn (arrSp e x y z w) D = univ.filter fun a => arrIdx x y z w a ∈ Q := by
  rw [qpath, mem_filter] at hD
  ext a
  simp only [atomsIn, mem_filter, mem_univ, true_and, arrSp_mem_iff, hD.2.1]

private theorem card_image_atomOf {x y z w : Fin 4} (harr : IsArrangement x y z w) :
    (({0, 1} : Finset (Fin 4)).image (atomOf x y z w)).card = 2 := by
  have hinj : Function.Injective (atomOf x y z w) := by
    intro s t h
    have hbij := arrIdx_bijective harr
    obtain ⟨a, rfl⟩ := hbij.2 s
    obtain ⟨b, rfl⟩ := hbij.2 t
    rw [atomOf_arrIdx x y z w harr, atomOf_arrIdx x y z w harr] at h
    rw [h]
  rw [card_image_of_injective _ hinj]
  rfl

private theorem image_atomOf_compl {x y z w : Fin 4} (harr : IsArrangement x y z w) :
    ({2, 3} : Finset (Fin 4)).image (atomOf x y z w) =
      univ \ ({0, 1} : Finset (Fin 4)).image (atomOf x y z w) := by
  rw [image_atomOf harr, image_atomOf harr]
  ext a
  simp only [mem_filter, mem_univ, true_and, mem_sdiff]
  generalize arrIdx x y z w a = s
  revert s
  decide

/-! ### The heights of the nodes -/

private theorem map_pair_fin4 (e : Fin 4 ↪ X) (i j : Fin 4) :
    (({i, j} : Finset (Fin 4)).map e) = {e i, e j} := by simp

private theorem map_univ_fin4 (e : Fin 4 ↪ X) :
    ((univ : Finset (Fin 4)).map e) = {e 0, e 1, e 2, e 3} := by
  ext v
  simp only [mem_map, mem_univ, true_and, mem_insert, mem_singleton]
  constructor
  · rintro ⟨s, rfl⟩
    fin_cases s <;> simp
  · rintro (rfl | rfl | rfl | rfl) <;> exact ⟨_, rfl⟩

private theorem speciesHeight_cherry (σ : SpeciesTree X) (e : Fin 4 ↪ X) :
    speciesHeight σ (({0, 1} : Finset (Fin 4)).map e) = cherryHeight σ e := by
  rw [map_pair_fin4]
  rfl

private theorem speciesHeight_second (σ : SpeciesTree X) (e : Fin 4 ↪ X) (T : PairTree) :
    speciesHeight σ ((secondSet T.balanced).map e) = secondHeight σ e T := by
  unfold secondSet secondHeight
  cases T.balanced <;> simp

private theorem speciesHeight_quartetRoot (σ : SpeciesTree X) (e : Fin 4 ↪ X) :
    speciesHeight σ ((univ : Finset (Fin 4)).map e) = quartetRootHeight σ e := by
  rw [map_univ_fin4]
  rfl

/-! ### The transfers along the paths -/

variable {σ : SpeciesTree X} {ρ : MSCRateField X} {e : Fin 4 ↪ X} {T : PairTree}

variable [Nonempty X] (sp : Fin 4 → X)

/-- **The transfer of a population along a path of the quartet**: on a population holding the
species `Q` of the quartet, below the next node `Q'`, whose rate along the lineage of `e q` is
that of the segments `ss` from the node of `Q`, the killed functional is the transfer of the
chain. -/
private theorem fk_qpath (hρ0 : ∀ D h, 0 ≤ ρ D h) (hρi : ∀ D a b, IntervalIntegrable (ρ D) volume a b)
    {R : ℝ} (hR : 0 ≤ R) {lam : ℝ} (hlam : 0 ≤ lam) {Λ : ℝ} (hΛ : 6 + 2 * R ≤ Λ)
    (hΛs : ∀ s : State X 2, s.Valid → rate (fun _ => R) s ≤ Λ) {Q Q' : Finset (Fin 4)}
    (hQ : Q.Nonempty) (hQQ' : Q ⊆ Q') (hQ' : ¬ Q' ⊆ Q) {q : Fin 4} (hq : q ∈ Q)
    {ss : List Seg} (hss : SegsValid ss)
    (hlen : speciesHeight σ (Q.map e) + segLength ss = speciesHeight σ (Q'.map e))
    (hrate : ∀ h, speciesHeight σ (Q.map e) ≤ h → h < speciesHeight σ (Q'.map e) →
      ρ (mscBranchAt σ {e q} h) h = segRateD 0 ss (h - speciesHeight σ (Q.map e)))
    {A : Finset (Fin 4)} (hA : ∀ D ∈ qpath σ e Q, atomsIn sp D = A) {ζ : Type*}
    {F : ζ → Cfg → ℝ} (hF : ∀ z b, 0 ≤ F z b ∧ F z b ≤ 1) :
    ∀ D ∈ qpath σ e Q, ∀ (z : ζ) (s : State X 2), s.Valid → s.Covers D →
      hudsonKill sp R lam (speciesHeight σ D + σ.length D) (atomsIn sp D) (ρ D)
        (fun c => remOp A lam R ss (speciesHeight σ D + σ.length D -
          speciesHeight σ (Q.map e)) (F z) c) (s, speciesHeight σ D) =
        ENNReal.ofReal (remOp A lam R ss (speciesHeight σ D - speciesHeight σ (Q.map e)) (F z)
          (s.cfg sp)) := by
  intro D hD z s hs hcov
  have hD' := mem_filter.1 hD
  obtain ⟨hDu, hbot, htop⟩ := heights_between (σ := σ) hQ hQQ' hD'.1 hD'.2.1.symm.subset
    (by rw [hD'.2.1]; exact hQ')
  have hqD : e q ∈ D := mem_quartetIn.1 (hD'.2.1 ▸ hq)
  refine fk_remOp sp σ hρ0 hρi hR hlam hΛ hΛs hD'.1 hDu hss hbot (by linarith) ?_ (hA D hD)
    (hF z) hs hcov
  intro h h1 h2
  rw [← hrate h (hbot.trans h1) (h2.trans_le htop),
    mscBranchAt_eq_of_mem σ hD'.1 hqD h1 fun _ => h2]

/-- **The transfer of a population of the root of the quartet below the root**. -/
private theorem fk_qpathR (hfit : QuartetFit σ ρ e T) (hρ0 : ∀ D h, 0 ≤ ρ D h)
    (hρi : ∀ D a b, IntervalIntegrable (ρ D) volume a b) {x y z w : Fin 4} {R : ℝ}
    (hR : 0 ≤ R) {lam : ℝ} (hlam : 0 ≤ lam) {Λ : ℝ} (hΛ : 6 + 2 * R ≤ Λ)
    (hΛs : ∀ s : State X 2, s.Valid → rate (fun _ => R) s ≤ Λ) :
    ∀ D ∈ qpath σ e univ, ∀ (u : Unit) (s : State X 2), s.Valid → s.Covers D →
      hudsonKill (arrSp e x y z w) R lam (speciesHeight σ D + σ.length D)
        (atomsIn (arrSp e x y z w) D) (ρ D)
        (fun c => (fun (_ : Unit) c t => rootFun T lam R c (t - quartetRootHeight σ e)) u c
          (speciesHeight σ D + σ.length D)) (s, speciesHeight σ D) =
        ENNReal.ofReal ((fun (_ : Unit) c t => rootFun T lam R c (t - quartetRootHeight σ e)) u
          (s.cfg (arrSp e x y z w)) (speciesHeight σ D)) := by
  intro D hD u s hs hcov
  have hD' := mem_filter.1 hD
  have hbot : quartetRootHeight σ e ≤ speciesHeight σ D := by
    rw [← speciesHeight_quartetRoot]
    exact speciesHeight_mono σ (map_subset_iff.2 (by rw [hD'.2.1]))
  have hA : atomsIn (arrSp e x y z w) D = univ := by
    rw [atomsIn_qpath σ hD]
    exact filter_true_of_mem fun _ _ => mem_univ _
  have h0D : e 0 ∈ D := mem_quartetIn.1 (hD'.2.1 ▸ mem_univ 0)
  refine fk_rootFun (arrSp e x y z w) σ hρ0 hρi hR hlam hΛ hΛs hfit.valid hD'.1 hD'.2.2 hA
    hbot (fun h h1 h2 => ?_) hs hcov
  rw [← hfit.rateRoot h (hbot.trans h1), mscBranchAt_eq_of_mem σ hD'.1 h0D h1 fun _ => h2]

/-! ### The paths of the quartet -/

/-- **The top of a path**: the child `K` of a cluster `M` above the path holding its node is on the
path, and holds every population of the path. -/
private theorem exists_qtop {Q : Finset (Fin 4)} (hQ : Q.Nonempty) {M : Finset X}
    (hNM : qnode σ e Q ⊂ M) (hpathM : ∀ D ∈ qpath σ e Q, D ⊂ M)
    (hK : ∀ K ∈ σ.clusters, qnode σ e Q ⊆ K → K ⊂ M → quartetIn e K = Q) :
    ∃ K ∈ childClusters σ.clusters M, K ∈ qpath σ e Q ∧ ∀ D ∈ qpath σ e Q, D ⊆ K := by
  have hN := qnode_mem (σ := σ) (e := e) hQ
  obtain ⟨y, hy⟩ := σ.nonempty_of_mem _ hN
  have h2 : 2 ≤ M.card := by
    have := card_lt_card hNM
    have := card_pos.2 ⟨y, hy⟩
    omega
  obtain ⟨K, hKc, hyK⟩ := σ.isHierarchy.exists_mem_childClusters h2 (hNM.subset hy)
  have hKc' := mem_childClusters.1 hKc
  have hNK : qnode σ e Q ⊆ K := by
    rcases σ.laminar _ hN K hKc'.1 with h | h | h
    · exact h
    · by_cases eK : K = qnode σ e Q
      · exact eK ▸ subset_rfl
      · exact absurd hNM (hKc'.2.2 _ hN (ssubset_of_subset_of_ne h eK))
    · exact absurd hyK (disjoint_left.1 h hy)
  have hKu : K ≠ univ := fun h => not_subset_of_ssubset hKc'.2.1 (h ▸ subset_univ M)
  refine ⟨K, hKc, mem_filter.2 ⟨hKc'.1, hK K hKc'.1 hNK hKc'.2.1, hKu⟩, fun D hD => ?_⟩
  have hDN := qnode_subset_of_mem_qpath hD
  have hDc := (mem_filter.1 hD).1
  rcases σ.laminar D hDc K hKc'.1 with h | h | h
  · exact h
  · by_cases eK : D = K
    · exact eK ▸ subset_rfl
    · exact absurd (hpathM D hD) (hKc'.2.2 D hDc (ssubset_of_subset_of_ne h (Ne.symm eK)))
  · exact absurd (hNK hy) (disjoint_left.1 h (hDN hy))

/-- A population of a path lies below the next node. -/
private theorem qpath_ssubset_qnode {Q Q' : Finset (Fin 4)} (hQ : Q.Nonempty) (hQQ' : Q ⊆ Q')
    (hQ' : ¬ Q' ⊆ Q) {D : Finset X} (hD : D ∈ qpath σ e Q) : D ⊂ qnode σ e Q' := by
  have hD' := mem_filter.1 hD
  have hL := qnode_mem (σ := σ) (e := e) (hQ.mono hQQ')
  obtain ⟨q, hq⟩ := hQ
  have hqD : e q ∈ D := mem_quartetIn.1 (hD'.2.1 ▸ hq)
  have hqL : e q ∈ qnode σ e Q' := mem_quartetIn.1 (subset_quartetIn_qnode Q' (hQQ' hq))
  rcases σ.laminar D hD'.1 _ hL with h | h | h
  · refine ssubset_of_subset_of_ne h fun e' => hQ' ?_
    rw [← hD'.2.1, e']
    exact subset_quartetIn_qnode Q'
  · exact absurd ((subset_quartetIn_qnode Q').trans (quartetIn_mono h)) (hD'.2.1 ▸ hQ')
  · exact absurd hqL (disjoint_left.1 h hqD)

variable {x y z w : Fin 4}

/-- The atoms of a population holding at most the species `Q'` of the quartet and none of `Q`:
alone in it when `Q' \ Q` is one species. -/
private theorem alone_of_quartetIn (harr : IsArrangement x y z w) {B : Finset X} {a : Fin 4}
    (hB : quartetIn e B ⊆ {arrIdx x y z w a}) :
    ∀ a', arrSp e x y z w a' ∈ B → a' = a := fun _ ha' =>
  (arrIdx_bijective harr).1 (mem_singleton.1 (hB (arrSp_mem_iff.1 ha')))

/-- **Peeling a path of the quartet** from its top `K` down to its node. -/
private theorem qpathPeel (hρi : ∀ D a b, IntervalIntegrable (ρ D) volume a b) {R : ℝ} (hR : 0 ≤ R)
    (lam : ℝ) {Q : Finset (Fin 4)} (hQ : Q.Nonempty) (hNQ : qnode σ e Q ∈ qpath σ e Q)
    {K : Finset X} (hK : K ∈ qpath σ e Q) (hKtop : ∀ D ∈ qpath σ e Q, D ⊆ K)
    {ζ : Type*} [MeasurableSpace ζ] {G : ζ → Cfg → ℝ → ℝ}
    (hGm : ∀ c t, Measurable fun v => G v c t)
    (hFK : ∀ D ∈ qpath σ e Q, ∀ (v : ζ) (s : State X 2), s.Valid → s.Covers D →
      hudsonKill (arrSp e x y z w) R lam (speciesHeight σ D + σ.length D)
        (atomsIn (arrSp e x y z w) D) (ρ D)
        (fun c => G v c (speciesHeight σ D + σ.length D)) (s, speciesHeight σ D) =
        ENNReal.ofReal (G v (s.cfg (arrSp e x y z w)) (speciesHeight σ D)))
    {P : (Finset X → ℕ → ℝ × ℝ) → ℝ≥0∞} (hP : Measurable P)
    (hPdep : ∀ D ∈ qpath σ e Q, ∀ η ω, P (Function.update η D ω) = P η)
    {Z : (Finset X → ℕ → ℝ × ℝ) → ζ} (hZ : Measurable Z)
    (hZdep : ∀ D ∈ qpath σ e Q, ∀ η ω, Z (Function.update η D ω) = Z η) :
    ∫⁻ η, P η * (∏ D ∈ qpath σ e Q, killFactor (arrSp e x y z w) σ ρ R lam D η) *
        ENNReal.ofReal (G (Z η)
          ((leavingState (k := 2) σ (fun _ => R) η K).cfg (arrSp e x y z w))
          (speciesHeight σ K + σ.length K)) ∂hudsonLaw X =
      ∫⁻ η, P η * ENNReal.ofReal (G (Z η)
        ((enteringState (k := 2) σ (fun _ => R) η (qnode σ e Q)).cfg (arrSp e x y z w))
        (speciesHeight σ (qnode σ e Q))) ∂hudsonLaw X := by
  have hstep : ∀ D ∈ qpath σ e Q, D ≠ qnode σ e Q → ∃ B ∈ qpath σ e Q,
      B ∈ childClusters σ.clusters D ∧ ∀ η,
        (enteringState (k := 2) σ (fun _ => R) η D).cfg (arrSp e x y z w) =
          (leavingState (k := 2) σ (fun _ => R) η B).cfg (arrSp e x y z w) := by
    intro D hD hDN
    obtain ⟨B, hB, hBc, -⟩ := qpath_step hQ hD hDN
    refine ⟨B, hB, hBc, fun η => cfg_entering_eq_leave _ σ R (mem_filter.1 hD).1 hBc
      (fun a ha haB => absurd ?_ haB) η⟩
    rw [arrSp_mem_iff, (mem_filter.1 hB).2.1, ← (mem_filter.1 hD).2.1]
    exact arrSp_mem_iff.1 ha
  have := pathPeel (arrSp e x y z w) σ hρi hR lam (path := qpath σ e Q)
    (fun D hD => ⟨(mem_filter.1 hD).1, (mem_filter.1 hD).2.2⟩) hNQ
    (fun D hD => qnode_subset_of_mem_qpath hD) hstep hGm hFK hP hPdep hZ hZdep _ rfl hK
  rwa [filter_true_of_mem hKtop] at this

/-! ### Independence and measurability of the killing factors of a path -/

theorem prod_killFactor_update {Q : Finset (Fin 4)} (R lam : ℝ) {D : Finset X}
    (hD : ¬ quartetIn e D ⊆ Q) (η : Finset X → ℕ → ℝ × ℝ) (ω : ℕ → ℝ × ℝ) :
    ∏ D' ∈ qpath σ e Q, killFactor (arrSp e x y z w) σ ρ R lam D' (Function.update η D ω) =
      ∏ D' ∈ qpath σ e Q, killFactor (arrSp e x y z w) σ ρ R lam D' η := by
  refine prod_congr rfl fun D' hD' => killFactor_update _ σ ρ R lam (mem_filter.1 hD').1
    (fun h => hD ?_) η ω
  rw [← (mem_filter.1 hD').2.1]
  exact quartetIn_mono h

theorem measurable_prod_killFactor (hρi : ∀ D a b, IntervalIntegrable (ρ D) volume a b)
    (Q : Finset (Fin 4)) (R lam : ℝ) :
    Measurable fun η => ∏ D ∈ qpath σ e Q, killFactor (arrSp e x y z w) σ ρ R lam D η :=
  Finset.measurable_prod _ fun D _ => measurable_killFactor _ σ hρi R lam D

/-! ### The configurations entering the nodes -/

/-- **An atom outside the child `K` of `D`** is alone in its child when `D` holds one species of
the quartet more than `K`. -/
private theorem alone_in_child (harr : IsArrangement x y z w) {D K : Finset X}
    (hK : K ∈ childClusters σ.clusters D) {t : Fin 4}
    (hDK : quartetIn e D ⊆ insert t (quartetIn e K)) :
    ∀ a, arrSp e x y z w a ∈ D → arrSp e x y z w a ∉ K →
      ∃ B ∈ childClusters σ.clusters D, arrSp e x y z w a ∈ B ∧
        ∀ a', arrSp e x y z w a' ∈ B → a' = a := by
  intro a haD haK
  have h2 : 2 ≤ D.card := by
    have h1 := card_lt_card (mem_childClusters.1 hK).2.1
    have h0 := card_pos.2 (σ.nonempty_of_mem K (mem_childClusters.1 hK).1)
    omega
  obtain ⟨B, hB, haB⟩ := σ.isHierarchy.exists_mem_childClusters h2 haD
  have hBK : B ≠ K := fun h => haK (h ▸ haB)
  have hdisj := σ.isHierarchy.disjoint_of_mem_childClusters hB hK hBK
  refine ⟨B, hB, haB, alone_of_quartetIn harr fun s hs => ?_⟩
  have hsD := quartetIn_mono (mem_childClusters.1 hB).2.1.subset hs
  rcases mem_insert.1 (hDK hsD) with h | h
  · have ha := arrSp_mem_iff.1 haB
    rcases mem_insert.1 (hDK (quartetIn_mono (mem_childClusters.1 hB).2.1.subset ha)) with h' | h'
    · rw [h, ← h']
      exact mem_singleton_self _
    · exact absurd (mem_quartetIn.1 h') (disjoint_left.1 hdisj (mem_quartetIn.1 ha))
  · exact absurd (mem_quartetIn.1 h) (disjoint_left.1 hdisj (mem_quartetIn.1 hs))

/-- **The node of two species**: its atoms enter it alone. -/
private theorem cfg_qnode_pair (harr : IsArrangement x y z w) (R : ℝ) {i j : Fin 4}
    (hij : i ≠ j) {K : Finset X} (hK : K ∈ σ.clusters) (hKQ : quartetIn e K = {i, j})
    (η : Finset X → ℕ → ℝ × ℝ) :
    (enteringState (k := 2) σ (fun _ => R) η (qnode σ e {i, j})).cfg (arrSp e x y z w) =
      Cfg.init := by
  have hN := qnode_mem (σ := σ) (e := e) (insert_nonempty i {j})
  have hNQ := quartetIn_qnode hK hKQ
  refine cfg_entering_eq_init _ σ R hN (fun a haN => ?_) η
  have h2 : 2 ≤ (qnode σ e {i, j}).card := by
    have : ({e i, e j} : Finset X) ⊆ qnode σ e {i, j} := by
      rw [← map_pair_fin4]
      exact subset_lca _ _
    have h := card_le_card this
    rw [card_pair (fun h' => hij (e.injective h'))] at h
    exact h
  obtain ⟨B, hB, haB⟩ := σ.isHierarchy.exists_mem_childClusters h2 haN
  refine ⟨B, hB, haB, alone_of_quartetIn harr fun s hs => ?_⟩
  have hBc := mem_childClusters.1 hB
  have hsub : quartetIn e B ⊆ {i, j} := hNQ ▸ quartetIn_mono hBc.2.1.subset
  have hne : quartetIn e B ≠ {i, j} := fun h => not_subset_of_ssubset hBc.2.1
    (qnode_subset hBc.1 h.symm.subset)
  have ha := arrSp_mem_iff.1 haB
  have : quartetIn e B = {arrIdx x y z w a} := by
    have hcard : (quartetIn e B).card ≤ 1 := by
      have h1 := card_lt_card (ssubset_of_subset_of_ne hsub hne)
      rw [card_pair hij] at h1
      omega
    obtain ⟨t, ht⟩ := card_le_one_iff_subset_singleton.1 hcard
    have hta : arrIdx x y z w a = t := mem_singleton.1 (ht ha)
    rw [hta]
    exact Subset.antisymm ht (singleton_subset_iff.2 (hta ▸ ha))
  rw [this] at hs
  exact hs

/-! ### The root of the quartet -/

/-- **Peeling the root of the quartet**: the root population of the species tree and the
populations holding the whole quartet below it are the root function of the chain from the
configuration entering the root of the quartet. -/
theorem rootChainPeel (hfit : QuartetFit σ ρ e T) (hρ0 : ∀ D h, 0 ≤ ρ D h)
    (hρi : ∀ D a b, IntervalIntegrable (ρ D) volume a b) {R : ℝ} (hR : 0 ≤ R) {lam : ℝ}
    (hlam : 0 ≤ lam) {Λ : ℝ} (hΛ : 6 + 2 * R ≤ Λ)
    (hΛs : ∀ s : State X 2, s.Valid → rate (fun _ => R) s ≤ Λ)
    {P : (Finset X → ℕ → ℝ × ℝ) → ℝ≥0∞} (hP : Measurable P)
    (hPdep : ∀ D ∈ σ.clusters, quartetIn e D = univ → ∀ η ω,
      P (Function.update η D ω) = P η) :
    ∫⁻ η, P η * (∏ D ∈ qpath σ e univ, killFactor (arrSp e x y z w) σ ρ R lam D η) *
        ENNReal.ofReal (Real.exp (-(lam * clusterKill (arrSp e x y z w) σ ρ R univ η)))
        ∂hudsonLaw X =
      ∫⁻ η, P η * ENNReal.ofReal (rootFun T lam R
        ((enteringState (k := 2) σ (fun _ => R) η (qnode σ e univ)).cfg (arrSp e x y z w)) 0)
        ∂hudsonLaw X := by
  set sp := arrSp e x y z w
  have hAu : atomsIn sp univ = univ := filter_true_of_mem fun a _ => mem_univ _
  have hqRH : quartetRootHeight σ e ≤ speciesHeight σ univ := by
    rw [← speciesHeight_quartetRoot]
    exact speciesHeight_mono σ (subset_univ _)
  have hNh : speciesHeight σ (qnode σ e univ) = quartetRootHeight σ e := by
    rw [speciesHeight_qnode, speciesHeight_quartetRoot]
  have hroot := rootPeel sp σ hρi (R := R) lam
    (P := fun η => P η * ∏ D ∈ qpath σ e univ, killFactor sp σ ρ R lam D η)
    (hP.mul (measurable_prod_killFactor hρi univ R lam)) (fun η ω => by
      rw [hPdep univ σ.univ_mem quartetIn_univ η ω]
      exact congrArg _ (prod_congr rfl fun D' hD' => killFactor_update sp σ ρ R lam
        (mem_filter.1 hD').1 (fun h => (mem_filter.1 hD').2.2 (univ_subset_iff.1 h)) η ω))
    (Gr := fun b => rootFun T lam R b (speciesHeight σ univ - quartetRootHeight σ e))
    (fun s hs hcov => fk_root sp σ hρ0 hρi hR hlam hΛ hΛs hfit.valid hqRH (fun h h1 => by
      rw [← hfit.rateRoot h (hqRH.trans h1), mscBranchAt_eq_of_mem σ σ.univ_mem (mem_univ (e 0))
        h1 fun h' => absurd rfl h']) hs hcov)
  have hck : ∀ η, clusterKill sp σ ρ R univ η = rootKill sp univ (ρ univ)
      ((enteringState (k := 2) σ (fun _ => R) η univ).cfg sp) (speciesHeight σ univ)
      (evPair (fun _ => R) ⊤ 0 1 (enteringState (k := 2) σ (fun _ => R) η univ,
        speciesHeight σ univ) (η univ)) := by
    intro η
    unfold clusterKill
    rw [ite_eq_left rfl, hAu]
  simp_rw [hck]
  rw [hroot]
  by_cases hNu : qnode σ e univ = univ
  · have hempty : qpath σ e univ = ∅ := filter_eq_empty_iff.2 fun D hD h => h.2
      (univ_subset_iff.1 (hNu ▸ qnode_subset hD (by rw [h.1])))
    simp only [hempty, prod_empty, mul_one]
    refine lintegral_congr fun η => ?_
    rw [← hNh, hNu, sub_self]
  · have hNmem : qnode σ e univ ∈ qpath σ e univ :=
      mem_filter.2 ⟨qnode_mem univ_nonempty, quartetIn_qnode σ.univ_mem quartetIn_univ, hNu⟩
    obtain ⟨K, hKc, hK, hKtop⟩ := exists_qtop (σ := σ) (e := e) (Q := univ) univ_nonempty
      (M := univ) (ssubset_univ_iff.2 hNu)
      (fun D hD => ssubset_univ_iff.2 (mem_filter.1 hD).2.2)
      (fun K' _ hNK _ => Subset.antisymm (subset_univ _)
        ((subset_quartetIn_qnode univ).trans (quartetIn_mono hNK)))
    have hent : ∀ η, (enteringState (k := 2) σ (fun _ => R) η univ).cfg sp =
        (leavingState (k := 2) σ (fun _ => R) η K).cfg sp := fun η =>
      cfg_entering_eq_leave sp σ R σ.univ_mem hKc (fun a _ haK => absurd (arrSp_mem_iff.2
        (by rw [(mem_filter.1 hK).2.1]; exact mem_univ _)) haK) η
    have htop := speciesHeight_add_length σ σ.univ_mem hKc
    have := qpathPeel (x := x) (y := y) (z := z) (w := w) hρi hR lam univ_nonempty hNmem hK
      hKtop (ζ := Unit) (G := fun _ c t => rootFun T lam R c (t - quartetRootHeight σ e))
      (fun _ _ => measurable_const) (fk_qpathR hfit hρ0 hρi hR hlam hΛ hΛs) hP
      (fun D hD => hPdep D (mem_filter.1 hD).1 (mem_filter.1 hD).2.1) (Z := fun _ => ())
      measurable_const (fun _ _ _ _ => rfl)
    simp only [htop, hNh, sub_self] at this
    rw [← this]
    refine lintegral_congr fun η => ?_
    rw [hent η]

/-- **Peeling a path of the quartet tree population**: the path of `Q` below the next node `Q'`,
whose rate is that of the segments `ss` of a population of the quartet tree, with a function
`F z` of the configuration leaving its top, is the transfer of that population of the chain from
the configuration entering the node of `Q`. -/
private theorem qpathPeel_remOp (hρ0 : ∀ D h, 0 ≤ ρ D h)
    (hρi : ∀ D a b, IntervalIntegrable (ρ D) volume a b) {R : ℝ} (hR : 0 ≤ R) {lam : ℝ}
    (hlam : 0 ≤ lam) {Λ : ℝ} (hΛ : 6 + 2 * R ≤ Λ)
    (hΛs : ∀ s : State X 2, s.Valid → rate (fun _ => R) s ≤ Λ) {Q Q' : Finset (Fin 4)}
    (hQ : Q.Nonempty) (hQQ' : Q ⊆ Q') (hQ' : ¬ Q' ⊆ Q) {q : Fin 4} (hq : q ∈ Q)
    {ss : List Seg} (hss : SegsValid ss)
    (hlen : speciesHeight σ (Q.map e) + segLength ss = speciesHeight σ (Q'.map e))
    (hrate : ∀ h, speciesHeight σ (Q.map e) ≤ h → h < speciesHeight σ (Q'.map e) →
      ρ (mscBranchAt σ {e q} h) h = segRateD 0 ss (h - speciesHeight σ (Q.map e)))
    {A : Finset (Fin 4)} (hA : ∀ D ∈ qpath σ e Q, atomsIn (arrSp e x y z w) D = A)
    (hNQ : qnode σ e Q ∈ qpath σ e Q) {K : Finset X} (hK : K ∈ qpath σ e Q)
    (hKtop : ∀ D ∈ qpath σ e Q, D ⊆ K)
    (htopK : speciesHeight σ K + σ.length K = speciesHeight σ (Q'.map e))
    {ζ : Type*} [MeasurableSpace ζ] [Countable ζ] [MeasurableSingletonClass ζ]
    {F : ζ → Cfg → ℝ} (hF : ∀ v b, 0 ≤ F v b ∧ F v b ≤ 1)
    {P : (Finset X → ℕ → ℝ × ℝ) → ℝ≥0∞} (hP : Measurable P)
    (hPdep : ∀ D ∈ qpath σ e Q, ∀ η ω, P (Function.update η D ω) = P η)
    {Z : (Finset X → ℕ → ℝ × ℝ) → ζ} (hZ : Measurable Z)
    (hZdep : ∀ D ∈ qpath σ e Q, ∀ η ω, Z (Function.update η D ω) = Z η) :
    ∫⁻ η, P η * (∏ D ∈ qpath σ e Q, killFactor (arrSp e x y z w) σ ρ R lam D η) *
        ENNReal.ofReal (F (Z η)
          ((leavingState (k := 2) σ (fun _ => R) η K).cfg (arrSp e x y z w))) ∂hudsonLaw X =
      ∫⁻ η, P η * ENNReal.ofReal (popOp A lam R ss (F (Z η))
        ((enteringState (k := 2) σ (fun _ => R) η (qnode σ e Q)).cfg (arrSp e x y z w)))
        ∂hudsonLaw X := by
  set τ := speciesHeight σ (Q.map e)
  have := qpathPeel (x := x) (y := y) (z := z) (w := w) hρi hR lam hQ hNQ hK hKtop (ζ := ζ)
    (G := fun v c t => remOp A lam R ss (t - τ) (F v) c)
    (fun c t => measurable_of_countable _)
    (fk_qpath (arrSp e x y z w) hρ0 hρi hR hlam hΛ hΛs hQ hQQ' hQ' hq hss hlen hrate hA hF)
    hP hPdep hZ hZdep
  have htop : speciesHeight σ K + σ.length K - τ = segLength ss := by
    rw [htopK]
    linarith
  have hbot : speciesHeight σ (qnode σ e Q) - τ = 0 := by
    rw [speciesHeight_qnode, sub_self]
  simp only [htop, hbot, remOp_of_le hss le_rfl, remOp_zero hss] at this
  exact this

/-! ### The lower populations of the quartet -/

private theorem QuartetFit.qnode_mem_qpath (hfit : QuartetFit σ ρ e T) {Q : Finset (Fin 4)}
    (hQ : Q = {0, 1} ∨ Q = secondSet T.balanced) : qnode σ e Q ∈ qpath σ e Q := by
  obtain ⟨K, hK, hKQ⟩ : ∃ K ∈ σ.clusters, quartetIn e K = Q := by
    rcases hQ with rfl | rfl
    · exact hfit.quartetIn_cherry
    · exact hfit.quartetIn_second
  have hne : Q.Nonempty := by
    rcases hQ with rfl | rfl
    · exact insert_nonempty _ _
    · unfold secondSet; split_ifs <;> exact insert_nonempty _ _
  have hNQ := quartetIn_qnode hK hKQ
  refine mem_filter.2 ⟨qnode_mem hne, hNQ, fun h => ?_⟩
  rw [h, quartetIn_univ] at hNQ
  rcases hQ with rfl | rfl
  · exact absurd hNQ (by decide)
  · unfold secondSet at hNQ
    split_ifs at hNQ <;> exact absurd hNQ (by decide)

/-- A cluster above the node of `Q` and below the node of `Q'` holds exactly `Q`, when the only
allowed set between them is `Q`. -/
private theorem QuartetFit.quartetIn_between (hfit : QuartetFit σ ρ e T) {Q Q' : Finset (Fin 4)}
    (hallowed : ∀ S, AllowedQ T.balanced S → Q ⊆ S → ¬ Q' ⊆ S → S = Q) {K : Finset X}
    (hK : K ∈ σ.clusters) (hNK : qnode σ e Q ⊆ K) (hKM : K ⊂ qnode σ e Q') :
    quartetIn e K = Q := by
  refine hallowed _ (hfit.allowed hK) ((subset_quartetIn_qnode Q).trans (quartetIn_mono hNK))
    fun h => not_subset_of_ssubset hKM (qnode_subset hK h)

private theorem qnode_ssubset {Q Q' : Finset (Fin 4)} (hQ : qnode σ e Q ∈ qpath σ e Q)
    (hQ' : Q'.Nonempty) (hQQ' : Q ⊆ Q') (hne : Q ≠ Q')
    (hQ'Q : quartetIn e (qnode σ e Q') = Q') : qnode σ e Q ⊂ qnode σ e Q' := by
  refine ssubset_of_subset_of_ne (qnode_subset (qnode_mem hQ') (by rw [hQ'Q]; exact hQQ'))
    fun h => hne ?_
  rw [← (mem_filter.1 hQ).2.1, h, hQ'Q]

variable (x y z w) in
/-- The atoms of the species `Q`. -/
def atomsOf (Q : Finset (Fin 4)) : Finset (Fin 4) := univ.filter fun a => arrIdx x y z w a ∈ Q

/-- **The lower populations of the caterpillar**: the paths above the cherry and above the second
node are the transfers of `pop1` and `pop2` of the chain, from every atom alone. -/
theorem lowerPeel_cat (hfit : QuartetFit σ ρ e T) (hbal : T.balanced = false)
    (harr : IsArrangement x y z w) (hρ0 : ∀ D h, 0 ≤ ρ D h)
    (hρi : ∀ D a b, IntervalIntegrable (ρ D) volume a b) {R : ℝ} (hR : 0 ≤ R) {lam : ℝ}
    (hlam : 0 ≤ lam) {Λ : ℝ} (hΛ : 6 + 2 * R ≤ Λ)
    (hΛs : ∀ s : State X 2, s.Valid → rate (fun _ => R) s ≤ Λ) :
    ∫⁻ η, (∏ D ∈ qpath σ e {0, 1}, killFactor (arrSp e x y z w) σ ρ R lam D η) *
        (∏ D ∈ qpath σ e (secondSet T.balanced), killFactor (arrSp e x y z w) σ ρ R lam D η) *
        ENNReal.ofReal (rootFun T lam R ((enteringState (k := 2) σ (fun _ => R) η
          (qnode σ e univ)).cfg (arrSp e x y z w)) 0) ∂hudsonLaw X =
      ENNReal.ofReal (popOp (atomsOf x y z w {0, 1}) lam R T.pop1
        (popOp (atomsOf x y z w {0, 1, 2}) lam R T.pop2 (fun b => rootFun T lam R b 0))
        Cfg.init) := by
  have hT := hfit.valid
  have h2 : secondSet T.balanced = {0, 1, 2} := by rw [hbal]; rfl
  rw [h2]
  obtain ⟨K1c, hK1c, hK1Q⟩ := hfit.quartetIn_cherry
  have hN1 := hfit.qnode_mem_qpath (Q := {0, 1}) (Or.inl rfl)
  have hN2 := hfit.qnode_mem_qpath (Q := secondSet T.balanced) (Or.inr rfl)
  rw [h2] at hN2
  have hNR := qnode_mem (σ := σ) (e := e) univ_nonempty
  have hNRQ : quartetIn e (qnode σ e univ) = univ := quartetIn_qnode σ.univ_mem quartetIn_univ
  have hN2Q : quartetIn e (qnode σ e {0, 1, 2}) = {0, 1, 2} := (mem_filter.1 hN2).2.1
  have hheight2 : speciesHeight σ (({0, 1, 2} : Finset (Fin 4)).map e) = secondHeight σ e T := by
    rw [← speciesHeight_second, h2]
  have hcherryTop : cherryTop σ e T = secondHeight σ e T := by
    unfold cherryTop; rw [hbal]; rfl
  -- the top of the second path, below the root of the quartet
  obtain ⟨K2, hK2c, hK2, hK2top⟩ := exists_qtop (σ := σ) (e := e) (Q := {0, 1, 2})
    (insert_nonempty _ _) (M := qnode σ e univ)
    (qnode_ssubset hN2 univ_nonempty (subset_univ _) (by decide) hNRQ)
    (fun D hD => qpath_ssubset_qnode (insert_nonempty _ _) (subset_univ _) (by decide) hD)
    (fun K hK hNK hKM => hfit.quartetIn_between (Q' := univ) (by rw [hbal]; decide) hK hNK hKM)
  have hentR : ∀ η, (enteringState (k := 2) σ (fun _ => R) η (qnode σ e univ)).cfg
      (arrSp e x y z w) = (leavingState (k := 2) σ (fun _ => R) η K2).cfg (arrSp e x y z w) :=
    fun η =>
    cfg_entering_eq_leave (arrSp e x y z w) σ R hNR hK2c (alone_in_child harr hK2c (t := 3)
      (by rw [hNRQ, (mem_filter.1 hK2).2.1]; decide)) η
  have htop2 : speciesHeight σ K2 + σ.length K2 =
      speciesHeight σ ((univ : Finset (Fin 4)).map e) := by
    rw [speciesHeight_add_length σ hNR hK2c, speciesHeight_qnode]
  -- the top of the first path, below the second node
  obtain ⟨K1, hK1c', hK1, hK1top⟩ := exists_qtop (σ := σ) (e := e) (Q := {0, 1})
    (insert_nonempty _ _) (M := qnode σ e {0, 1, 2})
    (qnode_ssubset hN1 (insert_nonempty _ _) (by decide) (by decide) hN2Q)
    (fun D hD => qpath_ssubset_qnode (insert_nonempty _ _) (by decide) (by decide) hD)
    (fun K hK hNK hKM => hfit.quartetIn_between (Q' := {0, 1, 2}) (by rw [hbal]; decide) hK hNK
      hKM)
  have hent2 : ∀ η, (enteringState (k := 2) σ (fun _ => R) η (qnode σ e {0, 1, 2})).cfg
      (arrSp e x y z w) = (leavingState (k := 2) σ (fun _ => R) η K1).cfg (arrSp e x y z w) :=
    fun η => cfg_entering_eq_leave (arrSp e x y z w) σ R (mem_filter.1 hN2).1 hK1c'
      (alone_in_child harr hK1c' (t := 2) (by rw [hN2Q, (mem_filter.1 hK1).2.1]; decide)) η
  have htop1 : speciesHeight σ K1 + σ.length K1 =
      speciesHeight σ (({0, 1, 2} : Finset (Fin 4)).map e) := by
    rw [speciesHeight_add_length σ (mem_filter.1 hN2).1 hK1c', speciesHeight_qnode]
  have hent1 : ∀ η, (enteringState (k := 2) σ (fun _ => R) η (qnode σ e {0, 1})).cfg
      (arrSp e x y z w) = Cfg.init := cfg_qnode_pair harr R (by decide) hK1c hK1Q
  -- the functions at the tops
  set f : Cfg → ℝ := fun b => rootFun T lam R b 0
  have hf : ∀ b, 0 ≤ f b ∧ f b ≤ 1 := fun b => rootFun_mem hT hlam hR b 0
  set g : Cfg → ℝ := popOp (atomsOf x y z w {0, 1, 2}) lam R T.pop2 f
  have hg : ∀ b, 0 ≤ g b ∧ g b ≤ 1 := fun b => popOp_mem hlam hR hT.segs2 hf b
  -- peel the second path
  have peel2 := qpathPeel_remOp (x := x) (y := y) (z := z) (w := w) hρ0 hρi hR hlam hΛ hΛs
    (Q := {0, 1, 2}) (Q' := univ) (insert_nonempty _ _) (subset_univ _) (by decide) (q := 2)
    (by decide) hT.segs2
    (by rw [hheight2, speciesHeight_quartetRoot, hfit.length2]; ring)
    (fun h h1 h2' => by
      rw [hheight2] at h1 ⊢
      rw [speciesHeight_quartetRoot] at h2'
      exact hfit.rate2 h h1 h2')
    (fun D hD => atomsIn_qpath σ hD) hN2 hK2 hK2top htop2 (ζ := Unit) (F := fun _ => f)
    (fun _ => hf) (P := fun η => ∏ D ∈ qpath σ e {0, 1}, killFactor (arrSp e x y z w) σ ρ R lam D η)
    (measurable_prod_killFactor hρi _ R lam)
    (fun D hD η ω => prod_killFactor_update R lam (by rw [(mem_filter.1 hD).2.1]; decide) η ω)
    (Z := fun _ => ()) measurable_const (fun _ _ _ _ => rfl)
  -- peel the first path
  have peel1 := qpathPeel_remOp (x := x) (y := y) (z := z) (w := w) hρ0 hρi hR hlam hΛ hΛs
    (Q := {0, 1}) (Q' := {0, 1, 2}) (insert_nonempty _ _) (by decide) (by decide) (q := 0)
    (by decide) hT.segs1
    (by rw [hheight2, speciesHeight_cherry, hfit.length1, hcherryTop]; ring)
    (fun h h1 h2' => by
      rw [speciesHeight_cherry] at h1 ⊢
      rw [hheight2, ← hcherryTop] at h2'
      exact hfit.rate1 h h1 h2')
    (fun D hD => atomsIn_qpath σ hD) hN1 hK1 hK1top htop1 (ζ := Unit) (F := fun _ => g)
    (fun _ => hg) (P := fun _ => 1) measurable_const (fun _ _ _ _ => rfl)
    (Z := fun _ => ()) measurable_const (fun _ _ _ _ => rfl)
  calc _ = ∫⁻ η, (∏ D ∈ qpath σ e {0, 1}, killFactor (arrSp e x y z w) σ ρ R lam D η) *
        (∏ D ∈ qpath σ e {0, 1, 2}, killFactor (arrSp e x y z w) σ ρ R lam D η) *
        ENNReal.ofReal (f ((leavingState (k := 2) σ (fun _ => R) η K2).cfg (arrSp e x y z w)))
          ∂hudsonLaw X := by
        refine lintegral_congr fun η => ?_
        rw [hentR η]
    _ = _ := peel2
    _ = ∫⁻ η, 1 * (∏ D ∈ qpath σ e {0, 1}, killFactor (arrSp e x y z w) σ ρ R lam D η) *
        ENNReal.ofReal (g ((leavingState (k := 2) σ (fun _ => R) η K1).cfg (arrSp e x y z w)))
          ∂hudsonLaw X := by
        refine lintegral_congr fun η => ?_
        rw [hent2 η, one_mul]
        rfl
    _ = _ := peel1
    _ = _ := by
        simp only [hent1, one_mul]
        rw [lintegral_const, measure_univ, mul_one]
        rfl

/-- **The lower populations of the balanced tree**: the paths above the two cherries, side by side,
are the transfers of `pop1` and `pop2` of the chain, one after the other, from every atom
alone. -/
theorem lowerPeel_bal (hfit : QuartetFit σ ρ e T) (hbal : T.balanced = true)
    (harr : IsArrangement x y z w) (hρ0 : ∀ D h, 0 ≤ ρ D h)
    (hρi : ∀ D a b, IntervalIntegrable (ρ D) volume a b) {R : ℝ} (hR : 0 ≤ R) {lam : ℝ}
    (hlam : 0 ≤ lam) {Λ : ℝ} (hΛ : 6 + 2 * R ≤ Λ)
    (hΛs : ∀ s : State X 2, s.Valid → rate (fun _ => R) s ≤ Λ) :
    ∫⁻ η, (∏ D ∈ qpath σ e {0, 1}, killFactor (arrSp e x y z w) σ ρ R lam D η) *
        (∏ D ∈ qpath σ e (secondSet T.balanced), killFactor (arrSp e x y z w) σ ρ R lam D η) *
        ENNReal.ofReal (rootFun T lam R ((enteringState (k := 2) σ (fun _ => R) η
          (qnode σ e univ)).cfg (arrSp e x y z w)) 0) ∂hudsonLaw X =
      ENNReal.ofReal (popOp (atomsOf x y z w {0, 1}) lam R T.pop1
        (popOp (atomsOf x y z w {2, 3}) lam R T.pop2 (fun b => rootFun T lam R b 0))
        Cfg.init) := by
  have hT := hfit.valid
  have h2 : secondSet T.balanced = {2, 3} := by rw [hbal]; rfl
  rw [h2]
  obtain ⟨K1c, hK1c, hK1Q⟩ := hfit.quartetIn_cherry
  obtain ⟨K2c, hK2c, hK2Q⟩ := hfit.quartetIn_second
  rw [h2] at hK2Q
  have hN1 := hfit.qnode_mem_qpath (Q := {0, 1}) (Or.inl rfl)
  have hN2 := hfit.qnode_mem_qpath (Q := secondSet T.balanced) (Or.inr rfl)
  rw [h2] at hN2
  have hNR := qnode_mem (σ := σ) (e := e) univ_nonempty
  have hNRQ : quartetIn e (qnode σ e univ) = univ := quartetIn_qnode σ.univ_mem quartetIn_univ
  have hheight2 : speciesHeight σ (({2, 3} : Finset (Fin 4)).map e) = secondHeight σ e T := by
    rw [← speciesHeight_second, h2]
  have hcherryTop : cherryTop σ e T = quartetRootHeight σ e := by
    unfold cherryTop; rw [hbal]; rfl
  -- the tops of the two paths, below the root of the quartet
  obtain ⟨K1, hK1c', hK1, hK1top⟩ := exists_qtop (σ := σ) (e := e) (Q := {0, 1})
    (insert_nonempty _ _) (M := qnode σ e univ)
    (qnode_ssubset hN1 univ_nonempty (subset_univ _) (by decide) hNRQ)
    (fun D hD => qpath_ssubset_qnode (insert_nonempty _ _) (subset_univ _) (by decide) hD)
    (fun K hK hNK hKM => hfit.quartetIn_between (Q' := univ) (by rw [hbal]; decide) hK hNK hKM)
  obtain ⟨K2, hK2c', hK2, hK2top⟩ := exists_qtop (σ := σ) (e := e) (Q := {2, 3})
    (insert_nonempty _ _) (M := qnode σ e univ)
    (qnode_ssubset hN2 univ_nonempty (subset_univ _) (by decide) hNRQ)
    (fun D hD => qpath_ssubset_qnode (insert_nonempty _ _) (subset_univ _) (by decide) hD)
    (fun K hK hNK hKM => hfit.quartetIn_between (Q' := univ) (by rw [hbal]; decide) hK hNK hKM)
  have hK1Q' := (mem_filter.1 hK1).2.1
  have hK2Q' := (mem_filter.1 hK2).2.1
  have hK12 : K1 ≠ K2 := fun h => by rw [h, hK2Q'] at hK1Q'; exact absurd hK1Q' (by decide)
  have hentR : ∀ η, (enteringState (k := 2) σ (fun _ => R) η (qnode σ e univ)).cfg
      (arrSp e x y z w) = cfgMin ((leavingState (k := 2) σ (fun _ => R) η K1).cfg
        (arrSp e x y z w)) ((leavingState (k := 2) σ (fun _ => R) η K2).cfg (arrSp e x y z w)) :=
    fun η => cfg_entering_eq_min _ σ R hNR hK1c' hK2c' hK12 (fun a _ => by
      rw [arrSp_mem_iff, arrSp_mem_iff, hK1Q', hK2Q']
      generalize arrIdx x y z w a = s
      revert s
      decide) η
  have htop1 : speciesHeight σ K1 + σ.length K1 =
      speciesHeight σ ((univ : Finset (Fin 4)).map e) := by
    rw [speciesHeight_add_length σ hNR hK1c', speciesHeight_qnode]
  have htop2 : speciesHeight σ K2 + σ.length K2 =
      speciesHeight σ ((univ : Finset (Fin 4)).map e) := by
    rw [speciesHeight_add_length σ hNR hK2c', speciesHeight_qnode]
  have hent1 : ∀ η, (enteringState (k := 2) σ (fun _ => R) η (qnode σ e {0, 1})).cfg
      (arrSp e x y z w) = Cfg.init := cfg_qnode_pair harr R (by decide) hK1c hK1Q
  have hent2 : ∀ η, (enteringState (k := 2) σ (fun _ => R) η (qnode σ e {2, 3})).cfg
      (arrSp e x y z w) = Cfg.init := cfg_qnode_pair harr R (by decide) hK2c hK2Q
  -- the functions at the tops
  set F : Cfg → Cfg → ℝ := fun v c => rootFun T lam R (cfgMin v c) 0
  have hF : ∀ v b, 0 ≤ F v b ∧ F v b ≤ 1 := fun v b => rootFun_mem hT hlam hR _ 0
  set g : Cfg → ℝ := fun c => popOp (atomsOf x y z w {2, 3}) lam R T.pop2 (F c) Cfg.init
  have hg : ∀ b, 0 ≤ g b ∧ g b ≤ 1 := fun b => popOp_mem hlam hR hT.segs2 (hF b) _
  have hZ : Measurable fun η => (leavingState (k := 2) σ (fun _ => R) η K1).cfg
      (arrSp e x y z w) := by
    obtain ⟨x0⟩ := ‹Nonempty X›
    have hG := goodState_enteringState_leavingState (k := 2) σ (fun _ => R) x0 _
      (rfl : K1.card = K1.card)
    have := (measurable_viewCfg (sp := arrSp e x y z w)).comp (hG.2.measurable_pairView 0 1)
    simpa only [Function.comp_def, viewCfg_pairView] using this
  have hZdep : ∀ D ∈ qpath σ e {2, 3}, ∀ η ω,
      (leavingState (k := 2) σ (fun _ => R) (Function.update η D ω) K1).cfg (arrSp e x y z w) =
        (leavingState (k := 2) σ (fun _ => R) η K1).cfg (arrSp e x y z w) := by
    intro D hD η ω
    have h := leavingState_congr (k := 2) σ (fun _ => R) (η := Function.update η D ω) (η' := η)
      _ rfl (mem_childClusters.1 hK1c').1 fun C _ hsub => Function.update_of_ne (fun e' => by
        have := quartetIn_mono (e := e) (e' ▸ hsub)
        rw [(mem_filter.1 hD).2.1, hK1Q'] at this
        exact absurd this (by decide)) _ _
    rw [h.2]
  -- peel the second path
  have peel2 := qpathPeel_remOp (x := x) (y := y) (z := z) (w := w) hρ0 hρi hR hlam hΛ hΛs
    (Q := {2, 3}) (Q' := univ) (insert_nonempty _ _) (subset_univ _) (by decide) (q := 2)
    (by decide) hT.segs2
    (by rw [hheight2, speciesHeight_quartetRoot, hfit.length2]; ring)
    (fun h h1 h2' => by
      rw [hheight2] at h1 ⊢
      rw [speciesHeight_quartetRoot] at h2'
      exact hfit.rate2 h h1 h2')
    (fun D hD => atomsIn_qpath σ hD) hN2 hK2 hK2top htop2 (ζ := Cfg) (F := F) hF
    (P := fun η => ∏ D ∈ qpath σ e {0, 1}, killFactor (arrSp e x y z w) σ ρ R lam D η)
    (measurable_prod_killFactor hρi _ R lam)
    (fun D hD η ω => prod_killFactor_update R lam (by rw [(mem_filter.1 hD).2.1]; decide) η ω)
    hZ hZdep
  -- peel the first path
  have peel1 := qpathPeel_remOp (x := x) (y := y) (z := z) (w := w) hρ0 hρi hR hlam hΛ hΛs
    (Q := {0, 1}) (Q' := univ) (insert_nonempty _ _) (subset_univ _) (by decide) (q := 0)
    (by decide) hT.segs1
    (by rw [speciesHeight_quartetRoot, speciesHeight_cherry, hfit.length1, hcherryTop]; ring)
    (fun h h1 h2' => by
      rw [speciesHeight_cherry] at h1 ⊢
      rw [speciesHeight_quartetRoot, ← hcherryTop] at h2'
      exact hfit.rate1 h h1 h2')
    (fun D hD => atomsIn_qpath σ hD) hN1 hK1 hK1top htop1 (ζ := Unit) (F := fun _ => g)
    (fun _ => hg) (P := fun _ => 1) measurable_const (fun _ _ _ _ => rfl)
    (Z := fun _ => ()) measurable_const (fun _ _ _ _ => rfl)
  have hcard : (atomsOf x y z w {0, 1}).card = 2 := by
    rw [atomsOf, ← image_atomOf harr]
    exact card_image_atomOf harr
  have hcompl : atomsOf x y z w {2, 3} = univ \ atomsOf x y z w {0, 1} := by
    rw [atomsOf, atomsOf, ← image_atomOf harr, ← image_atomOf harr]
    exact image_atomOf_compl harr
  calc _ = ∫⁻ η, (∏ D ∈ qpath σ e {0, 1}, killFactor (arrSp e x y z w) σ ρ R lam D η) *
        (∏ D ∈ qpath σ e {2, 3}, killFactor (arrSp e x y z w) σ ρ R lam D η) *
        ENNReal.ofReal (F ((leavingState (k := 2) σ (fun _ => R) η K1).cfg (arrSp e x y z w))
          ((leavingState (k := 2) σ (fun _ => R) η K2).cfg (arrSp e x y z w))) ∂hudsonLaw X := by
        refine lintegral_congr fun η => ?_
        rw [hentR η]
    _ = _ := peel2
    _ = ∫⁻ η, 1 * (∏ D ∈ qpath σ e {0, 1}, killFactor (arrSp e x y z w) σ ρ R lam D η) *
        ENNReal.ofReal (g ((leavingState (k := 2) σ (fun _ => R) η K1).cfg (arrSp e x y z w)))
          ∂hudsonLaw X := by
        refine lintegral_congr fun η => ?_
        rw [hent2 η, one_mul]
        rfl
    _ = _ := peel1
    _ = ENNReal.ofReal (popOp (atomsOf x y z w {0, 1}) lam R T.pop1 g Cfg.init) := by
        simp only [hent1, one_mul]
        rw [lintegral_const, measure_univ, mul_one]
        rfl
    _ = _ := by
        congr 1
        show popOp (atomsOf x y z w {0, 1}) lam R T.pop1 (fun c => popOp (atomsOf x y z w {2, 3})
          lam R T.pop2 (fun c' => rootFun T lam R (cfgMin c c') 0) Cfg.init) Cfg.init = _
        rw [hcompl]
        exact popOp_side_by_side hcard lam R T.pop1 T.pop2 (fun b => rootFun T lam R b 0)

end Caster.Hudson
