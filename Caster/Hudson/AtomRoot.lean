module

public import Caster.Hudson.AtomFK
public import Caster.Hudson.PairUnit.Offset
public import Caster.Hudson.PairUnit.Internal

/-!
# The events of the root population through the configuration

In the root population a site whose tree holds all the species leaves the material of its lineage
(settling), so its two atoms, merged, no longer share a lineage with the atoms of the other site.
The events of a state, read through its configuration, are then the moves of the chain up to
lumping (`State.sum_events_cfg_root`): for a function of the configuration that, once a pair has
merged, depends only on whether the other pair has (`Lumpable`), as the root function of the chain
does (`rootFun_lump`).
-/

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

open Finset MeasureTheory ProbabilityTheory Phylogenetics Wastral
open Caster.Hudson.PairUnit
open scoped ENNReal

namespace Caster.Hudson

variable {X : Type*} [Fintype X] [DecidableEq X] {sp : Fin 4 → X}

/-- The configuration of a valid state is canonical. -/
theorem State.cfg_canonical {s : State X 2} (hs : s.Valid) : Canonical (s.cfg sp) := by
  intro i
  have hmem : s.cfg sp i ∈ s.block sp i := min'_mem _ _
  refine ⟨Finset.min'_le _ _ (mem_insert_self _ _), ?_⟩
  simp only [State.block, mem_insert, mem_filter, mem_univ, true_and] at hmem
  rcases hmem with h | h
  · rw [h]
    exact h
  · unfold State.cfg
    congr 1
    exact (State.block_eq_of_together hs h).symm

/-- Two configurations with a merged pair and the same status of the other pair. -/
def LumpEq (b b' : Cfg) : Prop :=
  (b 0 = b 1 ∧ b' 0 = b' 1 ∧ (b 2 = b 3 ↔ b' 2 = b' 3)) ∨
    (b 2 = b 3 ∧ b' 2 = b' 3 ∧ (b 0 = b 1 ↔ b' 0 = b' 1))

/-- A function of the configuration that, once a pair has merged, depends only on whether the
other pair has. -/
def Lumpable (Q : Cfg → ℝ) : Prop :=
  ∀ b b', Canonical b → Canonical b' → LumpEq b b' → Q b = Q b'

/-! ### The moves of the chain and the status of the pairs -/

/-- A merge of the chain merges the lineages of two atoms apart exactly when it is their pair of
labels. -/
private theorem mergeCfg_eq_iff {b : Cfg} {p : Fin 4 × Fin 4} (hp : p ∈ mergePairs univ b) (a a' : Fin 4) :
    mergeCfg b p a = mergeCfg b p a' ↔
      b a = b a' ∨ p = (min (b a) (b a'), max (b a) (b a')) := by
  obtain ⟨hlt, -, -, -, -⟩ := mem_mergePairs.1 hp
  have key : ∀ i, mergeCfg b p i = if b i = p.2 then p.1 else b i := fun _ => rfl
  rw [key, key]
  obtain ⟨p1, p2⟩ := p
  simp only at hlt ⊢
  by_cases h1 : b a = p2 <;> by_cases h2 : b a' = p2
  · simp [h1, h2]
  · rw [ite_eq_left h1, ite_eq_right h2]
    constructor
    · intro h
      right
      rw [h1, ← h, min_eq_right hlt.le, max_eq_left hlt.le]
    · rintro (h | h)
      · exact absurd (h1 ▸ h).symm h2
      · rw [h1] at h
        rcases le_total p2 (b a') with h' | h'
        · rw [min_eq_left h'] at h
          simp only [Prod.mk.injEq] at h
          exact absurd (h.1 ▸ hlt) (lt_irrefl _)
        · rw [min_eq_right h'] at h
          simp only [Prod.mk.injEq] at h
          exact h.1
  · rw [ite_eq_right h1, ite_eq_left h2]
    constructor
    · intro h
      right
      rw [h2, h, min_eq_left hlt.le, max_eq_right hlt.le]
    · rintro (h | h)
      · exact absurd (h2 ▸ h) h1
      · rw [h2] at h
        rcases le_total (b a) p2 with h' | h'
        · rw [min_eq_left h'] at h
          simp only [Prod.mk.injEq] at h
          exact h.1.symm
        · rw [min_eq_right h'] at h
          simp only [Prod.mk.injEq] at h
          exact absurd (h.1 ▸ hlt) (lt_irrefl _)
  · rw [ite_eq_right h1, ite_eq_right h2]
    constructor
    · exact Or.inl
    · rintro (h | h)
      · exact h
      · exfalso
        rcases le_total (b a) (b a') with h' | h'
        · rw [max_eq_right h'] at h
          simp only [Prod.mk.injEq] at h
          exact h2 h.2.symm
        · rw [max_eq_left h'] at h
          simp only [Prod.mk.injEq] at h
          exact h1 h.2.symm

/-- A split of the chain changes neither status of the pairs, for a canonical configuration. -/
private theorem splitCfg_status {b : Cfg} (hb : Canonical b) {l : Fin 4} (hl : l ∈ splitLabels univ b) :
    (splitCfg b l 0 = splitCfg b l 1 ↔ b 0 = b 1) ∧
      (splitCfg b l 2 = splitCfg b l 3 ↔ b 2 = b 3) := by
  obtain ⟨hl2, -, -, -⟩ := mem_splitLabels.1 hl
  have key : ∀ i, splitCfg b l i = if 2 ≤ i ∧ b i = l then (if b 2 = l then 2 else 3) else b i :=
    fun _ => rfl
  refine ⟨?_, ?_⟩
  · rw [key, key]
    simp only [show ¬ ((2 : Fin 4) ≤ 0) by decide, show ¬ ((2 : Fin 4) ≤ 1) by decide, false_and,
      ite_false]
  · rw [key, key]
    simp only [le_refl, true_and, show (2 : Fin 4) ≤ 3 by decide]
    have hb2 := hb 2
    have hb3 := hb 3
    by_cases h2 : b 2 = l <;> by_cases h3 : b 3 = l
    · simp [h2, h3]
    · rw [ite_eq_left h2, ite_eq_left h2, ite_eq_right h3]
      constructor
      · intro h
        exfalso
        have := hb3.2
        rw [← h, h2] at this
        exact absurd (this ▸ hl2) (by decide)
      · intro h
        exact absurd (h2 ▸ h.symm) h3
    · rw [ite_eq_right h2, ite_eq_left h3, ite_eq_right h2]
      constructor
      · intro h
        exfalso
        have := hb2.1
        rw [h] at this
        exact absurd this (by decide)
      · intro h
        exact absurd (h ▸ h3) h2
    · rw [ite_eq_right h2, ite_eq_right h3]

/-! ### The events of the root population that merge a pair -/

private theorem mem_lineagePairs_iff {n : ℕ} {p : ℕ × ℕ} : p ∈ lineagePairs n ↔ p.1 < p.2 ∧ p.2 < n := by
  constructor
  · exact mem_lineagePairs
  · rintro ⟨h1, h2⟩
    simp only [lineagePairs, List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨p.2, h2, p.1, h1, rfl⟩

private theorem nodup_lineagePairs (n : ℕ) : (lineagePairs n).Nodup := by
  unfold lineagePairs
  rw [List.nodup_flatMap]
  refine ⟨fun j _ => (List.nodup_range).map fun i i' h => by simpa using h, ?_⟩
  refine List.Pairwise.imp_of_mem ?_ (List.nodup_range (n := n))
  intro j j' _ _ hjj'
  rw [Function.onFun, List.disjoint_left]
  intro p hp hp'
  simp only [List.mem_map, List.mem_range] at hp hp'
  obtain ⟨i, -, rfl⟩ := hp
  obtain ⟨i', -, h⟩ := hp'
  simp only [Prod.mk.injEq] at h
  exact hjj' h.2.symm

/-- A sum over a list without repeats of a function that vanishes away from one of its entries. -/
private theorem sum_map_ite_eq_of_mem {α : Type*} [DecidableEq α] {l : List α} (hl : l.Nodup) {a : α}
    (ha : a ∈ l) (c : ℝ) : (l.map fun x => if x = a then c else 0).sum = c := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 ha with rfl | ha'
    · rw [ite_eq_left rfl, List.map_congr_left fun x hx => ite_eq_right fun h => hl.1 (by
        subst h; exact hx)]
      simp
    · rw [ih hl.2 ha', ite_eq_right fun h => hl.1 (by subst h; exact ha'), zero_add]


section Root

variable {s : State X 2}

/-- In a valid state covering all the species, an atom apart from its partner is carried by a
lineage, and its partner by another. -/
private theorem State.exists_pos_apart (hs : s.Valid) (hcov : s.Covers univ) {a : Fin 4}
    (ha : s.cfg sp a ≠ s.cfg sp (partner a)) :
    s.found (atomSite a) = none ∧
    ∃ pa pb : ℕ, ∃ (hpa : pa < s.lins.length) (hpb : pb < s.lins.length),
      s.lins[pa].HasAtom sp a ∧ s.lins[pb].HasAtom sp (partner a) ∧ pa ≠ pb := by
  have hT : ¬ TogetherF (forestObs (s.forest (atomSite a))) (sp a) (sp (partner a)) := by
    rw [← State.cfg_partner_iff hs]
    exact ha
  have hnf : s.found (atomSite a) = none := by
    rcases h : s.found (atomSite a) with _ | T
    · rfl
    · exfalso
      refine hT ⟨T.tree.leafSet, State.mem_roots.2 (Or.inr ⟨T, h, rfl⟩), ?_, ?_⟩ <;>
        rw [hs.found _ T h] <;> exact mem_univ _
  refine ⟨hnf, ?_⟩
  have hcarry : ∀ c : Fin 4, atomSite c = atomSite a → ∃ l ∈ s.lins, l.HasAtom sp c := by
    intro c hc
    have hx : sp c ∈ lineageTaxa (s.forest (atomSite c)) :=
      (hcov (atomSite c)).symm.subset (Finset.mem_toList.2 (mem_univ _))
    obtain ⟨T, hT', hxT⟩ := List.mem_flatMap.1 hx
    rw [State.forest_eq, hc, hnf, Option.toList_none, List.append_nil] at hT'
    obtain ⟨l, hl, hlT⟩ := List.mem_filterMap.1 hT'
    unfold Lineage.siteTree at hlT
    split_ifs at hlT with hj
    cases Option.some_inj.1 hlT
    exact ⟨l, hl, hc ▸ hj, List.mem_toFinset.2 (hc ▸ hxT)⟩
  obtain ⟨la, hla, haa⟩ := hcarry a rfl
  obtain ⟨lb, hlb, hbb⟩ := hcarry (partner a) (atomSite_partner a)
  obtain ⟨pa, hpa, rfl⟩ := List.getElem_of_mem hla
  obtain ⟨pb, hpb, rfl⟩ := List.getElem_of_mem hlb
  refine ⟨pa, pb, hpa, hpb, haa, hbb, ?_⟩
  rintro rfl
  exact ha ((State.cfg_eq_iff hs (partner_ne a).symm).2 (Or.inl ⟨_, hla, haa, hbb⟩))

/-- The coalescence of `p < q` brings an atom and its partner together exactly when it is the
pair of their positions. -/
private theorem State.together_coalesce_iff (hs : s.Valid) {a : Fin 4}
    (hT : ¬ TogetherF (forestObs (s.forest (atomSite a))) (sp a) (sp (partner a)))
    {pa pb : ℕ} (hpa : pa < s.lins.length) (hpb : pb < s.lins.length)
    (haa : s.lins[pa].HasAtom sp a) (hbb : s.lins[pb].HasAtom sp (partner a))
    {p q : ℕ} (hpq : p < q) (hq : q < s.lins.length) (t : ℝ) :
    TogetherF (forestObs (((s.coalesce p q t).settle).forest (atomSite a))) (sp a)
      (sp (partner a)) ↔ (p, q) = (min pa pb, max pa pb) := by
  have hp : p < s.lins.length := by omega
  rw [State.together_coalesce_settle hs hpq hq, or_iff_right hT]
  have hsite := atomSite_partner a
  constructor
  · rintro ⟨hjp, hjq, (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩
    · have e1 := State.pos_eq_of_hasAtom hs hp hpa ⟨hjp, h1⟩ haa
      have e2 := State.pos_eq_of_hasAtom hs hq hpb ⟨hsite ▸ hjq, hsite ▸ h2⟩ hbb
      subst e1 e2
      rw [min_eq_left hpq.le, max_eq_right hpq.le]
    · have e1 := State.pos_eq_of_hasAtom hs hq hpa ⟨hjq, h1⟩ haa
      have e2 := State.pos_eq_of_hasAtom hs hp hpb ⟨hsite ▸ hjp, hsite ▸ h2⟩ hbb
      subst e1 e2
      rw [min_eq_right hpq.le, max_eq_left hpq.le]
  · intro h
    simp only [Prod.mk.injEq] at h
    rcases le_total pa pb with h' | h'
    · rw [min_eq_left h', max_eq_right h'] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨haa.1, hsite ▸ hbb.1, Or.inl ⟨haa.2, hsite ▸ hbb.2⟩⟩
    · rw [min_eq_right h', max_eq_left h'] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hsite ▸ hbb.1, haa.1, Or.inr ⟨haa.2, hsite ▸ hbb.2⟩⟩

/-- **The events of a state that merge an atom with its partner** have total rate one: the
coalescence of their two lineages. -/
private theorem State.sum_events_merge {R : ℝ} (hs : s.Valid) (hcov : s.Covers univ)
    {a : Fin 4} (ha : s.cfg sp a ≠ s.cfg sp (partner a)) (t x y : ℝ) :
    ((events (fun _ => R) s).map fun p => p.2 *
      (if TogetherF (forestObs (((s.apply p.1 t).settle).forest (atomSite a))) (sp a)
          (sp (partner a)) then y else x)).sum = rate (fun _ => R) s * x + (y - x) := by
  have hT : ¬ TogetherF (forestObs (s.forest (atomSite a))) (sp a) (sp (partner a)) := by
    rw [← State.cfg_partner_iff hs]
    exact ha
  obtain ⟨-, pa, pb, hpa, hpb, haa, hbb, hab⟩ := State.exists_pos_apart hs hcov ha
  set n := s.lins.length
  rw [events_eq_append, List.map_append, List.sum_append, List.map_map, rate_eq_add]
  have hcoal : ((lineagePairs n).map ((fun p : Event × ℝ => p.2 *
      (if TogetherF (forestObs (((s.apply p.1 t).settle).forest (atomSite a))) (sp a)
        (sp (partner a)) then y else x)) ∘ fun p => ((Sum.inl p : Event), (1 : ℝ)))) =
      (lineagePairs n).map fun pq => if pq = (min pa pb, max pa pb) then y else x := by
    refine List.map_congr_left fun pq hpq => ?_
    have hm := mem_lineagePairs hpq
    simp only [Function.comp_apply, one_mul]
    rw [show s.apply (Sum.inl pq) t = s.coalesce pq.1 pq.2 t from rfl]
    by_cases h : pq = (min pa pb, max pa pb)
    · rw [ite_eq_left h, ite_eq_left ((State.together_coalesce_iff hs hT hpa hpb haa hbb
        hm.1 hm.2 t).2 h)]
    · rw [ite_eq_right h, ite_eq_right fun h' => h ((State.together_coalesce_iff hs hT hpa hpb
        haa hbb hm.1 hm.2 t).1 h')]
  have hrec : ((recombEvents (fun _ => R) s).map fun p => p.2 *
      (if TogetherF (forestObs (((s.apply p.1 t).settle).forest (atomSite a))) (sp a)
        (sp (partner a)) then y else x)) =
      (recombEvents (fun _ => R) s).map fun p => p.2 * x := by
    refine List.map_congr_left fun p hp => ?_
    unfold recombEvents at hp
    obtain ⟨la, hla, hp⟩ := List.mem_flatMap.1 hp
    obtain ⟨b', -, rfl⟩ := List.mem_map.1 hp
    obtain ⟨hlt, -⟩ := List.mem_zipIdx' hla
    rw [show s.apply (Sum.inr (la.2, b')) t = s.recombine la.2 b' from rfl,
      ite_eq_right fun h => hT ((State.together_recombine_settle hs hlt b' _ _ _).1 h)]
  have hmem : (min pa pb, max pa pb) ∈ lineagePairs n := by
    rw [mem_lineagePairs_iff]
    constructor
    · rcases lt_or_gt_of_ne hab with h | h
      · rw [min_eq_left h.le, max_eq_right h.le]; exact h
      · rw [min_eq_right h.le, max_eq_left h.le]; exact h
    · exact max_lt hpa hpb
  have hcount : ((lineagePairs n).map fun pq => if pq = (min pa pb, max pa pb) then y else x).sum
      = (n.choose 2 : ℕ) * x + (y - x) := by
    have : ((lineagePairs n).map fun pq => if pq = (min pa pb, max pa pb) then y else x) =
        (lineagePairs n).map fun pq => x + (if pq = (min pa pb, max pa pb) then y - x else 0) :=
      List.map_congr_left fun pq _ => by split_ifs <;> ring
    rw [this, List.sum_map_add, List.map_const', List.sum_replicate, length_lineagePairs,
      nsmul_eq_mul, sum_map_ite_eq_of_mem (nodup_lineagePairs n) hmem]
  rw [hcoal, hcount, hrec, List.sum_map_mul_right]
  ring

/-! ### The push-forward at the root -/

private theorem canonical_m0123 : Canonical m0123 := by
  unfold Canonical m0123
  decide

/-- The chain merges an atom apart from its partner with it once, among its merges. -/
private theorem sum_mergePairs_merge {b : Cfg} (hb : Canonical b) {a a' : Fin 4} (ha : b a ≠ b a')
    (x y : ℝ) :
    ∑ p ∈ mergePairs univ b, (if mergeCfg b p a = mergeCfg b p a' then y else x) =
      (mergePairs univ b).card * x + (y - x) := by
  have htarget : (min (b a) (b a'), max (b a) (b a')) ∈ mergePairs univ b := by
    rw [mem_mergePairs]
    refine ⟨?_, ?_, ?_, mem_univ _, mem_univ _⟩
    · rcases lt_or_gt_of_ne ha with h | h
      · rw [min_eq_left h.le, max_eq_right h.le]; exact h
      · rw [min_eq_right h.le, max_eq_left h.le]; exact h
    · rcases le_total (b a) (b a') with h | h
      · rw [min_eq_left h]; exact (hb a).2
      · rw [min_eq_right h]; exact (hb a').2
    · rcases le_total (b a) (b a') with h | h
      · rw [max_eq_right h]; exact (hb a').2
      · rw [max_eq_left h]; exact (hb a).2
  have : ∀ p ∈ mergePairs univ b, (if mergeCfg b p a = mergeCfg b p a' then y else x) =
      x + if p = (min (b a) (b a'), max (b a) (b a')) then y - x else 0 := by
    intro p hp
    by_cases h : p = (min (b a) (b a'), max (b a) (b a'))
    · rw [ite_eq_left ((mergeCfg_eq_iff hp a a').2 (Or.inr h)), ite_eq_left h]
      ring
    · rw [ite_eq_right fun h' => h (((mergeCfg_eq_iff hp a a').1 h').resolve_left ha),
        ite_eq_right h, add_zero]
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_ite_eq',
    ite_eq_left htarget, Finset.sum_const, nsmul_eq_mul]

/-- **The events at the root, through the configuration, are the moves of the chain up to
lumping**: for a lumpable function, the events of a valid state covering all the species, read
through the configuration after settling, add up as the moves of the chain with all the atoms
active. -/
private theorem State.sum_events_cfg_root {R : ℝ} (hs : s.Valid) (hcov : s.Covers univ)
    (t : ℝ) {Q : Cfg → ℝ} (hQ : Lumpable Q) :
    ((events (fun _ => R) s).map fun p => p.2 * Q (((s.apply p.1 t).settle).cfg sp)).sum =
      jumps univ R Q (s.cfg sp) + (rate (fun _ => R) s - evRate univ R (s.cfg sp)) *
        Q (s.cfg sp) := by
  set b := s.cfg sp with hbdef
  have hcan : Canonical b := State.cfg_canonical hs
  have hinv : Inv univ b := inv_univ hcan
  -- the states after the events
  have hevs : ∀ p ∈ events (fun _ => R) s, ((s.apply p.1 t).settle).Valid ∧
      ∀ a, s.cfg sp a = s.cfg sp (partner a) →
        ((s.apply p.1 t).settle).cfg sp a = ((s.apply p.1 t).settle).cfg sp (partner a) := by
    intro p hp
    have he : s.IsEvent p.1 := isEvent_of_mem_events (List.mem_map_of_mem hp)
    have hv := hs.apply_settle he t
    refine ⟨hv, fun a h => ?_⟩
    rw [State.cfg_partner_iff hv]
    rw [State.cfg_partner_iff hs] at h
    exact (State.persist_new (sp := sp) hs he t a).1 h
  have hsum_const : ((events (fun _ => R) s).map fun p => p.2 * Q b).sum =
      rate (fun _ => R) s * Q b := by
    rw [List.sum_map_mul_right]
    rfl
  -- one pair merged, the pair of `a` apart
  have hone : ∀ a c : Fin 4, ((a = 2 ∧ c = 0) ∨ (a = 0 ∧ c = 2)) → b c = b (partner c) →
      b a ≠ b (partner a) →
      ((events (fun _ => R) s).map fun p => p.2 * Q (((s.apply p.1 t).settle).cfg sp)).sum =
        jumps univ R Q b + (rate (fun _ => R) s - evRate univ R b) * Q b := by
    intro a c hac hc ha
    have hval : ∀ b' : Cfg, Canonical b' → b' c = b' (partner c) →
        Q b' = if b' a = b' (partner a) then Q m0123 else Q b := by
      intro b' hb' hc'
      have hm : m0123 0 = m0123 1 ∧ m0123 2 = m0123 3 := by decide
      by_cases hm' : b' a = b' (partner a)
      · rw [ite_eq_left hm']
        refine hQ _ _ hb' canonical_m0123 ?_
        rcases hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨hc', hm.1, iff_of_true (by simpa [partner] using hm') hm.2⟩
        · exact Or.inr ⟨hc', hm.2, iff_of_true (by simpa [partner] using hm') hm.1⟩
      · rw [ite_eq_right hm']
        refine hQ _ _ hb' hcan ?_
        rcases hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨hc', hc, iff_of_false (by simpa [partner] using hm')
            (by simpa [partner] using ha)⟩
        · exact Or.inr ⟨hc', hc, iff_of_false (by simpa [partner] using hm')
            (by simpa [partner] using ha)⟩
    -- the Hudson side
    have hL : ((events (fun _ => R) s).map fun p => p.2 * Q (((s.apply p.1 t).settle).cfg sp)) =
        (events (fun _ => R) s).map fun p => p.2 *
          (if TogetherF (forestObs (((s.apply p.1 t).settle).forest (atomSite a))) (sp a)
            (sp (partner a)) then Q m0123 else Q b) := by
      refine List.map_congr_left fun p hp => ?_
      obtain ⟨hv, hpers⟩ := hevs p hp
      rw [hval _ (State.cfg_canonical hv) (hpers c hc)]
      by_cases hT : TogetherF (forestObs (((s.apply p.1 t).settle).forest (atomSite a))) (sp a)
          (sp (partner a))
      · rw [ite_eq_left hT, ite_eq_left ((State.cfg_partner_iff hv a).2 hT)]
      · rw [ite_eq_right hT, ite_eq_right fun h => hT ((State.cfg_partner_iff hv a).1 h)]
    rw [hL, State.sum_events_merge hs hcov ha]
    -- the chain side
    have hmerge : ∀ p ∈ mergePairs univ b, Q (mergeCfg b p) =
        if mergeCfg b p a = mergeCfg b p (partner a) then Q m0123 else Q b := fun p hp =>
      hval _ (inv_merge hinv hp).1 ((mergeCfg_eq_iff hp c (partner c)).2 (Or.inl hc))
    have hsplit : ∀ l ∈ splitLabels univ b, Q (splitCfg b l) = Q b := by
      intro l hl
      have hst := splitCfg_status hcan hl
      rw [hval _ (inv_split hinv hl).1 ?_]
      · rcases hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ite_eq_right fun h => ha (hst.2.1 h)
        · exact ite_eq_right fun h => ha (hst.1.1 h)
      · rcases hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hst.1.2 hc
        · exact hst.2.2 hc
    unfold jumps evRate
    rw [Finset.sum_congr rfl hmerge, sum_mergePairs_merge hcan ha, Finset.sum_congr rfl hsplit,
      Finset.sum_const, nsmul_eq_mul]
    ring
  by_cases h01 : b 0 = b 1 <;> by_cases h23 : b 2 = b 3
  · -- both pairs merged
    have hL : ((events (fun _ => R) s).map fun p => p.2 * Q (((s.apply p.1 t).settle).cfg sp)) =
        (events (fun _ => R) s).map fun p => p.2 * Q b := by
      refine List.map_congr_left fun p hp => ?_
      obtain ⟨hv, hpers⟩ := hevs p hp
      rw [hQ _ _ (State.cfg_canonical hv) hcan (Or.inl ⟨hpers 0 h01, h01,
        iff_of_true (hpers 2 h23) h23⟩)]
    have hmerge : ∀ p ∈ mergePairs univ b, Q (mergeCfg b p) = Q b := fun p hp =>
      hQ _ _ (inv_merge hinv hp).1 hcan (Or.inl ⟨(mergeCfg_eq_iff hp 0 1).2 (Or.inl h01), h01,
        by simp only [(mergeCfg_eq_iff hp 2 3).2 (Or.inl h23), h23]⟩)
    have hsplit : ∀ l ∈ splitLabels univ b, Q (splitCfg b l) = Q b := fun l hl =>
      hQ _ _ (inv_split hinv hl).1 hcan (Or.inl ⟨(splitCfg_status hcan hl).1.2 h01, h01,
        by simp only [(splitCfg_status hcan hl).2.2 h23, h23]⟩)
    rw [hL, hsum_const]
    unfold jumps evRate
    rw [Finset.sum_congr rfl hmerge, Finset.sum_congr rfl hsplit, Finset.sum_const,
      Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    ring
  · exact hone 2 0 (Or.inl ⟨rfl, rfl⟩) h01 h23
  · exact hone 0 2 (Or.inr ⟨rfl, rfl⟩) h23 h01
  · -- both pairs apart: no recorded tree, and no event but one merging a pair settles
    obtain ⟨hf0, pa, pb, hpa, hpb, haa, hbb, -⟩ := State.exists_pos_apart hs hcov (a := 0) h01
    obtain ⟨hf1, pc, pd, hpc, hpd, hcc, hdd, -⟩ := State.exists_pos_apart hs hcov (a := 2) h23
    have hnf : ∀ j, s.found j = none := by
      intro j
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · exact hf0
      · exact hf1
    have hact : s.active sp = univ := by
      ext a
      simp only [State.active, mem_filter, mem_univ, true_and, iff_true]
      fin_cases a
      · exact ⟨_, List.getElem_mem hpa, haa⟩
      · exact ⟨_, List.getElem_mem hpb, hbb⟩
      · exact ⟨_, List.getElem_mem hpc, hcc⟩
      · exact ⟨_, List.getElem_mem hpd, hdd⟩
    -- the raw state after each event is valid
    have hraw : ∀ p ∈ events (fun _ => R) s, (s.apply p.1 t).Valid := by
      intro p hp
      rw [events_eq_append, List.mem_append] at hp
      rcases hp with hp | hp
      · obtain ⟨pq, hpq, rfl⟩ := List.mem_map.1 hp
        exact (State.coalesce_valid_raw hs hnf (mem_lineagePairs hpq).1
          (mem_lineagePairs hpq).2 t).1
      · unfold recombEvents at hp
        obtain ⟨la, hla, hp⟩ := List.mem_flatMap.1 hp
        obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hp
        obtain ⟨hlt, hl⟩ := List.mem_zipIdx' hla
        rw [Lineage.breaks_two] at hb'
        split_ifs at hb' with hboth
        · rw [List.mem_singleton] at hb'
          subst hb'
          rw [hl] at hboth
          exact (State.recombine_valid_raw hs hnf hlt hboth).1
        · simp at hb'
    have hset : ∀ p ∈ events (fun _ => R) s,
        Q (((s.apply p.1 t).settle).cfg sp) = Q ((s.apply p.1 t).cfg sp) := by
      intro p hp
      have he : s.IsEvent p.1 := isEvent_of_mem_events (List.mem_map_of_mem hp)
      have hv' := hraw p hp
      have hvs := hs.apply_settle he t
      have hst : ∀ a, ((s.apply p.1 t).settle).cfg sp a =
          ((s.apply p.1 t).settle).cfg sp (partner a) ↔
          (s.apply p.1 t).cfg sp a = (s.apply p.1 t).cfg sp (partner a) := by
        intro a
        rw [State.cfg_partner_iff hvs, State.cfg_partner_iff hv',
          State.forest_settle (hv'.forest _)]
      by_cases hm : (s.apply p.1 t).cfg sp 0 = (s.apply p.1 t).cfg sp (partner 0) ∨
          (s.apply p.1 t).cfg sp 2 = (s.apply p.1 t).cfg sp (partner 2)
      · refine hQ _ _ (State.cfg_canonical hvs) (State.cfg_canonical hv') ?_
        rcases hm with hm | hm
        · exact Or.inl ⟨(hst 0).2 hm, hm, hst 2⟩
        · exact Or.inr ⟨(hst 2).2 hm, hm, hst 0⟩
      · push Not at hm
        congr 2
        refine State.settle_eq_self_of (fun l hl => hv'.nonempty l hl) fun l hl i hi hc => ?_
        -- a complete tree holds the two atoms of its site
        have ha : ∃ a : Fin 4, atomSite a = i ∧ (a = 0 ∨ a = 2) := by
          rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
          · exact ⟨0, rfl, Or.inl rfl⟩
          · exact ⟨2, rfl, Or.inr rfl⟩
        obtain ⟨a, hai, ha02⟩ := ha
        have hT : TogetherF (forestObs ((s.apply p.1 t).forest (atomSite a))) (sp a)
            (sp (partner a)) := by
          rw [hai]
          refine ⟨(l.tree i).tree.leafSet, State.mem_roots.2 (Or.inl ⟨l, hl, hi, rfl⟩), ?_, ?_⟩ <;>
            rw [hc] <;> exact mem_univ _
        rw [← State.cfg_partner_iff hv'] at hT
        rcases ha02 with rfl | rfl
        · exact hm.1 hT
        · exact hm.2 hT
    rw [List.map_congr_left fun p hp => by rw [hset p hp], State.sum_events_cfg_raw hs hnf t Q,
      hact]

end Root

/-! ### The eventual forests of the root population -/

/-- **In a population with no top, the eventual forest of a site is one tree**, almost surely, from
a valid state carrying the site. -/
private theorem ae_evObs_single [Nonempty X] {k : ℕ} {r : ℕ → ℝ} (hr : ∀ b, 0 ≤ r b) (j : Fin k)
    {st : State X k × ℝ} (hst : st.1.Valid) (hne : st.1.forest j ≠ []) :
    ∀ᵐ ω ∂popSourceLaw, (evObs r ⊤ j st ω).1.1.card = 1 := by
  obtain ⟨x⟩ := ‹Nonempty X›
  set E : Set (ForestObs X) := Prod.fst ⁻¹' (Prod.fst ⁻¹' {R | R.card = 1})
  have hE : MeasurableSet E := measurable_fst (measurable_fst (Set.to_countable _).measurableSet)
  have h := law_evObs hr ⊤ j hE.compl _ st hst rfl
  rw [ae_iff]
  change popSourceLaw {ω | evObs r ⊤ j st ω ∈ Eᶜ} = 0
  rw [h, kLaw]
  set o := forestObs (st.1.forest j)
  have hm : Measurable fun q : PopSources (Fintype.card X) =>
      forestObs (popRun ⊤ st.2 (decodeForest o) q) :=
    (hudson_measurable_forestObs_popRun (Ω := Unit) (N := Fintype.card X)
      (GoodForest.decode (measurable_const (a := o))) (measurable_const (a := st.2)) ⊤ x).comp
      (f := fun q : PopSources (Fintype.card X) => ((), q))
      (measurable_const.prodMk measurable_id)
  rw [Measure.map_apply hm hE.compl]
  have hdec : decodeForest o ≠ [] := by
    intro hd
    have hspec : forestObs (decodeForest o) = o := (decodeForest_spec (hst.forest j)).2
    rw [hd] at hspec
    obtain ⟨T, hT⟩ := List.exists_mem_of_ne_nil _ hne
    have hmem : T.tree.leafSet ∈ o.1.1 := by
      simp only [o, forestObs, List.mem_toFinset, List.mem_map]
      exact ⟨T, hT, rfl⟩
    rw [← hspec] at hmem
    simp [forestObs] at hmem
  convert measure_empty (μ := popLaw (Fintype.card X))
  ext q
  simp only [Set.mem_preimage, Set.mem_compl_iff, E, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
    iff_false, not_not]
  obtain ⟨T, hT⟩ := List.length_eq_one_iff.1 (length_coalescePopulation_top q.wait q.pick st.2 hdec)
  rw [show popRun ⊤ st.2 (decodeForest o) q = coalescePopulation q.wait q.pick ⊤ st.2
    (decodeForest o) from rfl, hT]
  simp [forestObs]

/-! ### The killed functional of the root population -/

/-- A merge height, the height `t` when there is none. -/
def capR : WithTop ℝ → ℝ → ℝ
  | none, t => t
  | some h, _ => h

/-- The forest of the site `j` among the eventual forests of the two sites. -/
def pairForest (F : ForestObs X × ForestObs X) (j : Fin 2) : ForestObs X :=
  if j = 0 then F.1 else F.2

variable (sp) in
/-- **The SU lengths of the atoms apart** in the configuration `b`, from the height `t` to their
merge heights in the eventual forests `F` of the root population, at the rate `ρ'`. -/
def rootKill (A : Finset (Fin 4)) (ρ' : ℝ → ℝ) (b : Cfg) (t : ℝ) (F : ForestObs X × ForestObs X) :
    ℝ :=
  ∑ a ∈ A.filter (fun a => b a ≠ b (partner a)),
    ∫ h in t..max t (capR (mergeHt (pairForest F (atomSite a)) (sp a) (sp (partner a))) t), ρ' h

/-- **The killing over a first step at the root**: as `killSum_shift`, the atoms apart having merged
by the end. -/
private theorem rootKill_shift {A : Finset (Fin 4)} {ρ' : ℝ → ℝ}
    (hρ' : ∀ a b, IntervalIntegrable ρ' volume a b) {b b₁ : Cfg} {t t₁ : ℝ} (htt : t ≤ t₁)
    {F : ForestObs X × ForestObs X}
    (hi : ∀ a ∈ A, b a ≠ b (partner a) → b₁ a = b₁ (partner a) →
      mergeHt (pairForest F (atomSite a)) (sp a) (sp (partner a)) = t₁)
    (hii : ∀ a ∈ A, b₁ a ≠ b₁ (partner a) →
      ∃ h : ℝ, mergeHt (pairForest F (atomSite a)) (sp a) (sp (partner a)) = h ∧ t₁ ≤ h)
    (hiii : ∀ a ∈ A, b a = b (partner a) → b₁ a = b₁ (partner a)) :
    rootKill sp A ρ' b t F =
      (A.filter fun a => b a ≠ b (partner a)).card * (∫ h in t..t₁, ρ' h) +
        rootKill sp A ρ' b₁ t₁ F := by
  unfold rootKill
  have hsub : A.filter (fun a => b₁ a ≠ b₁ (partner a)) ⊆
      A.filter (fun a => b a ≠ b (partner a)) := by
    intro a ha
    simp only [mem_filter] at ha ⊢
    exact ⟨ha.1, fun h => ha.2 (hiii a ha.1 h)⟩
  rw [← Finset.sum_sdiff hsub]
  have hcard := Finset.card_sdiff_add_card_eq_card hsub
  have h1 : ∀ a ∈ A.filter (fun a => b a ≠ b (partner a)) \
      A.filter (fun a => b₁ a ≠ b₁ (partner a)),
      ∫ h in t..max t (capR (mergeHt (pairForest F (atomSite a)) (sp a) (sp (partner a))) t),
        ρ' h = ∫ h in t..t₁, ρ' h := by
    intro a ha
    simp only [mem_sdiff, mem_filter, not_and, not_not] at ha
    rw [hi a ha.1.1 ha.1.2 (ha.2 ha.1.1)]
    simp only [capR, max_eq_right htt]
  have h2 : ∀ a ∈ A.filter (fun a => b₁ a ≠ b₁ (partner a)),
      ∫ h in t..max t (capR (mergeHt (pairForest F (atomSite a)) (sp a) (sp (partner a))) t),
        ρ' h = (∫ h in t..t₁, ρ' h) + ∫ h in t₁..max t₁
          (capR (mergeHt (pairForest F (atomSite a)) (sp a) (sp (partner a))) t₁), ρ' h := by
    intro a ha
    simp only [mem_filter] at ha
    obtain ⟨h, hh, hle⟩ := hii a ha.1 ha.2
    rw [hh]
    simp only [capR, max_eq_right (htt.trans hle), max_eq_right hle]
    exact (intervalIntegral.integral_add_adjacent_intervals (hρ' _ _) (hρ' _ _)).symm
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [← hcard]
  push_cast
  ring

/-- The discrete part of a pair of forests. -/
def pairDisc (F : ForestObs X × ForestObs X) :
    (Finset (Finset X) × Finset (Finset X)) × (Finset (Finset X) × Finset (Finset X)) :=
  (F.1.1, F.2.1)

theorem measurable_rootKill (A : Finset (Fin 4)) {ρ' : ℝ → ℝ}
    (hρ' : ∀ a b, IntervalIntegrable ρ' volume a b) (b : Cfg) (t : ℝ) :
    Measurable (rootKill sp A ρ' b t) := by
  have hprim : Continuous fun u => ∫ h in t..u, ρ' h :=
    intervalIntegral.continuous_primitive hρ' t
  refine measurable_of_countable_fibers (N := pairDisc)
    (g := fun d F => rootKill sp A ρ' b t ((d.1, F.1.2), (d.2, F.2.2)))
    (fun d => ((measurable_fst.comp measurable_fst).prodMk
      (measurable_fst.comp measurable_snd)) (measurableSet_singleton d)) fun d => ?_
  unfold rootKill
  refine Finset.measurable_sum _ fun a _ => hprim.measurable.comp (measurable_const.max ?_)
  unfold pairForest mergeHt
  rcases atomSite_eq_or a with h | h
  · simp only [h, ite_true]
    by_cases hT : TogetherF (d.1, (0 : Finset X → ℝ)) (sp a) (sp (partner a))
    · have hT' : ∀ F : ForestObs X × ForestObs X, TogetherF (d.1, F.1.2) (sp a) (sp (partner a)) :=
        fun F => hT
      have hm : ∀ F : ForestObs X × ForestObs X, mrcaClus (d.1, F.1.2) {sp a, sp (partner a)} =
          mrcaClus (d.1, (0 : Finset X → ℝ)) {sp a, sp (partner a)} := fun F => rfl
      simp only [hT', ite_true, hm, capR]
      exact (measurable_pi_apply _).comp (measurable_snd.comp measurable_fst)
    · have hT' : ∀ F : ForestObs X × ForestObs X,
          ¬ TogetherF (d.1, F.1.2) (sp a) (sp (partner a)) :=
        fun F => hT
      simp only [hT', ite_false, capR]
      exact measurable_const
  · simp only [h, show (1 : Fin 2) ≠ 0 by decide, ite_false]
    by_cases hT : TogetherF (d.2, (0 : Finset X → ℝ)) (sp a) (sp (partner a))
    · have hT' : ∀ F : ForestObs X × ForestObs X, TogetherF (d.2, F.2.2) (sp a) (sp (partner a)) :=
        fun F => hT
      have hm : ∀ F : ForestObs X × ForestObs X, mrcaClus (d.2, F.2.2) {sp a, sp (partner a)} =
          mrcaClus (d.2, (0 : Finset X → ℝ)) {sp a, sp (partner a)} := fun F => rfl
      simp only [hT', ite_true, hm, capR]
      exact (measurable_pi_apply _).comp (measurable_snd.comp measurable_snd)
    · have hT' : ∀ F : ForestObs X × ForestObs X,
          ¬ TogetherF (d.2, F.2.2) (sp a) (sp (partner a)) :=
        fun F => hT
      simp only [hT', ite_false, capR]
      exact measurable_const

variable (sp) in
/-- **The killed functional of the root population**, from the state `st.1` at the height `st.2`:
the expected factor of the SU lengths of its atoms apart, at the rate `ρ'`, until they merge. -/
def hudsonRoot (R lam : ℝ) (A : Finset (Fin 4)) (ρ' : ℝ → ℝ) (st : State X 2 × ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (Real.exp (-(lam * rootKill sp A ρ' (st.1.cfg sp) st.2
    (evPair (fun _ => R) ⊤ 0 1 st ω)))) ∂popSourceLaw

theorem pairForest_evPair {R : ℝ} (st : State X 2 × ℝ) (ω : ℕ → ℝ × ℝ) (j : Fin 2) :
    pairForest (evPair (fun _ => R) ⊤ 0 1 st ω) j = evObs (fun _ => R) ⊤ j st ω := by
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> rfl

/-- **In the root population all the species eventually come together**: from a valid state
covering all the species, the eventual forests are single trees, almost surely. -/
private theorem ae_evPair_together [Nonempty X] {R : ℝ} (hR : 0 ≤ R) {s : State X 2} (hs : s.Valid)
    (hcov : s.Covers univ) (t : ℝ) :
    ∀ᵐ ω ∂popSourceLaw, ∀ (j : Fin 2) (x y : X),
      TogetherF (pairForest (evPair (fun _ => R) ⊤ 0 1 (s, t) ω) j) x y := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hne : ∀ j, s.forest j ≠ [] := by
    intro j hj
    have := (hcov j).length_eq
    rw [hj] at this
    simp only [lineageTaxa, List.flatMap_nil, List.length_nil, length_toList] at this
    exact absurd this.symm (card_pos.2 ⟨x₀, mem_univ _⟩).ne'
  filter_upwards [ae_evObs_single (fun _ => hR) 0 (st := (s, t)) hs (hne 0),
    ae_evObs_single (fun _ => hR) 1 (st := (s, t)) hs (hne 1)] with ω h0 h1
  intro j x y
  rw [pairForest_evPair]
  have hcard : (evObs (fun _ => R) ⊤ j (s, t) ω).1.1.card = 1 := by
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · exact h0
    · exact h1
  set n := evIdx (fun _ => R) ⊤ j (s, t) ω
  have hcovn := (runPop_spec (fun _ => R) ⊤ (fun s' : State X 2 => s'.Valid ∧ s'.Covers univ)
    (fun s' e t' h he => ⟨h.1.apply_settle he t', h.2.apply_settle he t'⟩) n (s, t) ω
    ⟨hs, hcov⟩).2
  have hroot : ∀ z : X, ∃ c ∈ (evObs (fun _ => R) ⊤ j (s, t) ω).1.1, z ∈ c := by
    intro z
    have hz : z ∈ lineageTaxa ((runPop (fun _ => R) ⊤ n (s, t) ω).1.forest j) :=
      (hcovn j).symm.subset (Finset.mem_toList.2 (mem_univ _))
    obtain ⟨T, hT, hzT⟩ := List.mem_flatMap.1 hz
    refine ⟨T.tree.leafSet, ?_, List.mem_toFinset.2 hzT⟩
    simp only [evObs, forestObs, List.mem_toFinset, List.mem_map]
    exact ⟨T, hT, rfl⟩
  obtain ⟨c, hc, hxc⟩ := hroot x
  obtain ⟨c', hc', hyc⟩ := hroot y
  have : c = c' := Finset.card_le_one.1 hcard.le c hc c' hc'
  exact ⟨c, hc, hxc, this ▸ hyc⟩

/-- **The killing at the root from a later state**, as `lintegral_killG_shift`. -/
private theorem lintegral_rootKill_shift [Nonempty X] {R : ℝ} (hR : 0 ≤ R) {A : Finset (Fin 4)}
    {ρ' : ℝ → ℝ} (hρ' : ∀ a b, IntervalIntegrable ρ' volume a b) (lam : ℝ) {s s₁ : State X 2}
    (hs : s.Valid) (hs₁ : s₁.Valid) (hcov₁ : s₁.Covers univ) {t t₁ : ℝ} (htt : t ≤ t₁)
    (hpersist : ∀ a, TogetherF (forestObs (s.forest (atomSite a))) (sp a) (sp (partner a)) →
      TogetherF (forestObs (s₁.forest (atomSite a))) (sp a) (sp (partner a)))
    (hnew : ∀ a, ¬ TogetherF (forestObs (s.forest (atomSite a))) (sp a) (sp (partner a)) →
      TogetherF (forestObs (s₁.forest (atomSite a))) (sp a) (sp (partner a)) →
      mergeHt (forestObs (s₁.forest (atomSite a))) (sp a) (sp (partner a)) = t₁) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-(lam * rootKill sp A ρ' (s.cfg sp) t
        (evPair (fun _ => R) ⊤ 0 1 (s₁, t₁) ω)))) ∂popSourceLaw =
      ENNReal.ofReal (Real.exp (-(lam *
        ((A.filter fun a => s.cfg sp a ≠ s.cfg sp (partner a)).card *
          ∫ h in t..t₁, ρ' h)))) * hudsonRoot sp R lam A ρ' (s₁, t₁) := by
  rw [hudsonRoot, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_goodSrc, ae_evPair_together hR hs₁ hcov₁ t₁] with ω hω htog
  set F := evPair (fun _ => R) ⊤ 0 1 (s₁, t₁) ω
  have hmerge : ∀ a, (TogetherF (forestObs (s₁.forest (atomSite a))) (sp a) (sp (partner a)) →
      mergeHt (pairForest F (atomSite a)) (sp a) (sp (partner a)) =
        mergeHt (forestObs (s₁.forest (atomSite a))) (sp a) (sp (partner a))) ∧
      (¬ TogetherF (forestObs (s₁.forest (atomSite a))) (sp a) (sp (partner a)) →
        mergeHt (pairForest F (atomSite a)) (sp a) (sp (partner a)) = ⊤ ∨
          ∃ h : ℝ, mergeHt (pairForest F (atomSite a)) (sp a) (sp (partner a)) = h ∧ t₁ ≤ h) := by
    intro a
    rw [pairForest_evPair]
    exact runPop_mergeHt (r := fun _ => R) (top := ⊤) hs₁ t₁ hω _ (atomSite a) (sp a)
      (sp (partner a))
  have hshift := rootKill_shift (sp := sp) (A := A) hρ' (b := s.cfg sp) (b₁ := s₁.cfg sp)
    (F := F) htt (fun a _ h1 h2 => by
      rw [Ne, State.cfg_partner_iff hs] at h1
      rw [State.cfg_partner_iff hs₁] at h2
      rw [(hmerge a).1 h2, hnew a h1 h2])
    (fun a _ h => by
      rw [Ne, State.cfg_partner_iff hs₁] at h
      rcases (hmerge a).2 h with h' | h'
      · exact absurd h' ((mergeHt_eq_top_iff _ _ _).not.2 (not_not.2 (htog _ _ _)))
      · exact h')
    (fun a _ h => by
      rw [State.cfg_partner_iff hs] at h
      rw [State.cfg_partner_iff hs₁]
      exact hpersist a h)
  rw [hshift, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  ring

/-- **The first step of the killed functional of the root population** against a clock `Λ` at
least the total rate. -/
private theorem hudsonRoot_firstStep [Nonempty X] {R : ℝ} (hR : 0 ≤ R) {A : Finset (Fin 4)}
    {ρ' : ℝ → ℝ} (hρ' : ∀ a b, IntervalIntegrable ρ' volume a b) (lam : ℝ) {s : State X 2}
    (hs : s.Valid) (hcov : s.Covers univ) {Λ : ℝ} (hΛ : 0 < Λ)
    (hsΛ : rate (fun _ => R) s ≤ Λ) (t : ℝ) :
    hudsonRoot sp R lam A ρ' (s, t) = ∫⁻ w,
      ENNReal.ofReal (Real.exp (-(lam *
        ((A.filter fun a => s.cfg sp a ≠ s.cfg sp (partner a)).card *
          ∫ h in t..t + w, ρ' h)))) *
        ((((events (fun _ => R) s).map fun p => ENNReal.ofReal p.2 *
            hudsonRoot sp R lam A ρ' ((s.apply p.1 (t + w)).settle, t + w)).sum +
          ENNReal.ofReal (Λ - rate (fun _ => R) s) * hudsonRoot sp R lam A ρ' (s, t + w)) /
            ENNReal.ofReal Λ) ∂expMeasure Λ := by
  rw [show hudsonRoot sp R lam A ρ' (s, t) = ∫⁻ ω, ENNReal.ofReal (Real.exp (-(lam *
    rootKill sp A ρ' (s.cfg sp) t (evPair (fun _ => R) ⊤ 0 1 (s, t) ω)))) ∂popSourceLaw from rfl]
  rw [popSourceLaw_firstStep_lintegral (fun _ => hR) (⊤ : WithTop ℝ)
    (fun st ω => evPair (fun _ => R) ⊤ 0 1 st ω) (pairObs 0 1 s)
    (fun t' st' ω h => evPair_of_stepPop _ ⊤ 0 1 (st := (s, t')) hs h)
    (fun t' ω h => by
      simp only [evPair, evObs_of_stepPop_none _ _ _ h]
      rfl)
    (fun Ω _ S W hS hW => hS.measurable_evPair _ ⊤ 0 1 hW) hΛ hsΛ
    (g := fun F => ENNReal.ofReal (Real.exp (-(lam * rootKill sp A ρ' (s.cfg sp) t F))))
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (((measurable_rootKill (sp := sp) A hρ' (s.cfg sp) t).const_mul lam).neg))) t]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_nonneg_expMeasure Λ] with w hw
  rw [ite_eq_left (WithTop.coe_lt_top _)]
  have htw : t ≤ t + w := le_add_of_nonneg_right hw
  set E := ENNReal.ofReal (Real.exp (-(lam * ((A.filter fun a => s.cfg sp a ≠
    s.cfg sp (partner a)).card * ∫ h in t..t + w, ρ' h))))
  have hev : ∀ p ∈ events (fun _ => R) s,
      ∫⁻ ω, ENNReal.ofReal (Real.exp (-(lam * rootKill sp A ρ' (s.cfg sp) t
        (evPair (fun _ => R) ⊤ 0 1 ((s.apply p.1 (t + w)).settle, t + w) ω)))) ∂popSourceLaw =
      E * hudsonRoot sp R lam A ρ' ((s.apply p.1 (t + w)).settle, t + w) := by
    intro p hp
    have he : s.IsEvent p.1 := isEvent_of_mem_events (List.mem_map_of_mem hp)
    exact lintegral_rootKill_shift (sp := sp) hR hρ' lam hs (hs.apply_settle he _)
      (hcov.apply_settle he _) htw
      (fun a => (State.persist_new (sp := sp) hs he (t + w) a).1)
      (fun a => (State.persist_new (sp := sp) hs he (t + w) a).2)
  have hstay : ∫⁻ ω, ENNReal.ofReal (Real.exp (-(lam * rootKill sp A ρ' (s.cfg sp) t
      (evPair (fun _ => R) ⊤ 0 1 (s, t + w) ω)))) ∂popSourceLaw =
      E * hudsonRoot sp R lam A ρ' (s, t + w) :=
    lintegral_rootKill_shift (sp := sp) hR hρ' lam hs hs hcov htw (fun _ h => h)
      (fun _ h h' => absurd h' h)
  rw [List.map_congr_left fun p hp => by rw [hev p hp], hstay]
  have hc : ∀ p : Event × ℝ, ENNReal.ofReal p.2 *
      (E * hudsonRoot sp R lam A ρ' ((s.apply p.1 (t + w)).settle, t + w)) =
      E * (ENNReal.ofReal p.2 *
        hudsonRoot sp R lam A ρ' ((s.apply p.1 (t + w)).settle, t + w)) := fun p => by ring
  rw [List.map_congr_left fun p _ => hc p, List.sum_map_mul_left,
    mul_left_comm (ENNReal.ofReal (Λ - rate (fun _ => R) s)) E, ← mul_add, mul_div_assoc]

/-! ### The root population by contraction -/

/-- The jumps of the chain against a clock `Λ` at the root, through the events of the state, for a
lumpable function. -/
private theorem State.ofReal_jumpAvg_root {R : ℝ} (hR : 0 ≤ R) {s : State X 2} (hs : s.Valid)
    (hcov : s.Covers univ) {Λ : ℝ} (hΛ : 0 < Λ) (hsΛ : rate (fun _ => R) s ≤ Λ) (t : ℝ)
    {Q : Cfg → ℝ} (hQ : ∀ b, 0 ≤ Q b) (hQl : Lumpable Q) :
    ENNReal.ofReal (jumpAvg univ R Λ Q (s.cfg sp)) =
      (((events (fun _ => R) s).map fun p => ENNReal.ofReal p.2 *
          ENNReal.ofReal (Q (((s.apply p.1 t).settle).cfg sp))).sum +
        ENNReal.ofReal (Λ - rate (fun _ => R) s) * ENNReal.ofReal (Q (s.cfg sp))) /
        ENNReal.ofReal Λ := by
  have hpush := State.sum_events_cfg_root (sp := sp) (R := R) hs hcov t hQl
  have hnum : (∑ p ∈ mergePairs univ (s.cfg sp), Q (mergeCfg (s.cfg sp) p)) +
      R * ∑ l ∈ splitLabels univ (s.cfg sp), Q (splitCfg (s.cfg sp) l) +
      (Λ - ((mergePairs univ (s.cfg sp)).card +
        R * (splitLabels univ (s.cfg sp)).card)) * Q (s.cfg sp) =
      ((events (fun _ => R) s).map fun p => p.2 * Q (((s.apply p.1 t).settle).cfg sp)).sum +
        (Λ - rate (fun _ => R) s) * Q (s.cfg sp) := by
    rw [hpush]
    unfold jumps evRate
    ring
  have hev : ∀ p ∈ events (fun _ => R) s, 0 ≤ p.2 * Q (((s.apply p.1 t).settle).cfg sp) :=
    fun p hp => mul_nonneg (events_nonneg (fun _ => hR) p hp) (hQ _)
  unfold jumpAvg
  rw [hnum, ENNReal.ofReal_div_of_pos hΛ,
    ENNReal.ofReal_add (List.sum_nonneg fun x hx => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
        exact hev p hp)
      (mul_nonneg (sub_nonneg.2 hsΛ) (hQ _)),
    ofReal_list_sum_map' _ _ hev, ENNReal.ofReal_mul (sub_nonneg.2 hsΛ)]
  congr 3
  refine List.map_congr_left fun p hp => ?_
  rw [ENNReal.ofReal_mul (events_nonneg (fun _ => hR) p hp)]

/-- One step of a comparison against a clock: termwise bounds `B ≤ B' + D` give the bound
`E D` on the mixtures. -/
private theorem firstStep_cmp {R : ℝ} (hR : 0 ≤ R) (x : State X 2) {Λ : ℝ} (hΛ : 0 < Λ)
    (hxΛ : rate (fun _ => R) x ≤ Λ) (u : ℝ) (E D : ℝ≥0∞) (B B' : State X 2 → ℝ≥0∞)
    (hB : ∀ p ∈ events (fun _ => R) x, B ((x.apply p.1 u).settle) ≤ B' ((x.apply p.1 u).settle) + D)
    (hB0 : B x ≤ B' x + D) :
    E * ((((events (fun _ => R) x).map fun p => ENNReal.ofReal p.2 *
        B ((x.apply p.1 u).settle)).sum + ENNReal.ofReal (Λ - rate (fun _ => R) x) * B x) /
          ENNReal.ofReal Λ) ≤
      E * ((((events (fun _ => R) x).map fun p => ENNReal.ofReal p.2 *
        B' ((x.apply p.1 u).settle)).sum + ENNReal.ofReal (Λ - rate (fun _ => R) x) * B' x) /
          ENNReal.ofReal Λ) + E * D := by
  have hΛ0 : ENNReal.ofReal Λ ≠ 0 := by simpa using hΛ
  have hsum := list_sum_mul_le_add (events (fun _ => R) x) (fun p => ENNReal.ofReal p.2)
    (fun p => B ((x.apply p.1 u).settle)) (fun p => B' ((x.apply p.1 u).settle)) D hB
  have hstay : ENNReal.ofReal (Λ - rate (fun _ => R) x) * B x ≤
      ENNReal.ofReal (Λ - rate (fun _ => R) x) * (B' x + D) := mul_le_mul' le_rfl hB0
  have hnum : ((events (fun _ => R) x).map fun p => ENNReal.ofReal p.2 *
      B ((x.apply p.1 u).settle)).sum + ENNReal.ofReal (Λ - rate (fun _ => R) x) * B x ≤
      (((events (fun _ => R) x).map fun p => ENNReal.ofReal p.2 *
        B' ((x.apply p.1 u).settle)).sum + ENNReal.ofReal (Λ - rate (fun _ => R) x) * B' x) +
        D * ENNReal.ofReal Λ := by
    have hrate := sum_ofReal_rates hR x
    have hsplit : ENNReal.ofReal Λ = ENNReal.ofReal (rate (fun _ => R) x) +
        ENNReal.ofReal (Λ - rate (fun _ => R) x) := by
      rw [← ENNReal.ofReal_add (rate_nonneg_of (fun _ => hR) x) (sub_nonneg.2 hxΛ)]
      ring_nf
    calc _ ≤ ((events (fun _ => R) x).map fun p => ENNReal.ofReal p.2 *
          B' ((x.apply p.1 u).settle)).sum +
          D * ((events (fun _ => R) x).map fun p => ENNReal.ofReal p.2).sum +
          ENNReal.ofReal (Λ - rate (fun _ => R) x) * (B' x + D) := add_le_add hsum hstay
      _ = _ := by rw [hrate, hsplit]; ring
  calc _ ≤ E * (((((events (fun _ => R) x).map fun p => ENNReal.ofReal p.2 *
        B' ((x.apply p.1 u).settle)).sum + ENNReal.ofReal (Λ - rate (fun _ => R) x) * B' x) +
          D * ENNReal.ofReal Λ) / ENNReal.ofReal Λ) :=
        mul_le_mul' le_rfl (ENNReal.div_le_div_right hnum _)
    _ = _ := by
        rw [ENNReal.add_div, ENNReal.mul_div_cancel_right hΛ0 ENNReal.ofReal_ne_top, mul_add]

/-- **The killed functional of the root population is the root function of the chain**: a function
`Gc` of the configuration and the height, lumpable, with values in `[0, 1]`, equal to one once both
pairs have merged, with the first-step equation of the chain against the clock `Λ` above `t₀`, is
the killed functional there, when the killing contracts (`hq`) below the height `Tz` above which
the two agree (`hzero`). -/
theorem hudsonRoot_eq_of_firstStep [Nonempty X] {R : ℝ} (hR : 0 ≤ R) {ρ' : ℝ → ℝ}
    (hρ' : ∀ a b, IntervalIntegrable ρ' volume a b) (hρ0 : ∀ h, 0 ≤ ρ' h) {lam : ℝ}
    (hlam : 0 ≤ lam) {t₀ : ℝ} {Gc : Cfg → ℝ → ℝ} (hG : ∀ b t, 0 ≤ Gc b t ∧ Gc b t ≤ 1)
    (hlump : ∀ t, Lumpable fun b => Gc b t)
    (hmerged : ∀ b t, b 0 = b 1 → b 2 = b 3 → Gc b t = 1) {Λ : ℝ} (hΛ : 0 < Λ)
    (hΛs : ∀ s : State X 2, s.Valid → rate (fun _ => R) s ≤ Λ)
    (hstep : ∀ b t, t₀ ≤ t → ENNReal.ofReal (Gc b t) = ∫⁻ w,
      ENNReal.ofReal (Real.exp (-(lam * (apart univ b * ∫ h in t..t + w, ρ' h))) *
        jumpAvg univ R Λ (fun b' => Gc b' (t + w)) b) ∂expMeasure Λ)
    {Tz : WithTop ℝ}
    (hzero : ∀ s : State X 2, s.Valid → s.Covers univ → ∀ t, t₀ ≤ t → ¬ ((t : WithTop ℝ) < Tz) →
      hudsonRoot sp R lam univ ρ' (s, t) = ENNReal.ofReal (Gc (s.cfg sp) t))
    {q : ℝ≥0∞} (hq1 : q < 1)
    (hq : ∀ t, t₀ ≤ t → (t : WithTop ℝ) < Tz → ∀ k : ℕ, 1 ≤ k →
      ∫⁻ w, ENNReal.ofReal (Real.exp (-(lam * (k * ∫ h in t..t + w, ρ' h)))) *
        {w : ℝ | ((t + w : ℝ) : WithTop ℝ) < Tz}.indicator 1 w ∂expMeasure Λ ≤ q)
    {s : State X 2} (hs : s.Valid) (hcov : s.Covers univ) {t : ℝ} (ht₀ : t₀ ≤ t) :
    hudsonRoot sp R lam univ ρ' (s, t) = ENNReal.ofReal (Gc (s.cfg sp) t) := by
  by_cases htz : (t : WithTop ℝ) < Tz
  swap
  · exact hzero s hs hcov t ht₀ htz
  set HR := hudsonRoot sp R lam univ ρ'
  have := isProbabilityMeasure_expMeasure hΛ
  let K : State X 2 → ℝ → Prop := fun x t' =>
    x.Valid ∧ x.Covers univ ∧ t₀ ≤ t' ∧ (t' : WithTop ℝ) < Tz
  have hkill0 : ∀ b t' F, 0 ≤ rootKill sp univ ρ' b t' F := fun b t' F =>
    Finset.sum_nonneg fun a _ => intervalIntegral.integral_nonneg (le_max_left _ _)
      fun u _ => hρ0 u
  have hHR1 : ∀ x t', HR (x, t') ≤ 1 := by
    intro x t'
    refine (lintegral_mono fun ω => ?_).trans_eq (by rw [lintegral_const, measure_univ, one_mul])
    rw [ENNReal.ofReal_le_one, Real.exp_le_one_iff, neg_nonpos]
    exact mul_nonneg hlam (hkill0 _ _ _)
  -- both pairs merged: both sides are one
  have hboth : ∀ x t', x.Valid → apart univ (x.cfg sp) = 0 →
      HR (x, t') = ENNReal.ofReal (Gc (x.cfg sp) t') := by
    intro x t' hx hk
    have hall : ∀ a, x.cfg sp a = x.cfg sp (partner a) := by
      intro a
      by_contra h
      have : a ∈ univ.filter fun a => x.cfg sp a ≠ x.cfg sp (partner a) := by simp [h]
      rw [apart, Finset.card_eq_zero] at hk
      rw [hk] at this
      simp at this
    rw [hmerged _ _ (hall 0) (hall 2), ENNReal.ofReal_one]
    have h0 : ∀ ω, rootKill sp univ ρ' (x.cfg sp) t'
        (evPair (fun _ => R) ⊤ 0 1 (x, t') ω) = 0 := by
      intro ω
      unfold rootKill
      rw [Finset.filter_false_of_mem fun a _ => not_not.2 (hall a), Finset.sum_empty]
    simp only [HR, hudsonRoot, h0, mul_zero, neg_zero, Real.exp_zero, ENNReal.ofReal_one,
      lintegral_const, measure_univ, mul_one]
  set D₁ := ⨆ (x : State X 2) (t' : ℝ) (_ : K x t'),
    (HR (x, t') - ENNReal.ofReal (Gc (x.cfg sp) t')) with hD₁
  set D₂ := ⨆ (x : State X 2) (t' : ℝ) (_ : K x t'),
    (ENNReal.ofReal (Gc (x.cfg sp) t') - HR (x, t')) with hD₂
  have hle₁ : ∀ x t', K x t' → HR (x, t') ≤ ENNReal.ofReal (Gc (x.cfg sp) t') + D₁ := by
    intro x t' hk
    rw [add_comm]
    exact tsub_le_iff_right.1 (le_iSup_of_le x (le_iSup_of_le t'
      (le_iSup (f := fun (_ : K x t') => _) hk)))
  have hle₂ : ∀ x t', K x t' → ENNReal.ofReal (Gc (x.cfg sp) t') ≤ HR (x, t') + D₂ := by
    intro x t' hk
    rw [add_comm]
    exact tsub_le_iff_right.1 (le_iSup_of_le x (le_iSup_of_le t'
      (le_iSup (f := fun (_ : K x t') => _) hk)))
  -- the bounds at the heights above `t₀`, zero above `Tz`
  have hB₁ : ∀ y u, y.Valid → y.Covers univ → t₀ ≤ u →
      HR (y, u) ≤ ENNReal.ofReal (Gc (y.cfg sp) u) +
        D₁ * {u : ℝ | (u : WithTop ℝ) < Tz}.indicator 1 u := by
    intro y u hy hyc hu
    by_cases hut : (u : WithTop ℝ) < Tz
    · rw [Set.indicator_of_mem (show u ∈ {u : ℝ | (u : WithTop ℝ) < Tz} from hut), Pi.one_apply,
        mul_one]
      exact hle₁ y u ⟨hy, hyc, hu, hut⟩
    · rw [hzero y hy hyc u hu hut]
      exact le_self_add
  have hB₂ : ∀ y u, y.Valid → y.Covers univ → t₀ ≤ u →
      ENNReal.ofReal (Gc (y.cfg sp) u) ≤ HR (y, u) +
        D₂ * {u : ℝ | (u : WithTop ℝ) < Tz}.indicator 1 u := by
    intro y u hy hyc hu
    by_cases hut : (u : WithTop ℝ) < Tz
    · rw [Set.indicator_of_mem (show u ∈ {u : ℝ | (u : WithTop ℝ) < Tz} from hut), Pi.one_apply,
        mul_one]
      exact hle₂ y u ⟨hy, hyc, hu, hut⟩
    · rw [hzero y hy hyc u hu hut]
      exact le_self_add
  -- the chain integrand through the events
  have hjump : ∀ x t', x.Valid → x.Covers univ → ∀ w,
      ENNReal.ofReal (Real.exp (-(lam * (apart univ (x.cfg sp) * ∫ h in t'..t' + w, ρ' h))) *
        jumpAvg univ R Λ (fun b' => Gc b' (t' + w)) (x.cfg sp)) =
      ENNReal.ofReal (Real.exp (-(lam * ((univ.filter fun a => x.cfg sp a ≠
          x.cfg sp (partner a)).card * ∫ h in t'..t' + w, ρ' h)))) *
        ((((events (fun _ => R) x).map fun p => ENNReal.ofReal p.2 *
          ENNReal.ofReal (Gc (((x.apply p.1 (t' + w)).settle).cfg sp) (t' + w))).sum +
          ENNReal.ofReal (Λ - rate (fun _ => R) x) * ENNReal.ofReal (Gc (x.cfg sp) (t' + w))) /
            ENNReal.ofReal Λ) := by
    intro x t' hx hxc w
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le,
      State.ofReal_jumpAvg_root hR hx hxc hΛ (hΛs x hx) (t' + w)
        (Q := fun b' => Gc b' (t' + w)) (fun b' => (hG _ _).1) (hlump (t' + w))]
    rfl
  have hEm : ∀ (t' : ℝ) (k : ℕ), Measurable fun w : ℝ =>
      ENNReal.ofReal (Real.exp (-(lam * (k * ∫ h in t'..t' + w, ρ' h)))) :=
    fun t' k => ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (((((intervalIntegral.continuous_primitive hρ' t').measurable.comp
        (measurable_const_add t')).const_mul _).const_mul _).neg))
  have hIm : ∀ t', Measurable fun w : ℝ =>
      {w : ℝ | ((t' + w : ℝ) : WithTop ℝ) < Tz}.indicator (1 : ℝ → ℝ≥0∞) w :=
    fun t' => Measurable.indicator measurable_const
      (measurableSet_coe_lt_top (measurable_const_add t') _)
  have hind : ∀ t' w : ℝ, {u : ℝ | (u : WithTop ℝ) < Tz}.indicator (1 : ℝ → ℝ≥0∞) (t' + w) =
      {w : ℝ | ((t' + w : ℝ) : WithTop ℝ) < Tz}.indicator 1 w := by
    intro t' w
    simp only [Set.indicator, Set.mem_ofPred_eq, Pi.one_apply]
  -- the comparison of the two first steps, in either direction
  have hcomp : ∀ x t', K x t' → ¬ apart univ (x.cfg sp) = 0 → ∀ (D : ℝ≥0∞)
      (B B' : State X 2 → ℝ → ℝ≥0∞),
      (∀ y u, y.Valid → y.Covers univ → t₀ ≤ u →
        B y u ≤ B' y u + D * {u : ℝ | (u : WithTop ℝ) < Tz}.indicator 1 u) →
      ∫⁻ w, ENNReal.ofReal (Real.exp (-(lam * ((univ.filter fun a => x.cfg sp a ≠
          x.cfg sp (partner a)).card * ∫ h in t'..t' + w, ρ' h)))) *
        ((((events (fun _ => R) x).map fun p => ENNReal.ofReal p.2 *
          B ((x.apply p.1 (t' + w)).settle) (t' + w)).sum +
          ENNReal.ofReal (Λ - rate (fun _ => R) x) * B x (t' + w)) / ENNReal.ofReal Λ)
          ∂expMeasure Λ ≤
      ∫⁻ w, ENNReal.ofReal (Real.exp (-(lam * ((univ.filter fun a => x.cfg sp a ≠
          x.cfg sp (partner a)).card * ∫ h in t'..t' + w, ρ' h)))) *
        ((((events (fun _ => R) x).map fun p => ENNReal.ofReal p.2 *
          B' ((x.apply p.1 (t' + w)).settle) (t' + w)).sum +
          ENNReal.ofReal (Λ - rate (fun _ => R) x) * B' x (t' + w)) / ENNReal.ofReal Λ)
          ∂expMeasure Λ + q * D := by
    intro x t' hk hk0 D B B' hB
    obtain ⟨hx, hxc, ht0', ht'⟩ := hk
    set k : ℕ := (univ.filter fun a => x.cfg sp a ≠ x.cfg sp (partner a)).card with hk
    have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 hk0
    have hm1 : Measurable fun w : ℝ =>
        ENNReal.ofReal (Real.exp (-(lam * (k * ∫ h in t'..t' + w, ρ' h)))) *
          {w : ℝ | ((t' + w : ℝ) : WithTop ℝ) < Tz}.indicator 1 w := (hEm t' k).mul (hIm t')
    calc _ ≤ ∫⁻ w, (ENNReal.ofReal (Real.exp (-(lam * (k * ∫ h in t'..t' + w, ρ' h)))) *
          ((((events (fun _ => R) x).map fun p => ENNReal.ofReal p.2 *
            B' ((x.apply p.1 (t' + w)).settle) (t' + w)).sum +
            ENNReal.ofReal (Λ - rate (fun _ => R) x) * B' x (t' + w)) / ENNReal.ofReal Λ) +
          D * (ENNReal.ofReal (Real.exp (-(lam * (k * ∫ h in t'..t' + w, ρ' h)))) *
            {w : ℝ | ((t' + w : ℝ) : WithTop ℝ) < Tz}.indicator 1 w)) ∂expMeasure Λ := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_nonneg_expMeasure Λ] with w hw
          have hcmp := firstStep_cmp hR x hΛ (hΛs x hx) (t' + w)
            (ENNReal.ofReal (Real.exp (-(lam * (k * ∫ h in t'..t' + w, ρ' h)))))
            (D * {u : ℝ | (u : WithTop ℝ) < Tz}.indicator 1 (t' + w))
            (fun y => B y (t' + w)) (fun y => B' y (t' + w))
            (fun p hp => by
              have he : x.IsEvent p.1 := isEvent_of_mem_events (List.mem_map_of_mem hp)
              exact hB _ _ (hx.apply_settle he _) (hxc.apply_settle he _) (by linarith))
            (hB x (t' + w) hx hxc (by linarith))
          refine hcmp.trans (le_of_eq ?_)
          rw [hind]
          ring
      _ = (∫⁻ w, ENNReal.ofReal (Real.exp (-(lam * (k * ∫ h in t'..t' + w, ρ' h)))) *
          ((((events (fun _ => R) x).map fun p => ENNReal.ofReal p.2 *
            B' ((x.apply p.1 (t' + w)).settle) (t' + w)).sum +
            ENNReal.ofReal (Λ - rate (fun _ => R) x) * B' x (t' + w)) / ENNReal.ofReal Λ)
            ∂expMeasure Λ) +
          D * ∫⁻ w, ENNReal.ofReal (Real.exp (-(lam * (k * ∫ h in t'..t' + w, ρ' h)))) *
            {w : ℝ | ((t' + w : ℝ) : WithTop ℝ) < Tz}.indicator 1 w ∂expMeasure Λ := by
          rw [← lintegral_const_mul D hm1]
          exact lintegral_add_right _ (hm1.const_mul D)
      _ ≤ _ := add_le_add le_rfl (by
          rw [mul_comm]
          exact mul_le_mul' (hq t' ht0' ht' k hk1) le_rfl)
  have hstep₁ : ∀ x t', K x t' → HR (x, t') ≤ ENNReal.ofReal (Gc (x.cfg sp) t') + q * D₁ := by
    intro x t' hk
    obtain ⟨hx, hxc, ht0', ht'⟩ := hk
    by_cases hk0 : apart univ (x.cfg sp) = 0
    · rw [hboth x t' hx hk0]
      exact le_self_add
    rw [show HR (x, t') = hudsonRoot sp R lam univ ρ' (x, t') from rfl,
      hudsonRoot_firstStep (sp := sp) hR hρ' lam hx hxc hΛ (hΛs x hx) t',
      hstep (x.cfg sp) t' ht0', lintegral_congr fun w => hjump x t' hx hxc w]
    exact hcomp x t' ⟨hx, hxc, ht0', ht'⟩ hk0 D₁ (fun y u => HR (y, u))
      (fun y u => ENNReal.ofReal (Gc (y.cfg sp) u)) hB₁
  have hstep₂ : ∀ x t', K x t' → ENNReal.ofReal (Gc (x.cfg sp) t') ≤ HR (x, t') + q * D₂ := by
    intro x t' hk
    obtain ⟨hx, hxc, ht0', ht'⟩ := hk
    by_cases hk0 : apart univ (x.cfg sp) = 0
    · rw [hboth x t' hx hk0]
      exact le_self_add
    rw [show HR (x, t') = hudsonRoot sp R lam univ ρ' (x, t') from rfl,
      hudsonRoot_firstStep (sp := sp) hR hρ' lam hx hxc hΛ (hΛs x hx) t',
      hstep (x.cfg sp) t' ht0', lintegral_congr fun w => hjump x t' hx hxc w]
    exact hcomp x t' ⟨hx, hxc, ht0', ht'⟩ hk0 D₂ (fun y u => ENNReal.ofReal (Gc (y.cfg sp) u))
      (fun y u => HR (y, u)) hB₂
  have hD₁q : D₁ ≤ q * D₁ := iSup₂_le fun x t' => iSup_le fun hk =>
    tsub_le_iff_left.2 (hstep₁ x t' hk)
  have hD₂q : D₂ ≤ q * D₂ := iSup₂_le fun x t' => iSup_le fun hk =>
    tsub_le_iff_left.2 (hstep₂ x t' hk)
  have hD₁top : D₁ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    (iSup₂_le fun x t' => iSup_le fun _ => tsub_le_self.trans (hHR1 x t'))
  have hD₂top : D₂ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    (iSup₂_le fun x t' => iSup_le fun _ => tsub_le_self.trans
      (ENNReal.ofReal_le_one.2 (hG _ _).2))
  have h1 := hle₁ s t ⟨hs, hcov, ht₀, htz⟩
  have h2 := hle₂ s t ⟨hs, hcov, ht₀, htz⟩
  rw [hudson_eq_zero_of_le_mul hD₁top hq1 hD₁q, add_zero] at h1
  rw [hudson_eq_zero_of_le_mul hD₂top hq1 hD₂q, add_zero] at h2
  exact le_antisymm h1 h2

end Caster.Hudson
