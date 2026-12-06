module

public import Caster.Hudson.PairUnit.Operators

/-!
# Lemma C: a pair of atoms on its own

In the chain of a pair unit (`supp:hudson`), from any configuration in which two partner atoms are
on different lineages, the two lineages meet at rate `1` while both are in the population, and no
recombination brings them together or apart: the event "the pair has merged" is a Markov chain on
its own (lumpability), whatever the recombination rate and wherever the other atoms are.

* `Inv A b`: canonical labels, and the lineages inside or outside the population of `A`; the events
  keep it (`EvClosed`, `evClosed_inv`).
* `kernel_congr`, `iter_congr`, `segOp_congr`: the transfers from a closed set read the functions on
  it only; `segOp_agree`: kernels that kill the same atoms on a closed set have the same transfers
  there.
* `kernel_lump1`, `kernel_lump2` (Lemma C): when the killed atoms are those of one pair, the kernel
  of a function of the status of that pair is the kernel `lumpK` of the two-state chain
  (apart, merged), with merging rate `1` when both atoms are active and `0` otherwise.
-/

@[expose] public noncomputable section

open Finset

namespace Caster.Hudson.PairUnit

/-! ### Invariant configurations -/

/-- Canonical labels, and the lineages inside or outside the population of `A`. -/
def Inv (A : Finset (Fin 4)) (b : Cfg) : Prop := Canonical b ∧ Closed A b

/-- A set of configurations closed under the events of the population of `A`. -/
def EvClosed (A : Finset (Fin 4)) (S : Cfg → Prop) : Prop :=
  ∀ b, S b → (∀ p ∈ mergePairs A b, S (mergeCfg b p)) ∧
    (∀ l ∈ splitLabels A b, S (splitCfg b l))

theorem mem_mergePairs {A : Finset (Fin 4)} {b : Cfg} {p : Fin 4 × Fin 4} :
    p ∈ mergePairs A b ↔ p.1 < p.2 ∧ b p.1 = p.1 ∧ b p.2 = p.2 ∧ p.1 ∈ A ∧ p.2 ∈ A := by
  simp [mergePairs]

theorem mem_splitLabels {A : Finset (Fin 4)} {b : Cfg} {l : Fin 4} :
    l ∈ splitLabels A b ↔ l < 2 ∧ b l = l ∧ l ∈ A ∧ (b 2 = l ∨ b 3 = l) := by
  simp [splitLabels]

theorem inv_merge {A : Finset (Fin 4)} {b : Cfg} (hb : Inv A b) {p : Fin 4 × Fin 4}
    (hp : p ∈ mergePairs A b) : Inv A (mergeCfg b p) := by
  obtain ⟨hlt, h1, h2, hA1, hA2⟩ := mem_mergePairs.1 hp
  obtain ⟨hc, hcl⟩ := hb
  have hne : p.1 ≠ p.2 := ne_of_lt hlt
  have key : ∀ i, mergeCfg b p i = if b i = p.2 then p.1 else b i := fun _ => rfl
  have hfix : ∀ j, b j = j → j ≠ p.2 → mergeCfg b p j = j := fun j hj hj2 => by
    rw [key, hj]; simp [hj2]
  refine ⟨fun i => ?_, fun i => ?_⟩
  · by_cases hi : b i = p.2
    · have e : mergeCfg b p i = p.1 := by rw [key]; simp [hi]
      rw [e, hfix p.1 h1 hne]
      exact ⟨(hlt.trans_le (hi ▸ (hc i).1)).le, rfl⟩
    · have e : mergeCfg b p i = b i := by rw [key]; simp [hi]
      rw [e, hfix (b i) (hc i).2 hi]
      exact ⟨(hc i).1, rfl⟩
  · by_cases hi : b i = p.2
    · have e : mergeCfg b p i = p.1 := by rw [key]; simp [hi]
      rw [e]
      exact ⟨fun _ => (hcl i).1 (hi ▸ hA2), fun _ => hA1⟩
    · have e : mergeCfg b p i = b i := by rw [key]; simp [hi]
      rw [e]
      exact hcl i

/-- The label of the new lineage of a recombination. -/
theorem split_new {b : Cfg} {l : Fin 4} (hl : b 2 = l ∨ b 3 = l) :
    b (if b 2 = l then 2 else 3) = l := by
  split_ifs with h
  · exact h
  · exact hl.resolve_left h

private theorem fin_three_le {i : Fin 4} (h1 : 2 ≤ i) (h2 : i ≠ 2) : 3 ≤ i := by
  revert i; decide

theorem inv_split {A : Finset (Fin 4)} {b : Cfg} (hb : Inv A b) {l : Fin 4}
    (hl : l ∈ splitLabels A b) : Inv A (splitCfg b l) := by
  obtain ⟨hl2, hll, hlA, hmix⟩ := mem_splitLabels.1 hl
  obtain ⟨hc, hcl⟩ := hb
  set s : Fin 4 := if b 2 = l then 2 else 3 with hs
  have hbs : b s = l := split_new hmix
  have hs2 : 2 ≤ s := by rw [hs]; split_ifs <;> decide
  have key : ∀ i, splitCfg b l i = if 2 ≤ i ∧ b i = l then s else b i := fun _ => rfl
  have hsfix : splitCfg b l s = s := by rw [key]; simp [hs2, hbs]
  have hother : ∀ j, b j = j → ¬ (2 ≤ j ∧ b j = l) := by
    rintro j hj ⟨h2, h3⟩
    rw [hj] at h3
    rw [h3] at h2
    exact absurd (lt_of_lt_of_le hl2 h2) (lt_irrefl _)
  refine ⟨fun i => ?_, fun i => ?_⟩
  · by_cases hi : 2 ≤ i ∧ b i = l
    · have e : splitCfg b l i = s := by rw [key]; simp [hi]
      rw [e, hsfix]
      refine ⟨?_, rfl⟩
      rw [hs]
      split_ifs with h2
      · exact hi.1
      · exact fin_three_le hi.1 fun e => h2 (e ▸ hi.2)
    · have e : splitCfg b l i = b i := by rw [key]; simp [hi]
      have e' : splitCfg b l (b i) = b i := by
        rw [key, ite_eq_right (hother (b i) (hc i).2), (hc i).2]
      rw [e, e']
      exact ⟨(hc i).1, rfl⟩
  · by_cases hi : 2 ≤ i ∧ b i = l
    · have e : splitCfg b l i = s := by rw [key]; simp [hi]
      rw [e]
      exact ⟨fun _ => (hcl i).1 (hi.2 ▸ hlA), fun _ => (hcl s).1 (hbs ▸ hlA)⟩
    · have e : splitCfg b l i = b i := by rw [key]; simp [hi]
      rw [e]
      exact hcl i

theorem evClosed_inv (A : Finset (Fin 4)) : EvClosed A (Inv A) :=
  fun _ hb => ⟨fun _ hp => inv_merge hb hp, fun _ hl => inv_split hb hl⟩

theorem EvClosed.and {A : Finset (Fin 4)} {S T : Cfg → Prop} (hS : EvClosed A S)
    (hT : EvClosed A T) : EvClosed A fun b => S b ∧ T b :=
  fun b hb => ⟨fun p hp => ⟨(hS b hb.1).1 p hp, (hT b hb.2).1 p hp⟩,
    fun l hl => ⟨(hS b hb.1).2 l hl, (hT b hb.2).2 l hl⟩⟩

/-- A recombination does not move the atoms of the first site. -/
theorem split_fst {b : Cfg} {l : Fin 4} : splitCfg b l 0 = b 0 ∧ splitCfg b l 1 = b 1 :=
  ⟨ite_eq_right fun h => absurd h.1 (by decide), ite_eq_right fun h => absurd h.1 (by decide)⟩

/-- A recombination moves the two atoms of the second site alike. -/
theorem split_snd {b : Cfg} {l : Fin 4} (h : b 2 = b 3) : splitCfg b l 2 = splitCfg b l 3 := by
  unfold splitCfg
  rw [← h]
  have h2 : (2 : Fin 4) ≤ 2 := le_rfl
  have h3 : (2 : Fin 4) ≤ 3 := by decide
  simp only [h2, h3, true_and]

/-- The first pair stays merged. -/
theorem evClosed_merged1 (A : Finset (Fin 4)) : EvClosed A fun b => b 0 = b 1 := by
  intro b (hb : b 0 = b 1)
  refine ⟨fun p _ => ?_, fun l _ => ?_⟩
  · show mergeCfg b p 0 = mergeCfg b p 1
    simp only [mergeCfg, hb]
  · show splitCfg b l 0 = splitCfg b l 1
    rw [split_fst.1, split_fst.2, hb]

/-- The second pair stays merged. -/
theorem evClosed_merged2 (A : Finset (Fin 4)) : EvClosed A fun b => b 2 = b 3 := by
  intro b (hb : b 2 = b 3)
  refine ⟨fun p _ => ?_, fun l _ => ?_⟩
  · show mergeCfg b p 2 = mergeCfg b p 3
    simp only [mergeCfg, hb]
  · show splitCfg b l 2 = splitCfg b l 3
    exact split_snd hb

/-- The atoms of the first pair merged: they are not counted apart. -/
theorem apart_of_merged1 {z : Cfg} (h : z 0 = z 1) {K K' : Finset (Fin 4)}
    (hK : K \ {0, 1} = K') : apart K z = apart K' z := by
  subst hK
  unfold apart
  congr 1
  ext i
  simp only [mem_filter, mem_sdiff, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hi, hne⟩
    refine ⟨⟨hi, ?_⟩, hne⟩
    rintro (rfl | rfl)
    · exact hne (by simp [partner, h])
    · exact hne (by simp [partner, h])
  · rintro ⟨⟨hi, -⟩, hne⟩
    exact ⟨hi, hne⟩

/-- The atoms of the second pair merged. -/
theorem apart_of_merged2 {z : Cfg} (h : z 2 = z 3) {K K' : Finset (Fin 4)}
    (hK : K \ {2, 3} = K') : apart K z = apart K' z := by
  subst hK
  unfold apart
  congr 1
  ext i
  simp only [mem_filter, mem_sdiff, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hi, hne⟩
    refine ⟨⟨hi, ?_⟩, hne⟩
    rintro (rfl | rfl)
    · exact hne (by simp [partner, h])
    · exact hne (by simp [partner, h])
  · rintro ⟨⟨hi, -⟩, hne⟩
    exact ⟨hi, hne⟩

/-! ### Transfers read the functions on closed sets -/

section Congr

variable {A K : Finset (Fin 4)} {R c x : ℝ} {S : Cfg → Prop}

theorem kernel_congr (hS : EvClosed A S) {f g : Cfg → ℝ} (hfg : ∀ b, S b → f b = g b) {b : Cfg}
    (hb : S b) : kernel A K R c f b = kernel A K R c g b := by
  simp only [kernel_eq, hfg b hb]
  congr 3
  · exact sum_congr rfl fun p hp => hfg _ ((hS b hb).1 p hp)
  · rw [sum_congr rfl fun l hl => hfg _ ((hS b hb).2 l hl)]

theorem iter_congr (hS : EvClosed A S) {f g : Cfg → ℝ} (hfg : ∀ b, S b → f b = g b) (n : ℕ)
    {b : Cfg} (hb : S b) : (kernel A K R c)^[n] f b = (kernel A K R c)^[n] g b := by
  induction n generalizing b with
  | zero => exact hfg b hb
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact kernel_congr hS (fun b hb => ih hb) hb

theorem segOp_congr (hS : EvClosed A S) {f g : Cfg → ℝ} (hfg : ∀ b, S b → f b = g b) {b : Cfg}
    (hb : S b) : segOp A K R c x f b = segOp A K R c x g b := by
  unfold segOp
  exact tsum_congr fun n => by rw [iter_congr hS hfg n hb]

/-- Kernels killing the same number of atoms on a closed set agree there. -/
theorem iter_agree {K' : Finset (Fin 4)} (hS : EvClosed A S)
    (hK : ∀ b, S b → apart K b = apart K' b) (f : Cfg → ℝ) (n : ℕ) {b : Cfg} (hb : S b) :
    (kernel A K R c)^[n] f b = (kernel A K' R c)^[n] f b := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [kernel_congr (K := K) hS (g := (kernel A K' R c)^[n] f) (fun b hb => ih hb) hb]
    simp only [kernel_eq, totRate, hK b hb]

theorem segOp_agree {K' : Finset (Fin 4)} (hS : EvClosed A S)
    (hK : ∀ b, S b → apart K b = apart K' b) (f : Cfg → ℝ) {b : Cfg} (hb : S b) :
    segOp A K R c x f b = segOp A K' R c x f b := by
  unfold segOp
  exact tsum_congr fun n => by rw [iter_agree hS hK f n hb]

end Congr

/-! ### Lemma C: the status of one pair -/

/-- The lumped kernel of a pair of atoms: from `false` (apart) to `true` (merged) with
probability `m / Λ`, killed with probability `k / Λ`; `true` is absorbing and not killed. -/
def lumpK (m k Λ : ℝ) (g : Bool → ℝ) : Bool → ℝ :=
  fun s => if s then g true else (1 - (m + k) / Λ) * g false + m / Λ * g true

/-- The status of the first pair. -/
def st1 (b : Cfg) : Bool := decide (b 0 = b 1)

/-- The status of the second pair. -/
def st2 (b : Cfg) : Bool := decide (b 2 = b 3)

/-- A merge joins two atoms on different lineages exactly when it merges their two lineages. -/
private theorem merge_join_iff : ∀ u v p₁ p₂ : Fin 4, u ≠ v → p₁ < p₂ →
    ((if u = p₂ then p₁ else u) = (if v = p₂ then p₁ else v) ↔
      (p₁ = min u v ∧ p₂ = max u v)) := by decide

/-- A recombination keeps two atoms of the second site on different lineages. -/
private theorem split_apart : ∀ u v l : Fin 4, l < 2 → (v = 2 → u = 2) → u ≤ 2 → u ≠ v →
    (if u = l then (if u = l then (2 : Fin 4) else 3) else u) ≠
      (if v = l then (if u = l then (2 : Fin 4) else 3) else v) := by decide

/-- The merges that join the atoms `u`, `v` of a pair. -/
private theorem sum_merge_status {A : Finset (Fin 4)} {b : Cfg} (hb : Inv A b) {u v : Fin 4}
    (huv : b u ≠ b v) (g : Bool → ℝ) :
    ∑ p ∈ mergePairs A b, g (decide (mergeCfg b p u = mergeCfg b p v)) =
      (mergePairs A b).card * g false +
        (if u ∈ A ∧ v ∈ A then g true - g false else 0) := by
  set q : Fin 4 × Fin 4 := (min (b u) (b v), max (b u) (b v))
  have hterm : ∀ p ∈ mergePairs A b, g (decide (mergeCfg b p u = mergeCfg b p v)) =
      g false + (if p = q then g true - g false else 0) := by
    intro p hp
    have hp' := mem_mergePairs.1 hp
    have hiff := merge_join_iff (b u) (b v) p.1 p.2 huv hp'.1
    have e : (mergeCfg b p u = mergeCfg b p v) ↔ p = q := by
      show (if b u = p.2 then p.1 else b u) = (if b v = p.2 then p.1 else b v) ↔ p = q
      rw [hiff, Prod.ext_iff]
    by_cases h : p = q
    · rw [show decide (mergeCfg b p u = mergeCfg b p v) = true from decide_eq_true (e.2 h)]
      simp [h]
    · have h' : ¬ mergeCfg b p u = mergeCfg b p v := fun h' => h (e.1 h')
      simp [h', h]
  rw [sum_congr rfl hterm, sum_add_distrib, sum_const, nsmul_eq_mul, sum_ite_eq']
  congr 1
  have hq : q ∈ mergePairs A b ↔ u ∈ A ∧ v ∈ A := by
    rw [mem_mergePairs, ← hb.2 u, ← hb.2 v]
    rcases le_total (b u) (b v) with e | e
    · have e' : b u < b v := lt_of_le_of_ne e huv
      simp only [q, min_eq_left e, max_eq_right e, (hb.1 u).2, (hb.1 v).2, e', true_and]
    · have e' : b v < b u := lt_of_le_of_ne e (Ne.symm huv)
      simp only [q, min_eq_right e, max_eq_left e, (hb.1 u).2, (hb.1 v).2, e', true_and]
      exact and_comm
  by_cases h : u ∈ A ∧ v ∈ A
  · rw [ite_eq_left (hq.2 h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (hq.1 h')), ite_eq_right h]

/-- **Lemma C for the second pair**: with the killed atoms among `2, 3`, the kernel of a function
of the status of the second pair is the lumped kernel, whatever `R` and the other atoms. -/
theorem kernel_lump2 {A K : Finset (Fin 4)} (hK : K ⊆ {2, 3}) {R c : ℝ} {b : Cfg} (hb : Inv A b)
    (g : Bool → ℝ) :
    kernel A K R c (fun b => g (st2 b)) b =
      lumpK (if (2 : Fin 4) ∈ A ∧ (3 : Fin 4) ∈ A then 1 else 0) (c * K.card) (unifRate R c) g
        (st2 b) := by
  have hsplit : ∀ l ∈ splitLabels A b, st2 (splitCfg b l) = st2 b := by
    intro l hl
    obtain ⟨hl2, -, -, -⟩ := mem_splitLabels.1 hl
    simp only [st2, splitCfg, show (2 : Fin 4) ≤ 2 from le_rfl, show (2 : Fin 4) ≤ 3 by decide,
      true_and]
    by_cases h : b 2 = b 3
    · simp [h]
    · have hv : b 3 = 2 → b 2 = 2 := fun e => by
        have := (hb.1 3).2
        rw [e] at this
        exact this
      rw [decide_eq_false (split_apart (b 2) (b 3) l hl2 hv (hb.1 2).1 h), decide_eq_false h]
  simp only [kernel_eq, totRate, lumpK]
  rw [sum_congr rfl fun l hl => congrArg g (hsplit l hl)]
  by_cases h : b 2 = b 3
  · have hst : st2 b = true := decide_eq_true h
    have hmerge : ∀ p ∈ mergePairs A b, st2 (mergeCfg b p) = true := fun p _ =>
      decide_eq_true (by simp only [mergeCfg, h])
    rw [sum_congr rfl fun p hp => congrArg g (hmerge p hp)]
    have hap : apart K b = 0 := by
      rw [apart, card_eq_zero, filter_eq_empty_iff]
      intro i hi
      have : i = 2 ∨ i = 3 := by simpa using hK hi
      rcases this with rfl | rfl <;> simp [partner, h]
    rw [hst, hap, ite_eq_left rfl]
    simp only [sum_const, nsmul_eq_mul, Nat.cast_zero, mul_zero, add_zero]
    have hu : unifRate R c ≠ 0 ∨ unifRate R c = 0 := ne_or_eq _ _
    rcases hu with hu | hu
    · field_simp
      ring
    · simp [hu]
  · have hst : st2 b = false := decide_eq_false h
    have e2 : ∀ p ∈ mergePairs A b, st2 (mergeCfg b p) =
        decide (mergeCfg b p 2 = mergeCfg b p 3) := fun p _ => rfl
    rw [hst, sum_congr rfl fun p hp => congrArg g (e2 p hp), sum_merge_status hb h g]
    have hap : apart K b = K.card := by
      rw [apart, filter_true_of_mem]
      intro i hi
      have : i = 2 ∨ i = 3 := by simpa using hK hi
      rcases this with rfl | rfl
      · simp only [partner]; exact h
      · simp only [partner]; exact Ne.symm h
    rw [hap]
    simp only [sum_const, nsmul_eq_mul]
    split_ifs <;> (try contradiction) <;> ring

/-- **Lemma C for the first pair**. -/
theorem kernel_lump1 {A K : Finset (Fin 4)} (hK : K ⊆ {0, 1}) {R c : ℝ} {b : Cfg} (hb : Inv A b)
    (g : Bool → ℝ) :
    kernel A K R c (fun b => g (st1 b)) b =
      lumpK (if (0 : Fin 4) ∈ A ∧ (1 : Fin 4) ∈ A then 1 else 0) (c * K.card) (unifRate R c) g
        (st1 b) := by
  have hsplit : ∀ l ∈ splitLabels A b, st1 (splitCfg b l) = st1 b := by
    intro l _
    simp only [st1, split_fst.1, split_fst.2]
  simp only [kernel_eq, totRate, lumpK]
  rw [sum_congr rfl fun l hl => congrArg g (hsplit l hl)]
  by_cases h : b 0 = b 1
  · have hst : st1 b = true := decide_eq_true h
    have hmerge : ∀ p ∈ mergePairs A b, st1 (mergeCfg b p) = true := fun p _ =>
      decide_eq_true (by simp only [mergeCfg, h])
    rw [sum_congr rfl fun p hp => congrArg g (hmerge p hp)]
    have hap : apart K b = 0 := by
      rw [apart, card_eq_zero, filter_eq_empty_iff]
      intro i hi
      have : i = 0 ∨ i = 1 := by simpa using hK hi
      rcases this with rfl | rfl <;> simp [partner, h]
    rw [hst, hap, ite_eq_left rfl]
    simp only [sum_const, nsmul_eq_mul, Nat.cast_zero, mul_zero, add_zero]
    have hu : unifRate R c ≠ 0 ∨ unifRate R c = 0 := ne_or_eq _ _
    rcases hu with hu | hu
    · field_simp
      ring
    · simp [hu]
  · have hst : st1 b = false := decide_eq_false h
    rw [hst]
    have e1 : ∀ p ∈ mergePairs A b, st1 (mergeCfg b p) =
        decide (mergeCfg b p 0 = mergeCfg b p 1) := fun p _ => rfl
    rw [sum_congr rfl fun p hp => congrArg g (e1 p hp), sum_merge_status hb h g]
    have hap : apart K b = K.card := by
      rw [apart, filter_true_of_mem]
      intro i hi
      have : i = 0 ∨ i = 1 := by simpa using hK hi
      rcases this with rfl | rfl
      · simp only [partner]; exact h
      · simp only [partner]; exact Ne.symm h
    rw [hap]
    simp only [sum_const, nsmul_eq_mul]
    split_ifs <;> (try contradiction) <;> ring

end Caster.Hudson.PairUnit
