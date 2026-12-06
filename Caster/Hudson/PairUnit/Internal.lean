module

public import Caster.Hudson.PairUnit.Lumped

/-!
# Lemma D: the populations below the top of the internal edge

In the chain of a pair unit (`supp:hudson`), the populations of the quartet's internal edge move
two atoms each.

* **The true topology** (`popOpK_true01`, `popOpK_true23`, `true01_init`, …): the two atoms are
  partners. From the configuration where they are apart, the transfer of `f` is
  `α f(apart) + β f(merged)`, with `(α, β) = pairCoeffs lam ss`: they stay apart with probability
  `p0 = e^{-x}` and the killing `e^{-κ}` (`pairCoeffs_fst`), and once merged they are no longer
  killed.
* **An alternative** (`alt_bound`, `alt02_init`, `alt13_init`, `alt13_l02`): the two atoms are of
  different sites; they link and unlink but never merge a pair, so the killing below `τ*` is
  `e^{-κ}` whatever happens, and they are apart at the top with probability at least `p0`. For a
  function at most `M` on the two configurations, the transfer at the apart one is at most
  `e^{-κ} (M + (f(apart) - M) p0)`.
-/

@[expose] public noncomputable section

open Finset

namespace Caster.Hudson.PairUnit

/-! ### The configurations of the quartet -/

/-- The first pair merged. -/
def m01 : Cfg := ![0, 0, 2, 3]
/-- The second pair merged. -/
def m23 : Cfg := ![0, 1, 2, 2]
/-- Both pairs merged. -/
def m0123 : Cfg := ![0, 0, 2, 2]
/-- The atoms `0` and `2` linked. -/
def l02 : Cfg := ![0, 1, 0, 3]
/-- The atoms `1` and `3` linked. -/
def l13 : Cfg := ![0, 1, 2, 1]
/-- The atoms `0, 2` and `1, 3` linked. -/
def l0213 : Cfg := ![0, 1, 0, 1]

/-! ### The coefficients of a pair -/

theorem segLength_cons (s : Seg) (ss : List Seg) : segLength (s :: ss) = s.1 + segLength ss := by
  simp [segLength]

theorem segSU_cons (s : Seg) (ss : List Seg) : segSU (s :: ss) = s.1 * s.2 + segSU ss := by
  simp [segSU]

/-- **The pair stays apart** with probability `e^{-x}`, killed throughout. -/
theorem pairCoeffs_fst (lam : ℝ) :
    ∀ ss : List Seg, (pairCoeffs lam ss).1 =
      Real.exp (-(2 * lam) * segSU ss) * Real.exp (-segLength ss)
  | [] => by simp [pairCoeffs, segSU, segLength]
  | s :: ss => by
    simp only [pairCoeffs, pairCoeffs_fst lam ss, segSU_cons, segLength_cons]
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring

theorem lumpPop_one (lam : ℝ) :
    ∀ (ss : List Seg) (g : Bool → ℝ),
      lumpPop 1 2 lam ss g false =
        (pairCoeffs lam ss).1 * g false + (pairCoeffs lam ss).2 * g true ∧
      lumpPop 1 2 lam ss g true = g true
  | [], g => by simp [lumpPop, pairCoeffs]
  | s :: ss, g => by
    obtain ⟨h1, h2⟩ := lumpPop_one lam ss g
    refine ⟨?_, ?_⟩
    · simp only [lumpPop, lumpSeg, one_ne_zero, ite_false, Bool.false_eq_true, h1, h2,
        pairCoeffs]
      rw [show lam * s.2 * 2 = 2 * lam * s.2 by ring]
      ring
    · simp only [lumpPop, lumpSeg, ite_true, h2]

theorem lumpPop_zero (kc lam : ℝ) :
    ∀ (ss : List Seg) (g : Bool → ℝ),
      lumpPop 0 kc lam ss g false = Real.exp (-(kc * lam) * segSU ss) * g false
  | [], g => by simp [lumpPop, segSU]
  | s :: ss, g => by
    simp only [lumpPop, lumpSeg, Bool.false_eq_true, ite_false, ite_true, lumpPop_zero kc lam ss,
      segSU_cons]
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring

/-! ### The true topology -/

/-- **A pair merging below `τ*`**: the transfer of any `f` from `b`, where the two active atoms
are partners and apart, is `α f(b) + β f(b')`, `b'` their merged configuration. -/
theorem popOpK_pair {A : Finset (Fin 4)} {R : ℝ} {st : Cfg → Bool} {b b' : Cfg}
    (hS : EvClosed A fun z => z = b ∨ z = b') (hst : st b = false) (hst' : st b' = true)
    (hl : ∀ c, 0 ≤ c → ∀ z, (z = b ∨ z = b') → ∀ g : Bool → ℝ,
      kernel A A R c (fun z => g (st z)) z = lumpK 1 (c * 2) (unifRate R c) g (st z))
    {lam : ℝ} (hlam : 0 ≤ lam) (hR : 0 ≤ R) {ss : List Seg} (hss : SegsValid ss)
    (f : Cfg → ℝ) :
    popOpK A A lam R ss f b = (pairCoeffs lam ss).1 * f b + (pairCoeffs lam ss).2 * f b' ∧
      popOpK A A lam R ss f b' = f b' := by
  set g : Bool → ℝ := fun s => if s then f b' else f b
  have hfg : ∀ z, (z = b ∨ z = b') → f z = g (st z) := by
    rintro z (rfl | rfl)
    · simp [g, hst]
    · simp [g, hst']
  have hpop : ∀ z, (z = b ∨ z = b') → popOpK A A lam R ss f z = lumpPop 1 2 lam ss g (st z) :=
    fun z hz => (popOpK_congr hS ss hfg hz).trans
      (popOpK_lump hS hl (Or.inr rfl) (by norm_num) hlam hR hss g hz)
  obtain ⟨h1, h2⟩ := lumpPop_one lam ss g
  refine ⟨?_, ?_⟩
  · rw [hpop b (Or.inl rfl), hst, h1]
    simp [g]
  · rw [hpop b' (Or.inr rfl), hst', h2]
    simp [g]

/-! ### Alternatives -/

/-- One step from the apart configuration of an alternative keeps at least the staying
probability. -/
theorem kernel_ge_stay {A : Finset (Fin 4)} {b : Cfg} (hm : (mergePairs A b).card = 1)
    (hs : (splitLabels A b).card = 0) (ha : apart A b = 2) {R c : ℝ} (hR : 0 ≤ R) (hc : 0 ≤ c)
    {h : Cfg → ℝ} (hh : ∀ z, 0 ≤ h z) :
    (1 - (1 + 2 * c) / unifRate R c) * h b ≤ kernel A A R c h b := by
  rw [kernel_eq, totRate, hm, hs, ha]
  have hu := unifRate_pos hR hc
  have hE : 0 ≤ ((∑ p ∈ mergePairs A b, h (mergeCfg b p)) +
      R * ∑ l ∈ splitLabels A b, h (splitCfg b l)) / unifRate R c := by
    have : 0 ≤ ∑ p ∈ mergePairs A b, h (mergeCfg b p) := sum_nonneg fun _ _ => hh _
    have : 0 ≤ ∑ l ∈ splitLabels A b, h (splitCfg b l) := sum_nonneg fun _ _ => hh _
    positivity
  have e : ((1 : ℕ) : ℝ) + R * ((0 : ℕ) : ℝ) + c * ((2 : ℕ) : ℝ) = 1 + 2 * c := by push_cast; ring
  rw [e]
  linarith

/-- The Poisson average of the powers of the staying probability. -/
theorem tsum_stay (R c x : ℝ) (hR : 0 ≤ R) (hc : 0 ≤ c) :
    ∑' n, poissonW (unifRate R c * x) n * (1 - (1 + 2 * c) / unifRate R c) ^ n =
      Real.exp (-(1 + 2 * c) * x) := by
  rw [tsum_poissonW_pow]
  have hu := unifRate_pos hR hc
  congr 1
  field_simp
  ring

theorem segOp_ge_stay {A : Finset (Fin 4)} {b : Cfg} (hm : (mergePairs A b).card = 1)
    (hs : (splitLabels A b).card = 0) (ha : apart A b = 2) {R c x : ℝ} (hR : 0 ≤ R)
    (hc : 0 ≤ c) (hx : 0 ≤ x) {h : Cfg → ℝ} (hh : ∀ z, 0 ≤ h z) :
    Real.exp (-(1 + 2 * c) * x) * h b ≤ segOp A A R c x h b := by
  have hu := unifRate_pos hR hc
  have ha0 : 0 ≤ 1 - (1 + 2 * c) / unifRate R c := by
    rw [sub_nonneg, div_le_one hu]; unfold unifRate; linarith
  have hiter : ∀ n : ℕ, (1 - (1 + 2 * c) / unifRate R c) ^ n * h b ≤
      (kernel A A R c)^[n] h b := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ, mul_comm _ (1 - _), mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih ha0).trans
        (kernel_ge_stay hm hs ha hR hc (iter_nonneg hR hc hh n))
  rw [← tsum_stay R c x hR hc, ← tsum_mul_right]
  exact Summable.tsum_le_tsum (fun n => by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hiter n) (poissonW_nonneg (mul_nonneg hu.le hx) n))
    ((summable_poissonW_pow _ _).mul_right _) (summable_seg hR hc h b)

theorem popOpK_ge_stay {A : Finset (Fin 4)} {b : Cfg} (hm : (mergePairs A b).card = 1)
    (hs : (splitLabels A b).card = 0) (ha : apart A b = 2) {lam R : ℝ} (hlam : 0 ≤ lam)
    (hR : 0 ≤ R) :
    ∀ {ss : List Seg}, SegsValid ss → ∀ {h : Cfg → ℝ}, (∀ z, 0 ≤ h z) →
      Real.exp (-(2 * lam) * segSU ss) * Real.exp (-segLength ss) * h b ≤
        popOpK A A lam R ss h b
  | [], _, h, hh => by simp [segSU, segLength, popOpK]
  | s :: ss, hss, h, hh => by
    have hs1 := hss s List.mem_cons_self
    have hrest : SegsValid ss := fun t ht => hss t (List.mem_cons_of_mem _ ht)
    have hc : 0 ≤ lam * s.2 := mul_nonneg hlam hs1.2
    simp only [popOpK, segSU_cons, segLength_cons]
    have ih := popOpK_ge_stay hm hs ha hlam hR hrest hh
    have h1 := segOp_ge_stay hm hs ha hR hc hs1.1 (popOpK_nonneg (A := A) (K := A) hlam hR hrest hh)
      (b := b)
    have e : Real.exp (-(2 * lam) * (s.1 * s.2 + segSU ss)) * Real.exp (-(s.1 + segLength ss)) =
        Real.exp (-(1 + 2 * (lam * s.2)) * s.1) *
          (Real.exp (-(2 * lam) * segSU ss) * Real.exp (-segLength ss)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [e, mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le).trans h1

/-- The killing of an alternative below `τ*` does not depend on the path: the transfer of `1` on
the two configurations is `e^{-κ}`. -/
theorem popOpK_one_alt {A : Finset (Fin 4)} {b b' : Cfg}
    (hS : EvClosed A fun z => z = b ∨ z = b') (ha : apart A b = 2) (ha' : apart A b' = 2)
    {lam R : ℝ} (hlam : 0 ≤ lam) (hR : 0 ≤ R) {ss : List Seg} (hss : SegsValid ss) {z : Cfg}
    (hz : z = b ∨ z = b') :
    popOpK A A lam R ss (fun _ => 1) z = Real.exp (-(2 * lam) * segSU ss) := by
  have hl : ∀ c, 0 ≤ c → ∀ y, (y = b ∨ y = b') → ∀ g : Bool → ℝ,
      kernel A A R c (fun y => g ((fun _ => false) y)) y =
        lumpK 0 (c * 2) (unifRate R c) g ((fun _ => false) y) := by
    intro c _ y hy g
    have hap : apart A y = 2 := by rcases hy with rfl | rfl <;> assumption
    simp only [kernel_const, lumpK, Bool.false_eq_true, ite_false, hap]
    push_cast
    ring
  have := popOpK_lump (st := fun _ => false) hS hl (Or.inl rfl) (by norm_num) hlam hR hss
    (fun _ => 1) hz
  rw [this, lumpPop_zero]
  ring_nf

/-- **Lemma D for an alternative**: for `f` at most `M` and nonnegative on the two
configurations, the transfer at the apart one is at most `e^{-κ} (M + (f(b) - M) p0)`. -/
theorem alt_bound {A : Finset (Fin 4)} {b b' : Cfg} (hS : EvClosed A fun z => z = b ∨ z = b')
    (hm : (mergePairs A b).card = 1) (hs : (splitLabels A b).card = 0) (ha : apart A b = 2)
    (ha' : apart A b' = 2) {lam R : ℝ} (hlam : 0 ≤ lam) (hR : 0 ≤ R) {ss : List Seg}
    (hss : SegsValid ss) {f : Cfg → ℝ} {M : ℝ} (hfM : ∀ z, (z = b ∨ z = b') → f z ≤ M) :
    popOpK A A lam R ss f b ≤
      Real.exp (-(2 * lam) * segSU ss) * (M + (f b - M) * Real.exp (-segLength ss)) := by
  set h : Cfg → ℝ := fun z => max (M - f z) 0
  have hh : ∀ z, 0 ≤ h z := fun z => le_max_right _ _
  have hfh : ∀ z, (z = b ∨ z = b') →
      f z = ((M • (fun _ : Cfg => (1 : ℝ)) + (-1 : ℝ) • h : Cfg → ℝ) z) := by
    intro z hz
    simp only [h, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one,
      max_eq_left (sub_nonneg.2 (hfM z hz))]
    ring
  rw [popOpK_congr hS ss hfh (Or.inl rfl), popOpK_add hlam hR hss, popOpK_smul, popOpK_smul,
    popOpK_one_alt hS ha ha' hlam hR hss (Or.inl rfl)]
  have hlow := popOpK_ge_stay hm hs ha hlam hR hss hh
  have hb : h b = M - f b := max_eq_left (sub_nonneg.2 (hfM b (Or.inl rfl)))
  rw [hb] at hlow
  nlinarith [Real.exp_pos (-(2 * lam) * segSU ss)]

/-! ### The configurations below `τ*` -/

private theorem evClosed_of {A : Finset (Fin 4)} {b b' : Cfg}
    (h1 : ∀ p ∈ mergePairs A b, mergeCfg b p = b ∨ mergeCfg b p = b')
    (h2 : ∀ l ∈ splitLabels A b, splitCfg b l = b ∨ splitCfg b l = b')
    (h3 : ∀ p ∈ mergePairs A b', mergeCfg b' p = b ∨ mergeCfg b' p = b')
    (h4 : ∀ l ∈ splitLabels A b', splitCfg b' l = b ∨ splitCfg b' l = b') :
    EvClosed A fun z => z = b ∨ z = b' := by
  rintro z (rfl | rfl)
  · exact ⟨h1, h2⟩
  · exact ⟨h3, h4⟩

/-- The true pair `0, 1` from `b` to `b'`. -/
theorem popOpK_true01 {b b' : Cfg} (hb : Inv {0, 1} b) (hb' : Inv {0, 1} b')
    (hS : EvClosed {0, 1} fun z => z = b ∨ z = b') (hst : st1 b = false) (hst' : st1 b' = true)
    {lam R : ℝ} (hlam : 0 ≤ lam) (hR : 0 ≤ R) {ss : List Seg} (hss : SegsValid ss)
    (f : Cfg → ℝ) :
    popOpK {0, 1} {0, 1} lam R ss f b =
      (pairCoeffs lam ss).1 * f b + (pairCoeffs lam ss).2 * f b' ∧
      popOpK {0, 1} {0, 1} lam R ss f b' = f b' := by
  refine popOpK_pair hS hst hst' (fun c _ z hz g => ?_) hlam hR hss f
  have hz' : Inv {0, 1} z := by rcases hz with rfl | rfl <;> assumption
  rw [kernel_lump1 subset_rfl hz' g]
  simp

/-- The true pair `2, 3` from `b` to `b'`. -/
theorem popOpK_true23 {b b' : Cfg} (hb : Inv {2, 3} b) (hb' : Inv {2, 3} b')
    (hS : EvClosed {2, 3} fun z => z = b ∨ z = b') (hst : st2 b = false) (hst' : st2 b' = true)
    {lam R : ℝ} (hlam : 0 ≤ lam) (hR : 0 ≤ R) {ss : List Seg} (hss : SegsValid ss)
    (f : Cfg → ℝ) :
    popOpK {2, 3} {2, 3} lam R ss f b =
      (pairCoeffs lam ss).1 * f b + (pairCoeffs lam ss).2 * f b' ∧
      popOpK {2, 3} {2, 3} lam R ss f b' = f b' := by
  refine popOpK_pair hS hst hst' (fun c _ z hz g => ?_) hlam hR hss f
  have hz' : Inv {2, 3} z := by rcases hz with rfl | rfl <;> assumption
  rw [kernel_lump2 subset_rfl hz' g]
  simp

section Concrete

variable {lam R : ℝ} (hlam : 0 ≤ lam) (hR : 0 ≤ R) {ss : List Seg} (hss : SegsValid ss)
include hlam hR hss

theorem true01_init (f : Cfg → ℝ) :
    popOpK {0, 1} {0, 1} lam R ss f Cfg.init =
      (pairCoeffs lam ss).1 * f Cfg.init + (pairCoeffs lam ss).2 * f m01 :=
  (popOpK_true01 (by unfold Inv Canonical Closed; decide) (by unfold Inv Canonical Closed; decide)
    (evClosed_of (by decide) (by decide) (by decide) (by decide)) (by decide) (by decide)
    hlam hR hss f).1

theorem true23_init (f : Cfg → ℝ) :
    popOpK {2, 3} {2, 3} lam R ss f Cfg.init =
      (pairCoeffs lam ss).1 * f Cfg.init + (pairCoeffs lam ss).2 * f m23 :=
  (popOpK_true23 (by unfold Inv Canonical Closed; decide) (by unfold Inv Canonical Closed; decide)
    (evClosed_of (by decide) (by decide) (by decide) (by decide)) (by decide) (by decide)
    hlam hR hss f).1

theorem true23_m01 (f : Cfg → ℝ) :
    popOpK {2, 3} {2, 3} lam R ss f m01 =
      (pairCoeffs lam ss).1 * f m01 + (pairCoeffs lam ss).2 * f m0123 :=
  (popOpK_true23 (by unfold Inv Canonical Closed; decide) (by unfold Inv Canonical Closed; decide)
    (evClosed_of (by decide) (by decide) (by decide) (by decide)) (by decide) (by decide)
    hlam hR hss f).1

theorem true01_m23 (f : Cfg → ℝ) :
    popOpK {0, 1} {0, 1} lam R ss f m23 =
      (pairCoeffs lam ss).1 * f m23 + (pairCoeffs lam ss).2 * f m0123 :=
  (popOpK_true01 (by unfold Inv Canonical Closed; decide) (by unfold Inv Canonical Closed; decide)
    (evClosed_of (by decide) (by decide) (by decide) (by decide)) (by decide) (by decide)
    hlam hR hss f).1

theorem alt02_init {f : Cfg → ℝ} {M : ℝ} (hfM : ∀ z, (z = Cfg.init ∨ z = l02) → f z ≤ M) :
    popOpK {0, 2} {0, 2} lam R ss f Cfg.init ≤
      Real.exp (-(2 * lam) * segSU ss) * (M + (f Cfg.init - M) * Real.exp (-segLength ss)) :=
  alt_bound (evClosed_of (by decide) (by decide) (by decide) (by decide)) (by decide) (by decide)
    (by decide) (by decide) hlam hR hss hfM

theorem alt13_init {f : Cfg → ℝ} {M : ℝ} (hfM : ∀ z, (z = Cfg.init ∨ z = l13) → f z ≤ M) :
    popOpK {1, 3} {1, 3} lam R ss f Cfg.init ≤
      Real.exp (-(2 * lam) * segSU ss) * (M + (f Cfg.init - M) * Real.exp (-segLength ss)) :=
  alt_bound (evClosed_of (by decide) (by decide) (by decide) (by decide)) (by decide) (by decide)
    (by decide) (by decide) hlam hR hss hfM

theorem alt13_l02 {f : Cfg → ℝ} {M : ℝ} (hfM : ∀ z, (z = l02 ∨ z = l0213) → f z ≤ M) :
    popOpK {1, 3} {1, 3} lam R ss f l02 ≤
      Real.exp (-(2 * lam) * segSU ss) * (M + (f l02 - M) * Real.exp (-segLength ss)) :=
  alt_bound (evClosed_of (by decide) (by decide) (by decide) (by decide)) (by decide) (by decide)
    (by decide) (by decide) hlam hR hss hfM

end Concrete

end Caster.Hudson.PairUnit
