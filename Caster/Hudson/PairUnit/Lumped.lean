module

public import Caster.Hudson.PairUnit.Lumping

/-!
# The transfers of a population and their lumped forms

For the chain of a pair unit (`supp:hudson`):

* `popOpK` is positive, linear, monotone, at most one on functions with values in `[0, 1]`, and
  smaller with more killing (`popOpK_nonneg`, `popOpK_add`, `popOpK_smul`, `popOpK_mono`,
  `popOpK_le_one`, `popOpK_kill`); so is `rootValK` (`rootValK_nonneg`, `rootValK_le_one`,
  `rootValK_kill`). From a closed set they read the functions on it only (`popOpK_congr`), and
  kernels that kill as many atoms there have the same transfers there (`popOpK_agree`,
  `rootValK_agree`).
* **Lemma C, integrated.** When the kernel of a function of the status of a pair is the lumped
  kernel `lumpK` (`kernel_lump1`, `kernel_lump2`), so are its iterates (`iter_lump`); the
  transfer of a segment is the explicit `lumpSeg` (`segOp_lump`), that of a population `lumpPop`
  (`popOpK_lump`), and the root population gives `rootLump` (`rootValK_lump`): `1` once the pair has
  merged, `1 / (1 + k)` before.
-/

@[expose] public noncomputable section

open Finset

namespace Caster.Hudson.PairUnit

/-- Segments of nonnegative length and rate. -/
def SegsValid (ss : List Seg) : Prop := ∀ s ∈ ss, 0 ≤ s.1 ∧ 0 ≤ s.2

/-! ### Populations -/

section Pop

variable {A K : Finset (Fin 4)} {lam R : ℝ}

theorem popOpK_nonneg (hlam : 0 ≤ lam) (hR : 0 ≤ R) :
    ∀ {ss : List Seg}, SegsValid ss → ∀ {f : Cfg → ℝ}, (∀ b, 0 ≤ f b) → ∀ b,
      0 ≤ popOpK A K lam R ss f b
  | [], _, _, hf, b => hf b
  | s :: ss, hs, f, hf, b => by
    have h := hs s List.mem_cons_self
    exact segOp_nonneg hR (mul_nonneg hlam h.2) h.1
      (popOpK_nonneg hlam hR (fun t ht => hs t (List.mem_cons_of_mem _ ht)) hf) b

theorem popOpK_mono (hlam : 0 ≤ lam) (hR : 0 ≤ R) :
    ∀ {ss : List Seg}, SegsValid ss → ∀ {f g : Cfg → ℝ}, (∀ b, f b ≤ g b) → ∀ b,
      popOpK A K lam R ss f b ≤ popOpK A K lam R ss g b
  | [], _, _, _, hfg, b => hfg b
  | s :: ss, hs, f, g, hfg, b => by
    have h := hs s List.mem_cons_self
    exact segOp_mono hR (mul_nonneg hlam h.2) h.1
      (popOpK_mono hlam hR (fun t ht => hs t (List.mem_cons_of_mem _ ht)) hfg) b

theorem popOpK_le_one (hlam : 0 ≤ lam) (hR : 0 ≤ R) :
    ∀ {ss : List Seg}, SegsValid ss → ∀ {f : Cfg → ℝ}, (∀ b, f b ≤ 1) → ∀ b,
      popOpK A K lam R ss f b ≤ 1
  | [], _, _, hf, b => hf b
  | s :: ss, hs, f, hf, b => by
    have h := hs s List.mem_cons_self
    exact segOp_le_one hR (mul_nonneg hlam h.2) h.1
      (popOpK_le_one hlam hR (fun t ht => hs t (List.mem_cons_of_mem _ ht)) hf) b

theorem popOpK_kill {K' : Finset (Fin 4)} (hK : K ⊆ K') (hlam : 0 ≤ lam) (hR : 0 ≤ R) :
    ∀ {ss : List Seg}, SegsValid ss → ∀ {f : Cfg → ℝ}, (∀ b, 0 ≤ f b) → ∀ b,
      popOpK A K' lam R ss f b ≤ popOpK A K lam R ss f b
  | [], _, _, _, b => le_rfl
  | s :: ss, hs, f, hf, b => by
    have h := hs s List.mem_cons_self
    have hss : SegsValid ss := fun t ht => hs t (List.mem_cons_of_mem _ ht)
    exact (segOp_kill hK hR (mul_nonneg hlam h.2) h.1 (popOpK_nonneg hlam hR hss hf) b).trans
      (segOp_mono hR (mul_nonneg hlam h.2) h.1 (popOpK_kill hK hlam hR hss hf) b)

theorem popOpK_add (hlam : 0 ≤ lam) (hR : 0 ≤ R) :
    ∀ {ss : List Seg}, SegsValid ss → ∀ (f g : Cfg → ℝ) (b : Cfg),
      popOpK A K lam R ss (f + g) b = popOpK A K lam R ss f b + popOpK A K lam R ss g b
  | [], _, _, _, _ => rfl
  | s :: ss, hs, f, g, b => by
    have h := hs s List.mem_cons_self
    have hss : SegsValid ss := fun t ht => hs t (List.mem_cons_of_mem _ ht)
    simp only [popOpK]
    rw [show popOpK A K lam R ss (f + g) = popOpK A K lam R ss f + popOpK A K lam R ss g from
      funext (popOpK_add hlam hR hss f g)]
    exact segOp_add hR (mul_nonneg hlam h.2) _ _ b

theorem popOpK_smul (a : ℝ) :
    ∀ (ss : List Seg) (f : Cfg → ℝ) (b : Cfg),
      popOpK A K lam R ss (a • f) b = a * popOpK A K lam R ss f b
  | [], _, _ => rfl
  | s :: ss, f, b => by
    simp only [popOpK]
    rw [show popOpK A K lam R ss (a • f) = a • popOpK A K lam R ss f from
      funext fun b => by rw [Pi.smul_apply, smul_eq_mul, popOpK_smul a ss f b]]
    exact segOp_smul _ _ b

theorem popOpK_congr {S : Cfg → Prop} (hS : EvClosed A S) :
    ∀ (ss : List Seg) {f g : Cfg → ℝ}, (∀ b, S b → f b = g b) → ∀ {b}, S b →
      popOpK A K lam R ss f b = popOpK A K lam R ss g b
  | [], _, _, hfg, _, hb => hfg _ hb
  | s :: ss, f, g, hfg, b, hb => by
    simp only [popOpK]
    exact segOp_congr hS (fun b hb => popOpK_congr hS ss hfg hb) hb

theorem popOpK_agree {K' : Finset (Fin 4)} {S : Cfg → Prop} (hS : EvClosed A S)
    (hK : ∀ b, S b → apart K b = apart K' b) :
    ∀ (ss : List Seg) {f g : Cfg → ℝ}, (∀ b, S b → f b = g b) → ∀ {b}, S b →
      popOpK A K lam R ss f b = popOpK A K' lam R ss g b
  | [], _, _, hfg, _, hb => hfg _ hb
  | s :: ss, f, g, hfg, b, hb => by
    simp only [popOpK]
    rw [segOp_congr hS (fun b hb => popOpK_agree hS hK ss hfg hb) hb]
    exact segOp_agree hS hK _ hb

end Pop

/-! ### The root population -/

section Root

variable {K : Finset (Fin 4)} {R c : ℝ}

theorem bddBelow_root (hR : 0 ≤ R) (hc : 0 ≤ c) (b : Cfg) :
    BddBelow (Set.range fun n : ℕ => (kernel univ K R c)^[n] (fun _ => 1) b) :=
  ⟨0, by rintro _ ⟨n, rfl⟩; exact iter_nonneg hR hc (fun _ => zero_le_one) n b⟩

theorem rootValK_nonneg (hR : 0 ≤ R) (hc : 0 ≤ c) (b : Cfg) : 0 ≤ rootValK K R c b :=
  le_ciInf fun n => iter_nonneg hR hc (fun _ => zero_le_one) n b

theorem rootValK_le_one (hR : 0 ≤ R) (hc : 0 ≤ c) (b : Cfg) : rootValK K R c b ≤ 1 :=
  (ciInf_le (bddBelow_root hR hc b) 0).trans_eq rfl

theorem rootValK_kill {K' : Finset (Fin 4)} (hK : K ⊆ K') (hR : 0 ≤ R) (hc : 0 ≤ c) (b : Cfg) :
    rootValK K' R c b ≤ rootValK K R c b :=
  ciInf_mono (bddBelow_root hR hc b) fun n => iter_kill hK hR hc (fun _ => zero_le_one) n b

theorem rootValK_agree {K' : Finset (Fin 4)} {S : Cfg → Prop} (hS : EvClosed univ S)
    (hK : ∀ b, S b → apart K b = apart K' b) {b : Cfg} (hb : S b) :
    rootValK K R c b = rootValK K' R c b := by
  unfold rootValK
  exact iInf_congr fun n => iter_agree hS hK _ n hb

end Root

/-! ### The lumped chain of a pair -/

/-- The transfer of a segment of the lumped chain: `false` (apart) killed at rate `k`, merging at
rate `m ∈ {0, 1}`; `true` (merged) absorbing. -/
def lumpSeg (m k x : ℝ) (g : Bool → ℝ) : Bool → ℝ :=
  fun s => if s then g true else
    if m = 0 then Real.exp (-k * x) * g false
    else Real.exp (-(1 + k) * x) * g false + (1 - Real.exp (-(1 + k) * x)) / (1 + k) * g true

/-- The lumped transfer of a population, `kc` atoms of the pair killed when apart. -/
def lumpPop (m kc lam : ℝ) : List Seg → (Bool → ℝ) → Bool → ℝ
  | [], g => g
  | s :: ss, g => lumpSeg m (lam * s.2 * kc) s.1 (lumpPop m kc lam ss g)

/-- The lumped root population: `1` once merged, `1 / (1 + k)` before. -/
def rootLump (k : ℝ) (s : Bool) : ℝ := if s then 1 else 1 / (1 + k)

theorem lumpK_iter_true (m k Λ : ℝ) (g : Bool → ℝ) (n : ℕ) :
    (lumpK m k Λ)^[n] g true = g true := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply']; simp only [lumpK, ite_true]; exact ih

theorem lumpK_iter_false0 (k Λ : ℝ) (g : Bool → ℝ) (n : ℕ) :
    (lumpK 0 k Λ)^[n] g false = (1 - k / Λ) ^ n * g false := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    simp only [lumpK, Bool.false_eq_true, ite_false, ih, zero_add, zero_div, zero_mul, add_zero]
    ring

theorem lumpK_iter_false1 {k Λ : ℝ} (hk : 1 + k ≠ 0) (hΛ : Λ ≠ 0) (g : Bool → ℝ) (n : ℕ) :
    (lumpK 1 k Λ)^[n] g false = (1 - (1 + k) / Λ) ^ n * g false +
      (1 - (1 - (1 + k) / Λ) ^ n) / (1 + k) * g true := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    simp only [lumpK, Bool.false_eq_true, ite_false, ih, lumpK_iter_true]
    set a := 1 - (1 + k) / Λ with ha
    have h1 : 1 / Λ = (1 - a) / (1 + k) := by rw [ha]; field_simp; ring
    rw [h1, pow_succ]
    field_simp
    ring

theorem summable_poissonW_pow (t a : ℝ) : Summable fun n => poissonW t n * a ^ n := by
  have e : ∀ n : ℕ, poissonW t n * a ^ n = Real.exp (-t) * ((t * a) ^ n / n.factorial) := by
    intro n; unfold poissonW; rw [mul_pow]; ring
  rw [show (fun n => poissonW t n * a ^ n) = fun n =>
    Real.exp (-t) * ((t * a) ^ n / n.factorial) from funext e]
  exact (Real.summable_pow_div_factorial _).mul_left _

/-- **The lumped segment** in closed form. -/
theorem tsum_lumpK {m k Λ x : ℝ} (hm : m = 0 ∨ m = 1) (hk : 0 ≤ k) (hΛ : 0 < Λ)
    (g : Bool → ℝ) (s : Bool) :
    ∑' n, poissonW (Λ * x) n * (lumpK m k Λ)^[n] g s = lumpSeg m k x g s := by
  cases s
  · simp only [lumpSeg, Bool.false_eq_true, ite_false]
    rcases hm with rfl | rfl
    · simp only [lumpK_iter_false0, ite_true]
      rw [show (fun n => poissonW (Λ * x) n * ((1 - k / Λ) ^ n * g false)) =
        fun n => (poissonW (Λ * x) n * (1 - k / Λ) ^ n) * g false from
          funext fun n => by ring, tsum_mul_right, tsum_poissonW_pow]
      congr 2
      field_simp
      ring
    · have hk1 : 1 + k ≠ 0 := by positivity
      simp only [lumpK_iter_false1 hk1 hΛ.ne', one_ne_zero, ite_false]
      set a := 1 - (1 + k) / Λ
      have e : (fun n => poissonW (Λ * x) n * (a ^ n * g false + (1 - a ^ n) / (1 + k) *
          g true)) = fun n => (poissonW (Λ * x) n * a ^ n) * (g false - g true / (1 + k)) +
            poissonW (Λ * x) n * (g true / (1 + k)) := funext fun n => by ring
      rw [e, Summable.tsum_add ((summable_poissonW_pow _ _).mul_right _)
        ((summable_poissonW _).mul_right _), tsum_mul_right, tsum_mul_right, tsum_poissonW_pow,
        tsum_poissonW]
      have : -(1 - a) * (Λ * x) = -(1 + k) * x := by
        simp only [a]; field_simp; ring
      rw [this]
      ring
  · simp only [lumpSeg, ite_true, lumpK_iter_true]
    rw [tsum_mul_right, tsum_poissonW, one_mul]

/-! ### Lemma C integrated -/

section Lump

variable {A K : Finset (Fin 4)} {R c : ℝ} {S : Cfg → Prop} {st : Cfg → Bool} {m k : ℝ}

theorem iter_lump (hS : EvClosed A S)
    (hl : ∀ b, S b → ∀ g : Bool → ℝ,
      kernel A K R c (fun b => g (st b)) b = lumpK m k (unifRate R c) g (st b)) :
    ∀ (n : ℕ) (g : Bool → ℝ) {b : Cfg}, S b →
      (kernel A K R c)^[n] (fun b => g (st b)) b = (lumpK m k (unifRate R c))^[n] g (st b)
  | 0, _, _, _ => rfl
  | n + 1, g, b, hb => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    rw [iter_congr hS (g := fun b => lumpK m k (unifRate R c) g (st b)) (fun b hb => hl b hb g)
      n hb]
    exact iter_lump hS hl n _ hb

theorem segOp_lump (hS : EvClosed A S)
    (hl : ∀ b, S b → ∀ g : Bool → ℝ,
      kernel A K R c (fun b => g (st b)) b = lumpK m k (unifRate R c) g (st b))
    (hm : m = 0 ∨ m = 1) (hk : 0 ≤ k) (hR : 0 ≤ R) (hc : 0 ≤ c) (x : ℝ) (g : Bool → ℝ)
    {b : Cfg} (hb : S b) :
    segOp A K R c x (fun b => g (st b)) b = lumpSeg m k x g (st b) := by
  unfold segOp
  rw [← tsum_lumpK hm hk (unifRate_pos hR hc) g (st b)]
  exact tsum_congr fun n => by rw [iter_lump hS hl n g hb]

theorem popOpK_lump {lam kc : ℝ} (hS : EvClosed A S)
    (hl : ∀ c, 0 ≤ c → ∀ b, S b → ∀ g : Bool → ℝ,
      kernel A K R c (fun b => g (st b)) b = lumpK m (c * kc) (unifRate R c) g (st b))
    (hm : m = 0 ∨ m = 1) (hkc : 0 ≤ kc) (hlam : 0 ≤ lam) (hR : 0 ≤ R) :
    ∀ {ss : List Seg}, SegsValid ss → ∀ (g : Bool → ℝ) {b : Cfg}, S b →
      popOpK A K lam R ss (fun b => g (st b)) b = lumpPop m kc lam ss g (st b)
  | [], _, _, _, _ => rfl
  | s :: ss, hs, g, b, hb => by
    have h := hs s List.mem_cons_self
    have hss : SegsValid ss := fun t ht => hs t (List.mem_cons_of_mem _ ht)
    have hc : 0 ≤ lam * s.2 := mul_nonneg hlam h.2
    simp only [popOpK, lumpPop]
    rw [segOp_congr hS (g := fun b => lumpPop m kc lam ss g (st b))
      (fun b hb => popOpK_lump hS hl hm hkc hlam hR hss g hb) hb]
    exact segOp_lump hS (hl _ hc) hm (mul_nonneg hc hkc) hR hc _ _ hb

theorem rootValK_lump (hS : EvClosed univ S)
    (hl : ∀ b, S b → ∀ g : Bool → ℝ,
      kernel univ K R c (fun b => g (st b)) b = lumpK 1 k (unifRate R c) g (st b))
    (hk : 0 ≤ k) (hk2 : k ≤ 2 * c) (hR : 0 ≤ R) (hc : 0 ≤ c) {b : Cfg} (hb : S b) :
    rootValK K R c b = rootLump k (st b) := by
  unfold rootValK
  have e : ∀ n, (kernel univ K R c)^[n] (fun _ => 1) b =
      (lumpK 1 k (unifRate R c))^[n] (fun _ => 1) (st b) := fun n =>
    iter_lump hS hl n (fun _ => (1 : ℝ)) hb
  simp only [e]
  have hΛ := unifRate_pos hR hc
  cases hs : st b
  · simp only [rootLump, Bool.false_eq_true, ite_false]
    have hk1 : 1 + k ≠ 0 := by positivity
    simp only [lumpK_iter_false1 hk1 hΛ.ne', mul_one]
    set a := 1 - (1 + k) / unifRate R c with ha
    have ha0 : 0 ≤ a := by
      rw [ha, sub_nonneg, div_le_one hΛ]; unfold unifRate; linarith
    have ha1 : a < 1 := by
      rw [ha, sub_lt_self_iff]; positivity
    have hk0 : 0 < 1 + k := by positivity
    -- the sequence decreases to `1 / (1 + k)`
    have hlow : ∀ n : ℕ, 1 / (1 + k) ≤ a ^ n + (1 - a ^ n) / (1 + k) := by
      intro n
      have hp : 0 ≤ a ^ n := pow_nonneg ha0 n
      rw [div_le_iff₀ hk0]
      have : (a ^ n + (1 - a ^ n) / (1 + k)) * (1 + k) = a ^ n * (1 + k) + (1 - a ^ n) := by
        field_simp
      rw [this]
      nlinarith
    have hlim : Filter.Tendsto (fun n : ℕ => a ^ n + (1 - a ^ n) / (1 + k)) Filter.atTop
        (nhds (1 / (1 + k))) := by
      have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one ha0 ha1
      have h1 : Filter.Tendsto (fun n : ℕ => 1 - a ^ n) Filter.atTop (nhds (1 - 0)) :=
        (tendsto_const_nhds (x := (1 : ℝ))).sub h0
      have := h0.add (h1.div_const (1 + k))
      simpa using this
    refine le_antisymm ?_ (le_ciInf hlow)
    exact ge_of_tendsto' hlim fun n => ciInf_le ⟨1 / (1 + k), by
      rintro _ ⟨j, rfl⟩; exact hlow j⟩ n
  · simp only [rootLump, ite_true, lumpK_iter_true]
    exact ciInf_const

end Lump

end Caster.Hudson.PairUnit
