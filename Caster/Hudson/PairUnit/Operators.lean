module

public import Caster.Hudson.PairUnit.Chain

/-!
# The operators of the chain of a pair unit

Properties of the uniformized kernel `kernel` of `Caster.Hudson.PairUnit.Chain` and of the
transfers `segOp` and `popOpK` (`supp:hudson`):

* the kernel is a positive, linear, substochastic operator (`kernel_nonneg`, `kernel_mono`,
  `kernel_abs_le`, `kernel_add`, `kernel_smul`), and more killing makes it smaller on nonnegative
  functions (`kernel_kill`); so are its iterates and the transfers;
* the Poisson weights sum to one and have the generating function
  `∑ₙ e^{-t} tⁿ / n! aⁿ = e^{-(1 - a) t}` (`tsum_poissonW_pow`).

`popOpK A K` and `rootValK K` are `popOp A` and `rootVal` with the killed atoms `K` chosen apart
from the active atoms (`popOp_eq_popOpK`, `rootVal_eq_rootValK`).
-/

@[expose] public noncomputable section

open Finset

namespace Caster.Hudson.PairUnit

/-! ### Transfers with any killed atoms -/

/-- The transfer of a population with the active atoms `A` and the killed atoms `K`. -/
def popOpK (A K : Finset (Fin 4)) (lam R : ℝ) : List Seg → (Cfg → ℝ) → Cfg → ℝ
  | [], f => f
  | s :: ss, f => segOp A K R (lam * s.2) s.1 (popOpK A K lam R ss f)

/-- The root population with the killed atoms `K`. -/
def rootValK (K : Finset (Fin 4)) (R c : ℝ) (b : Cfg) : ℝ :=
  ⨅ n : ℕ, (kernel univ K R c)^[n] (fun _ => 1) b

theorem popOp_eq_popOpK (A : Finset (Fin 4)) (lam R : ℝ) :
    ∀ (ss : List Seg) (f : Cfg → ℝ), popOp A lam R ss f = popOpK A A lam R ss f
  | [], _ => rfl
  | s :: ss, f => by rw [popOp, popOpK, popOp_eq_popOpK A lam R ss f]

theorem rootVal_eq_rootValK (R c : ℝ) : rootVal R c = rootValK univ R c := rfl

/-! ### Counting the events -/

theorem card_mergePairs_le (A : Finset (Fin 4)) (b : Cfg) : (mergePairs A b).card ≤ 6 := by
  have h : mergePairs A b ⊆ univ.filter fun p : Fin 4 × Fin 4 => p.1 < p.2 := by
    intro p hp
    simp only [mergePairs, mem_filter, mem_univ, true_and] at hp ⊢
    exact hp.1
  have h6 : (univ.filter fun p : Fin 4 × Fin 4 => p.1 < p.2).card = 6 := by decide
  exact h6 ▸ card_le_card h

theorem card_splitLabels_le (A : Finset (Fin 4)) (b : Cfg) : (splitLabels A b).card ≤ 2 := by
  have h : splitLabels A b ⊆ univ.filter fun l : Fin 4 => l < 2 := by
    intro l hl
    simp only [splitLabels, mem_filter, mem_univ, true_and] at hl ⊢
    exact hl.1
  have h2 : (univ.filter fun l : Fin 4 => l < 2).card = 2 := by decide
  exact h2 ▸ card_le_card h

theorem apart_le (K : Finset (Fin 4)) (b : Cfg) : apart K b ≤ 4 :=
  (card_filter_le _ _).trans (card_le_univ K |>.trans (by simp))

theorem apart_mono {K K' : Finset (Fin 4)} (h : K ⊆ K') (b : Cfg) : apart K b ≤ apart K' b :=
  card_le_card (filter_subset_filter _ h)

/-! ### The kernel -/

section Kernel

variable {A K : Finset (Fin 4)} {R c : ℝ}

theorem unifRate_pos (hR : 0 ≤ R) (hc : 0 ≤ c) : 0 < unifRate R c := by
  unfold unifRate; linarith

/-- The total rate of the events and of the killing at `b`. -/
def totRate (A K : Finset (Fin 4)) (R c : ℝ) (b : Cfg) : ℝ :=
  (mergePairs A b).card + R * (splitLabels A b).card + c * apart K b

theorem totRate_nonneg (hR : 0 ≤ R) (hc : 0 ≤ c) (b : Cfg) : 0 ≤ totRate A K R c b := by
  unfold totRate; positivity

theorem totRate_lt (hR : 0 ≤ R) (hc : 0 ≤ c) (b : Cfg) : totRate A K R c b < unifRate R c := by
  have h1 : ((mergePairs A b).card : ℝ) ≤ 6 := by exact_mod_cast card_mergePairs_le A b
  have h2 : ((splitLabels A b).card : ℝ) ≤ 2 := by exact_mod_cast card_splitLabels_le A b
  have h3 : (apart K b : ℝ) ≤ 4 := by exact_mod_cast apart_le K b
  unfold totRate unifRate
  nlinarith [mul_le_mul_of_nonneg_left h2 hR, mul_le_mul_of_nonneg_left h3 hc]

/-- The probability of staying at `b` in one step. -/
theorem stay_nonneg (hR : 0 ≤ R) (hc : 0 ≤ c) (b : Cfg) :
    0 ≤ 1 - totRate A K R c b / unifRate R c := by
  have := totRate_lt (A := A) (K := K) hR hc b
  have hu := unifRate_pos hR hc
  rw [sub_nonneg, div_le_one hu]
  exact this.le

theorem kernel_eq (f : Cfg → ℝ) (b : Cfg) :
    kernel A K R c f b = (1 - totRate A K R c b / unifRate R c) * f b +
      ((∑ p ∈ mergePairs A b, f (mergeCfg b p)) + R * ∑ l ∈ splitLabels A b, f (splitCfg b l)) /
        unifRate R c := rfl

theorem kernel_nonneg (hR : 0 ≤ R) (hc : 0 ≤ c) {f : Cfg → ℝ} (hf : ∀ b, 0 ≤ f b) (b : Cfg) :
    0 ≤ kernel A K R c f b := by
  rw [kernel_eq]
  have := stay_nonneg (A := A) (K := K) hR hc b
  have hu := unifRate_pos hR hc
  have : 0 ≤ ∑ p ∈ mergePairs A b, f (mergeCfg b p) := sum_nonneg fun p _ => hf _
  have : 0 ≤ ∑ l ∈ splitLabels A b, f (splitCfg b l) := sum_nonneg fun l _ => hf _
  have := hf b
  positivity

theorem kernel_add (f g : Cfg → ℝ) (b : Cfg) :
    kernel A K R c (f + g) b = kernel A K R c f b + kernel A K R c g b := by
  simp only [kernel_eq, Pi.add_apply, sum_add_distrib]
  ring

theorem kernel_smul (a : ℝ) (f : Cfg → ℝ) (b : Cfg) :
    kernel A K R c (a • f) b = a * kernel A K R c f b := by
  simp only [kernel_eq, Pi.smul_apply, smul_eq_mul, ← mul_sum]
  ring

theorem kernel_sub (f g : Cfg → ℝ) (b : Cfg) :
    kernel A K R c (f - g) b = kernel A K R c f b - kernel A K R c g b := by
  simp only [kernel_eq, Pi.sub_apply, sum_sub_distrib]
  ring

theorem kernel_mono (hR : 0 ≤ R) (hc : 0 ≤ c) {f g : Cfg → ℝ} (hfg : ∀ b, f b ≤ g b)
    (b : Cfg) : kernel A K R c f b ≤ kernel A K R c g b := by
  have h := kernel_nonneg (A := A) (K := K) hR hc (f := g - f) (fun b => sub_nonneg.2 (hfg b)) b
  rw [kernel_sub] at h
  linarith

theorem kernel_const (a : ℝ) (b : Cfg) :
    kernel A K R c (fun _ => a) b = (1 - c * apart K b / unifRate R c) * a := by
  simp only [kernel_eq, sum_const, nsmul_eq_mul, totRate]
  ring

theorem kernel_one_le (hR : 0 ≤ R) (hc : 0 ≤ c) (b : Cfg) :
    kernel A K R c (fun _ => 1) b ≤ 1 := by
  rw [kernel_const, mul_one]
  have hu := unifRate_pos hR hc
  have : 0 ≤ c * apart K b / unifRate R c := by positivity
  linarith

theorem kernel_le_const (hR : 0 ≤ R) (hc : 0 ≤ c) {f : Cfg → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hf : ∀ b, f b ≤ a) (b : Cfg) : kernel A K R c f b ≤ a := by
  calc kernel A K R c f b ≤ kernel A K R c (fun _ => a) b := kernel_mono hR hc hf b
    _ = a * kernel A K R c (fun _ => 1) b := by
        rw [show (fun _ : Cfg => a) = a • fun _ => (1 : ℝ) by funext; simp, kernel_smul]
    _ ≤ a * 1 := mul_le_mul_of_nonneg_left (kernel_one_le hR hc b) ha
    _ = a := mul_one a

theorem kernel_abs_le (hR : 0 ≤ R) (hc : 0 ≤ c) {f : Cfg → ℝ} {a : ℝ}
    (hf : ∀ b, |f b| ≤ a) (b : Cfg) : |kernel A K R c f b| ≤ a := by
  have ha : 0 ≤ a := (abs_nonneg _).trans (hf b)
  rw [abs_le]
  constructor
  · have h := kernel_le_const (A := A) (K := K) hR hc ha (f := -f)
      (fun b => by have := abs_le.1 (hf b); simp only [Pi.neg_apply]; linarith) b
    have e : kernel A K R c (-f) b = -kernel A K R c f b := by
      rw [show -f = (-1 : ℝ) • f by funext; simp, kernel_smul]; ring
    linarith
  · exact kernel_le_const hR hc ha (fun b => (abs_le.1 (hf b)).2) b

/-- **More killing, smaller kernel** on nonnegative functions. -/
theorem kernel_kill {K' : Finset (Fin 4)} (hK : K ⊆ K') (hR : 0 ≤ R) (hc : 0 ≤ c)
    {f : Cfg → ℝ} (hf : ∀ b, 0 ≤ f b) (b : Cfg) : kernel A K' R c f b ≤ kernel A K R c f b := by
  simp only [kernel_eq, totRate]
  have hu := unifRate_pos hR hc
  have h : c * (apart K b : ℝ) ≤ c * apart K' b :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast apart_mono hK b) hc
  have : (1 - ((mergePairs A b).card + R * (splitLabels A b).card + c * apart K' b) /
      unifRate R c) * f b ≤
      (1 - ((mergePairs A b).card + R * (splitLabels A b).card + c * apart K b) /
      unifRate R c) * f b := by
    apply mul_le_mul_of_nonneg_right _ (hf b)
    rw [sub_le_sub_iff_left]
    exact div_le_div_of_nonneg_right (by linarith) hu.le
  linarith

end Kernel

/-! ### Iterates -/

section Iter

variable {A K : Finset (Fin 4)} {R c : ℝ}

theorem iter_nonneg (hR : 0 ≤ R) (hc : 0 ≤ c) {f : Cfg → ℝ} (hf : ∀ b, 0 ≤ f b) (n : ℕ)
    (b : Cfg) : 0 ≤ (kernel A K R c)^[n] f b := by
  induction n generalizing b with
  | zero => exact hf b
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact kernel_nonneg hR hc ih b

theorem iter_mono (hR : 0 ≤ R) (hc : 0 ≤ c) {f g : Cfg → ℝ} (hfg : ∀ b, f b ≤ g b) (n : ℕ)
    (b : Cfg) : (kernel A K R c)^[n] f b ≤ (kernel A K R c)^[n] g b := by
  induction n generalizing b with
  | zero => exact hfg b
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact kernel_mono hR hc ih b

theorem iter_abs_le (hR : 0 ≤ R) (hc : 0 ≤ c) {f : Cfg → ℝ} {a : ℝ} (hf : ∀ b, |f b| ≤ a)
    (n : ℕ) (b : Cfg) : |(kernel A K R c)^[n] f b| ≤ a := by
  induction n generalizing b with
  | zero => exact hf b
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact kernel_abs_le hR hc ih b

theorem iter_le_one (hR : 0 ≤ R) (hc : 0 ≤ c) {f : Cfg → ℝ} (hf : ∀ b, f b ≤ 1) (n : ℕ)
    (b : Cfg) : (kernel A K R c)^[n] f b ≤ 1 := by
  induction n generalizing b with
  | zero => exact hf b
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact kernel_le_const hR hc zero_le_one ih b

theorem iter_kill {K' : Finset (Fin 4)} (hK : K ⊆ K') (hR : 0 ≤ R) (hc : 0 ≤ c)
    {f : Cfg → ℝ} (hf : ∀ b, 0 ≤ f b) (n : ℕ) (b : Cfg) :
    (kernel A K' R c)^[n] f b ≤ (kernel A K R c)^[n] f b := by
  induction n generalizing b with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (kernel_kill hK hR hc (iter_nonneg hR hc hf n) b).trans (kernel_mono hR hc ih b)

theorem iter_add (f g : Cfg → ℝ) (n : ℕ) :
    (kernel A K R c)^[n] (f + g) = (kernel A K R c)^[n] f + (kernel A K R c)^[n] g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih]
    funext b
    exact kernel_add _ _ b

theorem iter_smul (a : ℝ) (f : Cfg → ℝ) (n : ℕ) :
    (kernel A K R c)^[n] (a • f) = a • (kernel A K R c)^[n] f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    funext b
    exact kernel_smul _ _ b

end Iter

/-! ### Poisson weights -/

theorem poissonW_nonneg {t : ℝ} (ht : 0 ≤ t) (n : ℕ) : 0 ≤ poissonW t n := by
  unfold poissonW; positivity

theorem poissonW_eq (t : ℝ) (n : ℕ) :
    poissonW t n = Real.exp (-t) * (t ^ n / n.factorial) := by
  unfold poissonW; ring

theorem summable_poissonW (t : ℝ) : Summable (poissonW t) := by
  rw [show poissonW t = fun n => Real.exp (-t) * (t ^ n / n.factorial) from
    funext (poissonW_eq t)]
  exact (Real.summable_pow_div_factorial t).mul_left _

theorem tsum_pow_div_factorial (x : ℝ) : ∑' n : ℕ, x ^ n / (n.factorial : ℝ) = Real.exp x := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

/-- **The generating function of the Poisson weights**. -/
theorem tsum_poissonW_pow (t a : ℝ) :
    ∑' n, poissonW t n * a ^ n = Real.exp (-(1 - a) * t) := by
  have e : ∀ n : ℕ, poissonW t n * a ^ n = Real.exp (-t) * ((t * a) ^ n / n.factorial) := by
    intro n; unfold poissonW; rw [mul_pow]; ring
  rw [show (fun n => poissonW t n * a ^ n) = fun n =>
      Real.exp (-t) * ((t * a) ^ n / n.factorial) from funext e, tsum_mul_left,
    tsum_pow_div_factorial, ← Real.exp_add]
  ring_nf

theorem tsum_poissonW (t : ℝ) : ∑' n, poissonW t n = 1 := by
  have := tsum_poissonW_pow t 1
  simp only [one_pow, mul_one, sub_self, neg_zero, zero_mul, Real.exp_zero] at this
  exact this

/-! ### Segments -/

section Seg

variable {A K : Finset (Fin 4)} {R c x : ℝ}

/-- A bound on a function on the finite set of configurations. -/
def supAbs (f : Cfg → ℝ) : ℝ := ∑ b, |f b|

theorem abs_le_supAbs (f : Cfg → ℝ) (b : Cfg) : |f b| ≤ supAbs f :=
  single_le_sum (f := fun b => |f b|) (fun _ _ => abs_nonneg _) (mem_univ b)

theorem summable_seg (hR : 0 ≤ R) (hc : 0 ≤ c) (f : Cfg → ℝ) (b : Cfg) :
    Summable fun n => poissonW (unifRate R c * x) n * (kernel A K R c)^[n] f b := by
  refine Summable.of_norm_bounded ((summable_poissonW (unifRate R c * x)).abs.mul_right
    (supAbs f)) fun n => ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (iter_abs_le hR hc (abs_le_supAbs f) n b) (abs_nonneg _)

theorem segOp_nonneg (hR : 0 ≤ R) (hc : 0 ≤ c) (hx : 0 ≤ x) {f : Cfg → ℝ}
    (hf : ∀ b, 0 ≤ f b) (b : Cfg) : 0 ≤ segOp A K R c x f b :=
  tsum_nonneg fun n => mul_nonneg
    (poissonW_nonneg (mul_nonneg (unifRate_pos hR hc).le hx) n) (iter_nonneg hR hc hf n b)

theorem segOp_mono (hR : 0 ≤ R) (hc : 0 ≤ c) (hx : 0 ≤ x) {f g : Cfg → ℝ}
    (hfg : ∀ b, f b ≤ g b) (b : Cfg) : segOp A K R c x f b ≤ segOp A K R c x g b :=
  Summable.tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left (iter_mono hR hc hfg n b)
    (poissonW_nonneg (mul_nonneg (unifRate_pos hR hc).le hx) n))
    (summable_seg hR hc f b) (summable_seg hR hc g b)

theorem segOp_kill {K' : Finset (Fin 4)} (hK : K ⊆ K') (hR : 0 ≤ R) (hc : 0 ≤ c) (hx : 0 ≤ x)
    {f : Cfg → ℝ} (hf : ∀ b, 0 ≤ f b) (b : Cfg) :
    segOp A K' R c x f b ≤ segOp A K R c x f b :=
  Summable.tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left (iter_kill hK hR hc hf n b)
    (poissonW_nonneg (mul_nonneg (unifRate_pos hR hc).le hx) n))
    (summable_seg hR hc f b) (summable_seg hR hc f b)

theorem segOp_le_one (hR : 0 ≤ R) (hc : 0 ≤ c) (hx : 0 ≤ x) {f : Cfg → ℝ}
    (hf : ∀ b, f b ≤ 1) (b : Cfg) : segOp A K R c x f b ≤ 1 := by
  calc segOp A K R c x f b ≤ ∑' n, poissonW (unifRate R c * x) n * 1 :=
        Summable.tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left (iter_le_one hR hc hf n b)
          (poissonW_nonneg (mul_nonneg (unifRate_pos hR hc).le hx) n))
          (summable_seg hR hc f b) ((summable_poissonW _).mul_right 1)
    _ = 1 := by simp only [mul_one, tsum_poissonW]

theorem segOp_add (hR : 0 ≤ R) (hc : 0 ≤ c) (f g : Cfg → ℝ) (b : Cfg) :
    segOp A K R c x (f + g) b = segOp A K R c x f b + segOp A K R c x g b := by
  unfold segOp
  rw [← Summable.tsum_add (summable_seg hR hc f b) (summable_seg hR hc g b)]
  refine tsum_congr fun n => ?_
  rw [iter_add, Pi.add_apply, mul_add]

theorem segOp_smul (a : ℝ) (f : Cfg → ℝ) (b : Cfg) :
    segOp A K R c x (a • f) b = a * segOp A K R c x f b := by
  unfold segOp
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [iter_smul, Pi.smul_apply, smul_eq_mul]
  ring

end Seg

end Caster.Hudson.PairUnit
