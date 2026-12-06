module

public import Caster.Hudson.PairUnit.Lumped

/-!
# The generator of the chain of a pair unit and its semigroup

For the chain of a pair unit (`supp:hudson`), the transfer of a segment is the semigroup of the
generator with killing, `Q - K`:

* `gen A K R c g b`: `∑ₑ rₑ g(bₑ) - (q_b + k_b) g(b)`, the coalescences at rate `1`, the
  recombinations at rate `R`, `q_b` their total rate and `k_b = c · apart K b` the killing;
  `genL` as a continuous linear map on the functions of the configurations.
* `kernelU A K R c Λ`: the kernel `I + (Q - K) / Λ` uniformized at any rate `Λ`, and `segOpU` the
  corresponding transfer; `kernel` and `segOp` are those of `Λ = unifRate R c`.
* `segOpU_eq_exp` (uniformization at any rate gives the same operator): for `Λ ≠ 0`,
  `segOpU A K R c Λ x f = exp (x • genL A K R c) f`; `segOp_eq_exp`, `segOpU_eq_segOp`.
* `segOp_add_length` (the semigroup property), `segOp_zero`, `popOp_append`, `popOpK_append`,
  `popOpK_merge_segs`.
* `hasDerivAt_segOp`: the backward equation `∂ₓ segOp x f = gen (segOp x f)`.
* `segOp_firstStep`: **the first-step equation against any clock `λ`**: for each configuration
  `b`, with `q = totRate A ∅ R c b` the total rate of the events and `k = c · apart K b`,
  `V(x) = e^{-(λ + k) x} f(b) + ∫₀ˣ e^{-(λ + k) s} ((λ - q) V(x - s) + J(x - s)) ds`,
  where `V(t) = segOp t f b` and `J(t)` sums `segOp t f` over the events of `b` with their rates.
* `rootValK_fixed`, `gen_rootValK`: the root value is a fixed point of the kernel, so
  `gen (rootValK K R c) = 0`; `tendsto_rootValK`: it is the decreasing limit of `Pⁿ 1`;
  `rootValK_unique`: it is the unique function bounded on the canonical configurations, equal to
  `1` when both pairs have merged, with `gen = 0` there (the killed atoms `K = univ`).
-/

@[expose] public noncomputable section

open Finset

namespace Caster.Hudson.PairUnit

/-! ### The generator -/

/-- **The generator with killing** `Q - K` at `b`. -/
def gen (A K : Finset (Fin 4)) (R c : ℝ) (g : Cfg → ℝ) (b : Cfg) : ℝ :=
  (∑ p ∈ mergePairs A b, g (mergeCfg b p)) + R * (∑ l ∈ splitLabels A b, g (splitCfg b l)) -
    totRate A K R c b * g b

/-- The kernel uniformized at the rate `Λ`. -/
def kernelU (A K : Finset (Fin 4)) (R c Λ : ℝ) (g : Cfg → ℝ) (b : Cfg) : ℝ :=
  g b + gen A K R c g b / Λ

/-- The transfer of a segment of CU length `x`, uniformized at the rate `Λ`. -/
def segOpU (A K : Finset (Fin 4)) (R c Λ x : ℝ) (f : Cfg → ℝ) (b : Cfg) : ℝ :=
  ∑' n, poissonW (Λ * x) n * (kernelU A K R c Λ)^[n] f b

theorem kernel_eq_kernelU {A K : Finset (Fin 4)} {R c : ℝ} :
    kernel A K R c = kernelU A K R c (unifRate R c) := by
  funext g b
  simp only [kernel_eq, kernelU, gen]
  ring

theorem segOp_eq_segOpU {A K : Finset (Fin 4)} {R c x : ℝ} :
    segOp A K R c x = segOpU A K R c (unifRate R c) x := by
  funext f b
  simp only [segOp, segOpU, kernel_eq_kernelU]

section Lin

variable (A K : Finset (Fin 4)) (R c : ℝ)

/-- The generator as a linear map. -/
def genLin : (Cfg → ℝ) →ₗ[ℝ] (Cfg → ℝ) where
  toFun := gen A K R c
  map_add' f g := by
    funext b
    simp only [gen, Pi.add_apply, sum_add_distrib]
    ring
  map_smul' a f := by
    funext b
    simp only [gen, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← mul_sum]
    ring

/-- **The generator as a continuous linear map** on the functions of the configurations. -/
def genL : (Cfg → ℝ) →L[ℝ] (Cfg → ℝ) := LinearMap.toContinuousLinearMap (genLin A K R c)

theorem genL_apply (g : Cfg → ℝ) : genL A K R c g = gen A K R c g := rfl

end Lin

section Exp

/-- The operators on the functions of the configurations form a normed `ℚ`-algebra, as the
exponential asks. -/
@[instance_reducible]
def ratAlgCLM : NormedAlgebra ℚ ((Cfg → ℝ) →L[ℝ] (Cfg → ℝ)) := NormedAlgebra.restrictScalars ℚ ℝ _

attribute [local instance] ratAlgCLM

variable {A K : Finset (Fin 4)} {R c : ℝ}

/-- The uniformized kernel as a continuous linear map: `1 + genL / Λ`. -/
theorem kernelU_eq (Λ : ℝ) (g : Cfg → ℝ) :
    kernelU A K R c Λ g = ((1 : (Cfg → ℝ) →L[ℝ] (Cfg → ℝ)) + Λ⁻¹ • genL A K R c) g := by
  funext b
  simp only [kernelU, add_apply, one_apply_eq_self,
    smul_apply, genL_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem kernelU_iter (Λ : ℝ) (n : ℕ) (g : Cfg → ℝ) :
    (kernelU A K R c Λ)^[n] g = (((1 : (Cfg → ℝ) →L[ℝ] (Cfg → ℝ)) + Λ⁻¹ • genL A K R c) ^ n) g := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, kernelU_eq, pow_succ, mul_apply_eq_comp]

/-- **Uniformization at any rate gives the semigroup of the generator.** -/
theorem segOpU_eq_exp {Λ : ℝ} (hΛ : Λ ≠ 0) (x : ℝ) (f : Cfg → ℝ) :
    segOpU A K R c Λ x f = NormedSpace.exp (x • genL A K R c) f := by
  set P : (Cfg → ℝ) →L[ℝ] (Cfg → ℝ) := 1 + Λ⁻¹ • genL A K R c
  have hG : x • genL A K R c = (Λ * x) • P + (-(Λ * x)) • (1 : (Cfg → ℝ) →L[ℝ] (Cfg → ℝ)) := by
    simp only [P, smul_add, smul_smul]
    rw [show Λ * x * Λ⁻¹ = x by field_simp]
    module
  have hcomm : Commute ((Λ * x) • P) ((-(Λ * x)) • (1 : (Cfg → ℝ) →L[ℝ] (Cfg → ℝ))) :=
    ((Commute.one_right P).smul_left _).smul_right _
  rw [hG, NormedSpace.exp_add_of_commute hcomm]
  have h1 : NormedSpace.exp ((-(Λ * x)) • (1 : (Cfg → ℝ) →L[ℝ] (Cfg → ℝ))) =
      Real.exp (-(Λ * x)) • (1 : (Cfg → ℝ) →L[ℝ] (Cfg → ℝ)) := by
    rw [← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one,
      ← NormedSpace.algebraMap_exp_comm, Real.exp_eq_exp_ℝ]
  rw [h1, mul_smul_comm, mul_one, smul_apply]
  funext b
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  have hs := NormedSpace.expSeries_summable' (𝕂 := ℝ) ((Λ * x) • P)
  have hev : (fun T : (Cfg → ℝ) →L[ℝ] (Cfg → ℝ) => T f b) =
      fun T => (ContinuousLinearMap.proj b ∘L ContinuousLinearMap.apply ℝ (Cfg → ℝ) f) T := by
    funext T; rfl
  have happ : (∑' n : ℕ, ((n.factorial : ℝ)⁻¹ • ((Λ * x) • P) ^ n)) f b =
      ∑' n : ℕ, ((n.factorial : ℝ)⁻¹ • ((Λ * x) • P) ^ n) f b := by
    have := congrFun hev (∑' n : ℕ, ((n.factorial : ℝ)⁻¹ • ((Λ * x) • P) ^ n))
    rw [this, ContinuousLinearMap.map_tsum _ hs]
    rfl
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [happ, segOpU, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [kernelU_iter, smul_pow, smul_apply, smul_apply,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, poissonW]
  ring

/-- The transfer of a segment is the semigroup of the generator. -/
theorem segOp_eq_exp (hR : 0 ≤ R) (hc : 0 ≤ c) (x : ℝ) (f : Cfg → ℝ) :
    segOp A K R c x f = NormedSpace.exp (x • genL A K R c) f := by
  rw [segOp_eq_segOpU, segOpU_eq_exp (unifRate_pos hR hc).ne']

/-- **Uniformization at any rate `Λ ≠ 0` gives the same operator.** -/
theorem segOpU_eq_segOp (hR : 0 ≤ R) (hc : 0 ≤ c) {Λ : ℝ} (hΛ : Λ ≠ 0) (x : ℝ) :
    segOpU A K R c Λ x = segOp A K R c x := by
  funext f
  rw [segOpU_eq_exp hΛ, segOp_eq_exp hR hc]

theorem segOp_zero (hR : 0 ≤ R) (hc : 0 ≤ c) (f : Cfg → ℝ) : segOp A K R c 0 f = f := by
  rw [segOp_eq_exp hR hc, zero_smul, NormedSpace.exp_zero]
  rfl

/-- **The semigroup property** in the length. -/
theorem segOp_add_length (hR : 0 ≤ R) (hc : 0 ≤ c) (x y : ℝ) (f : Cfg → ℝ) :
    segOp A K R c (x + y) f = segOp A K R c x (segOp A K R c y f) := by
  rw [segOp_eq_exp hR hc, segOp_eq_exp hR hc, segOp_eq_exp hR hc, add_smul,
    NormedSpace.exp_add_of_commute ((Commute.refl _).smul_left _ |>.smul_right _)]
  rfl

/-- **The backward equation**: `∂ₓ segOp x f = gen (segOp x f)`. -/
theorem hasDerivAt_segOp (hR : 0 ≤ R) (hc : 0 ≤ c) (f : Cfg → ℝ) (x : ℝ) :
    HasDerivAt (fun t => segOp A K R c t f) (gen A K R c (segOp A K R c x f)) x := by
  have h := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (genL A K R c) x).clm_apply
    (hasDerivAt_const x f)
  simp only [map_zero, add_zero] at h
  rw [segOp_eq_exp hR hc, ← genL_apply]
  convert h using 1
  · funext t; rw [segOp_eq_exp hR hc]
  · rfl

theorem hasDerivAt_segOp_apply (hR : 0 ≤ R) (hc : 0 ≤ c) (f : Cfg → ℝ) (b : Cfg) (x : ℝ) :
    HasDerivAt (fun t => segOp A K R c t f b) (gen A K R c (segOp A K R c x f) b) x :=
  hasDerivAt_pi.1 (hasDerivAt_segOp hR hc f x) b

theorem continuous_segOp_apply (hR : 0 ≤ R) (hc : 0 ≤ c) (f : Cfg → ℝ) (b : Cfg) :
    Continuous fun t => segOp A K R c t f b :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_segOp_apply hR hc f b x).continuousAt

end Exp

/-! ### The first-step equation against any clock -/

section FirstStep

variable {A K : Finset (Fin 4)} {R c : ℝ}

/-- The jumps out of `b`, weighted by their rates, applied to `g`. -/
def jumps (A : Finset (Fin 4)) (R : ℝ) (g : Cfg → ℝ) (b : Cfg) : ℝ :=
  (∑ p ∈ mergePairs A b, g (mergeCfg b p)) + R * ∑ l ∈ splitLabels A b, g (splitCfg b l)

/-- The total rate of the events of `b` (without the killing). -/
def evRate (A : Finset (Fin 4)) (R : ℝ) (b : Cfg) : ℝ :=
  (mergePairs A b).card + R * (splitLabels A b).card

theorem gen_eq_jumps (g : Cfg → ℝ) (b : Cfg) :
    gen A K R c g b = jumps A R g b - (evRate A R b + c * apart K b) * g b := by
  simp only [gen, jumps, evRate, totRate]

/-- **The first-step equation against any clock `λ`** (`supp:hudson`): with the killing
`k = c · apart K b` and the total rate `q` of the events of `b`, the transfer `V(x) = segOp x f b`
satisfies `V(x) = e^{-(λ + k) x} f(b) + ∫₀ˣ e^{-(λ + k) s} ((λ - q) V(x - s) + J(x - s)) ds`,
`J(t)` the jumps out of `b` applied to `segOp t f`. For `λ ≥ q` this is the first event of a clock
of rate `λ`, the killing running until it. -/
theorem segOp_firstStep (hR : 0 ≤ R) (hc : 0 ≤ c) (f : Cfg → ℝ) (b : Cfg) (lam x : ℝ) :
    segOp A K R c x f b =
      Real.exp (-(lam + c * apart K b) * x) * f b +
        ∫ s in (0 : ℝ)..x, Real.exp (-(lam + c * apart K b) * s) *
          ((lam - evRate A R b) * segOp A K R c (x - s) f b +
            jumps A R (segOp A K R c (x - s) f) b) := by
  set k := c * (apart K b : ℝ)
  set q := evRate A R b
  set W : ℝ → ℝ := fun t => segOp A K R c t f b
  set J : ℝ → ℝ := fun t => jumps A R (segOp A K R c t f) b
  have hJc : Continuous J := by
    simp only [J, jumps]
    refine Continuous.add (continuous_finsetSum _ fun p _ => ?_)
      (continuous_const.mul (continuous_finsetSum _ fun l _ => ?_))
    · exact continuous_segOp_apply hR hc f _
    · exact continuous_segOp_apply hR hc f _
  have hWc : Continuous W := continuous_segOp_apply hR hc f b
  have hW : ∀ t, HasDerivAt W (J t - (q + k) * W t) t := fun t => by
    have := hasDerivAt_segOp_apply (A := A) (K := K) hR hc f b t
    rwa [gen_eq_jumps] at this
  set F : ℝ → ℝ := fun u => Real.exp ((lam + k) * u) * W u
  set F' : ℝ → ℝ := fun u => Real.exp ((lam + k) * u) * ((lam - q) * W u + J u)
  have hF : ∀ u, HasDerivAt F (F' u) u := fun u => by
    have h1 : HasDerivAt (fun u => Real.exp ((lam + k) * u)) (Real.exp ((lam + k) * u) *
        (lam + k)) u := by
      have := ((hasDerivAt_id u).const_mul (lam + k)).exp
      simpa [mul_comm] using this
    convert h1.mul (hW u) using 1
    simp only [F']
    ring
  have hF'c : Continuous F' := by
    simp only [F']
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      ((continuous_const.mul hWc).add hJc)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hF u)
    (hF'c.intervalIntegrable 0 x)
  have hW0 : W 0 = f b := by simp only [W, segOp_zero hR hc]
  have hsub : ∫ s in (0 : ℝ)..x, Real.exp (-(lam + k) * s) * ((lam - q) * W (x - s) + J (x - s)) =
      Real.exp (-(lam + k) * x) * ∫ u in (0 : ℝ)..x, F' u := by
    rw [← intervalIntegral.integral_const_mul]
    have e : ∀ s, Real.exp (-(lam + k) * s) * ((lam - q) * W (x - s) + J (x - s)) =
        Real.exp (-(lam + k) * x) * F' (x - s) := fun s => by
      simp only [F']
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring
    simp only [e]
    rw [intervalIntegral.integral_comp_sub_left (fun u => Real.exp (-(lam + k) * x) * F' u)]
    simp
  show W x = _ + ∫ s in (0 : ℝ)..x, Real.exp (-(lam + k) * s) * ((lam - q) * W (x - s) + J (x - s))
  rw [hsub, hint]
  simp only [F, hW0, mul_zero, Real.exp_zero, one_mul]
  rw [mul_sub, ← mul_assoc, ← Real.exp_add,
    show -(lam + k) * x + (lam + k) * x = 0 by ring, Real.exp_zero, one_mul]
  ring

end FirstStep

/-! ### The root population -/

section Root

variable {K : Finset (Fin 4)} {R c : ℝ}

theorem iter_one_antitone (hR : 0 ≤ R) (hc : 0 ≤ c) (b : Cfg) :
    Antitone fun n : ℕ => (kernel univ K R c)^[n] (fun _ => 1) b := by
  refine antitone_nat_of_succ_le fun n => ?_
  have h : ∀ z, (kernel univ K R c) (fun _ => 1) z ≤ 1 := kernel_one_le hR hc
  rw [Function.iterate_succ_apply]
  exact iter_mono hR hc h n b

/-- **The root value is the decreasing limit of `Pⁿ 1`.** -/
theorem tendsto_rootValK (hR : 0 ≤ R) (hc : 0 ≤ c) (b : Cfg) :
    Filter.Tendsto (fun n : ℕ => (kernel univ K R c)^[n] (fun _ => 1) b) Filter.atTop
      (nhds (rootValK K R c b)) :=
  tendsto_atTop_ciInf (iter_one_antitone hR hc b) (bddBelow_root hR hc b)

/-- **The root value is a fixed point of the kernel.** -/
theorem rootValK_fixed (hR : 0 ≤ R) (hc : 0 ≤ c) (b : Cfg) :
    kernel univ K R c (rootValK K R c) b = rootValK K R c b := by
  have h1 : Filter.Tendsto (fun n : ℕ => kernel univ K R c
      ((kernel univ K R c)^[n] (fun _ => 1)) b) Filter.atTop
      (nhds (kernel univ K R c (rootValK K R c) b)) := by
    simp only [kernel_eq]
    have hT : ∀ z, Filter.Tendsto (fun n : ℕ => (kernel univ K R c)^[n] (fun _ => 1) z)
        Filter.atTop (nhds (rootValK K R c z)) := tendsto_rootValK hR hc
    refine ((tendsto_const_nhds.mul (hT b)).add (((tendsto_finsetSum _ fun p _ => hT _).add
      (tendsto_const_nhds.mul (tendsto_finsetSum _ fun l _ => hT _))).div_const _))
  have h2 : Filter.Tendsto (fun n : ℕ => kernel univ K R c
      ((kernel univ K R c)^[n] (fun _ => 1)) b) Filter.atTop (nhds (rootValK K R c b)) := by
    have := (tendsto_rootValK (K := K) hR hc b).comp (Filter.tendsto_add_atTop_nat 1)
    refine this.congr fun n => ?_
    simp only [Function.comp_apply, Function.iterate_succ_apply']
  exact tendsto_nhds_unique h1 h2

/-- **The root value solves the backward equation** `gen V = 0`. -/
theorem gen_rootValK (hR : 0 ≤ R) (hc : 0 ≤ c) (b : Cfg) :
    gen univ K R c (rootValK K R c) b = 0 := by
  have h := rootValK_fixed (K := K) hR hc b
  rw [kernel_eq_kernelU, kernelU] at h
  have hu := (unifRate_pos hR hc).ne'
  have : gen univ K R c (rootValK K R c) b / unifRate R c = 0 := by linarith
  rcases div_eq_zero_iff.1 this with h' | h'
  · exact h'
  · exact absurd h' hu

/-- **Uniqueness of the root value** (`supp:hudson`): a function bounded on the canonical
configurations, equal to `1` on those where both pairs have merged, and solving `gen H = 0` on
them, is the root value there. -/
theorem rootValK_unique (hR : 0 ≤ R) (hc : 0 ≤ c) {H : Cfg → ℝ} {C : ℝ}
    (hB : ∀ z, Canonical z → |H z| ≤ C)
    (h1 : ∀ z, Canonical z → z 0 = z 1 → z 2 = z 3 → H z = 1)
    (hH : ∀ z, Canonical z → gen univ univ R c H z = 0) {z : Cfg} (hz : Canonical z) :
    H z = rootValK univ R c z := by
  classical
  have hΛ := unifRate_pos hR hc
  have hInv : ∀ y, Canonical y → Inv univ y := fun y hy => ⟨hy, fun _ => by simp⟩
  set D : Cfg → ℝ := fun y => if Canonical y then rootValK univ R c y - H y else 0
  have hfixH : ∀ y, Canonical y → kernel univ univ R c H y = H y := fun y hy => by
    rw [kernel_eq_kernelU, kernelU, hH y hy, zero_div, add_zero]
  -- `D` is a fixed point on the canonical configurations
  have hfixD : ∀ y, Canonical y → kernel univ univ R c D y = D y := by
    intro y hy
    have hS := evClosed_inv (univ : Finset (Fin 4))
    rw [kernel_congr hS (g := fun y => rootValK univ R c y - H y)
      (fun y hy' => by simp only [D, ite_eq_left hy'.1]) (hInv y hy)]
    have e : (fun y => rootValK univ R c y - H y) = rootValK univ R c - H := rfl
    rw [e, kernel_sub, rootValK_fixed hR hc, hfixH y hy]
    simp only [D, ite_eq_left hy]
  have hiterD : ∀ n y, Canonical y → (kernel univ univ R c)^[n] D y = D y := by
    intro n
    induction n with
    | zero => intro y _; rfl
    | succ n ih =>
      intro y hy
      rw [Function.iterate_succ_apply']
      rw [kernel_congr (evClosed_inv univ) (g := D) (fun y hy' => ih y hy'.1) (hInv y hy)]
      exact hfixD y hy
  -- the bound by the statuses of the pairs
  set C' := C + 1
  have hC : 0 ≤ C := (abs_nonneg _).trans (hB z hz)
  set g : Bool → ℝ := fun s => if s then 0 else 1
  set G : Cfg → ℝ := fun y => C' * (g (st1 y) + g (st2 y))
  have hG0 : ∀ y, 0 ≤ G y := fun y => by
    simp only [G, g]; split_ifs <;> positivity
  have hDG : ∀ y, |D y| ≤ G y := by
    intro y
    by_cases hy : Canonical y
    · have hr0 := rootValK_nonneg (K := univ) hR hc y
      have hr1 := rootValK_le_one (K := univ) hR hc y
      by_cases h0 : y 0 = y 1
      · by_cases h2 : y 2 = y 3
        · have hroot : rootValK univ R c y = 1 := by
            rw [rootValK_agree (K' := {2, 3}) ((evClosed_inv univ).and (evClosed_merged1 univ))
              (fun b hb => by
                exact (apart_of_merged1 hb.2 (by decide))) ⟨hInv y hy, h0⟩]
            rw [rootValK_lump (evClosed_inv univ) (K := {2, 3}) (k := c * 2)
              (fun b hb g => by rw [kernel_lump2 subset_rfl hb g]; simp) (by positivity)
              (by linarith) hR hc (hInv y hy)]
            simp [rootLump, st2, h2]
          simp only [D, ite_eq_left hy, hroot, h1 y hy h0 h2, sub_self, abs_zero]
          exact hG0 y
        · have : G y = C' * (g (st1 y) + 1) := by
            simp only [G, g, st2, decide_eq_false h2]; rfl
          rw [this]
          have : 0 ≤ g (st1 y) := by simp only [g]; split_ifs <;> norm_num
          simp only [D, ite_eq_left hy]
          have := hB y hy
          rw [abs_le] at this ⊢
          constructor <;> nlinarith
      · have : G y = C' * (1 + g (st2 y)) := by
          simp only [G, g, st1, decide_eq_false h0]; rfl
        rw [this]
        have : 0 ≤ g (st2 y) := by simp only [g]; split_ifs <;> norm_num
        simp only [D, ite_eq_left hy]
        have := hB y hy
        rw [abs_le] at this ⊢
        constructor <;> nlinarith
    · simp only [D, ite_eq_right hy, abs_zero]; exact hG0 y
  -- the iterates of `G` without killing decay
  set a := 1 - 1 / unifRate R c
  have ha0 : 0 ≤ a := by
    simp only [a]; rw [sub_nonneg, div_le_one hΛ]; unfold unifRate; linarith
  have ha1 : a < 1 := by simp only [a]; have := one_div_pos.2 hΛ; linarith
  have hlump : ∀ (st : Cfg → Bool), (∀ y, Inv univ y → ∀ g' : Bool → ℝ,
      kernel univ ∅ R c (fun y => g' (st y)) y = lumpK 1 (c * 0) (unifRate R c) g' (st y)) →
      ∀ n, (kernel univ ∅ R c)^[n] (fun y => g (st y)) z ≤ a ^ n := by
    intro st hst n
    rw [iter_lump (evClosed_inv univ) hst n g (hInv z hz)]
    cases st z
    · rw [lumpK_iter_false1 (by norm_num) hΛ.ne']
      simp [g, a]
    · rw [lumpK_iter_true]; simp only [g, ite_true]; exact pow_nonneg ha0 n
  have hl1 := hlump st1 fun y hy g' => by rw [kernel_lump1 (empty_subset _) hy g']; simp
  have hl2 := hlump st2 fun y hy g' => by rw [kernel_lump2 (empty_subset _) hy g']; simp
  have hbound : ∀ n, |D z| ≤ C' * (2 * a ^ n) := by
    intro n
    have hneg : ∀ y, -G y ≤ D y := fun y => by have := hDG y; rw [abs_le] at this; linarith
    have hpos : ∀ y, D y ≤ G y := fun y => by have := hDG y; rw [abs_le] at this; linarith
    have hup := iter_mono (A := univ) (K := univ) hR hc hpos n z
    have hlo := iter_mono (A := univ) (K := univ) hR hc hneg n z
    rw [show (fun y => -G y) = (-1 : ℝ) • G by funext y; simp, iter_smul] at hlo
    simp only [Pi.smul_apply, smul_eq_mul] at hlo
    rw [hiterD n z hz] at hup hlo
    have hk := iter_kill (A := univ) (empty_subset univ) hR hc hG0 n z
    have hGsplit : G = C' • ((fun y => g (st1 y)) + fun y => g (st2 y)) := by
      funext y; simp [G]
    have hGn : (kernel univ ∅ R c)^[n] G z = C' * ((kernel univ ∅ R c)^[n] (fun y => g (st1 y)) z +
        (kernel univ ∅ R c)^[n] (fun y => g (st2 y)) z) := by
      rw [hGsplit, iter_smul, iter_add]; rfl
    have hC'0 : 0 ≤ C' := by linarith
    have := mul_le_mul_of_nonneg_left (add_le_add (hl1 n) (hl2 n)) hC'0
    rw [abs_le]
    constructor <;> nlinarith
  have hlim : Filter.Tendsto (fun n : ℕ => C' * (2 * a ^ n)) Filter.atTop (nhds 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one ha0 ha1).const_mul 2 |>.const_mul C'
    simpa using this
  have h0 : |D z| ≤ 0 := ge_of_tendsto' hlim hbound
  have : D z = 0 := abs_nonpos_iff.1 h0
  simp only [D, ite_eq_left hz] at this
  linarith

end Root

/-! ### The forms of the first step used on the side of the coalescent with recombination -/

section HudsonForms

/-- The jumps of the chain from `b`, averaged against a clock of rate `Λ'`: each event with
probability its rate over `Λ'`, and no event with the rest. -/
def jumpAvg (A : Finset (Fin 4)) (R Λ' : ℝ) (g : Cfg → ℝ) (b : Cfg) : ℝ :=
  ((∑ p ∈ mergePairs A b, g (mergeCfg b p)) + R * ∑ l ∈ splitLabels A b, g (splitCfg b l) +
    (Λ' - ((mergePairs A b).card + R * (splitLabels A b).card)) * g b) / Λ'

/-- **The first jump against a faster clock** of rate `Λ'`, the killing a factor during the
holding time. -/
theorem segOp_firstJump {A K : Finset (Fin 4)} {R c Λ' x : ℝ} (hR : 0 ≤ R) (hc : 0 ≤ c)
    (_hx : 0 ≤ x) (hΛ' : 6 + 2 * R ≤ Λ') (f : Cfg → ℝ) (b : Cfg) :
    segOp A K R c x f b =
      Real.exp (-(Λ' + c * apart K b) * x) * f b +
        ∫ w in (0 : ℝ)..x, Λ' * Real.exp (-(Λ' + c * apart K b) * w) *
          jumpAvg A R Λ' (segOp A K R c (x - w) f) b := by
  have hΛ : Λ' ≠ 0 := by linarith
  rw [segOp_firstStep (A := A) (K := K) hR hc f b Λ' x]
  congr 1
  refine intervalIntegral.integral_congr fun w _ => ?_
  simp only [jumpAvg, jumps, evRate]
  field_simp
  ring

/-- The root value is a fixed point of the kernel. -/
theorem kernel_rootVal {R c : ℝ} (hR : 0 ≤ R) (hc : 0 ≤ c) :
    kernel univ univ R c (rootVal R c) = rootVal R c := by
  funext b
  rw [rootVal_eq_rootValK]
  exact rootValK_fixed hR hc b

/-- The root value is `1` once both pairs have merged. -/
theorem rootVal_eq_one {R c : ℝ} (_hR : 0 ≤ R) (_hc : 0 ≤ c) {b : Cfg} (h01 : b 0 = b 1)
    (h23 : b 2 = b 3) : rootVal R c b = 1 := by
  set S : Cfg → Prop := fun z => z 0 = z 1 ∧ z 2 = z 3
  have hS : EvClosed univ S := (evClosed_merged1 univ).and (evClosed_merged2 univ)
  have hap : ∀ z, S z → apart univ z = 0 := by
    intro z hz
    rw [apart, card_eq_zero, filter_eq_empty_iff]
    intro i _
    fin_cases i <;> simp [partner, hz.1, hz.2]
  have hiter : ∀ n z, S z → (kernel univ univ R c)^[n] (fun _ => 1) z = 1 := by
    intro n
    induction n with
    | zero => intro z _; rfl
    | succ n ih =>
      intro z hz
      rw [Function.iterate_succ_apply',
        kernel_congr hS (g := fun _ => 1) (fun y hy => ih y hy) hz, kernel_const, hap z hz]
      simp
  rw [rootVal]
  simp only [hiter _ b ⟨h01, h23⟩]
  exact ciInf_const

/-- **A lone atom** only accumulates its killing. -/
theorem popOp_alone {a : Fin 4} {b : Cfg} (ha : ∀ i, b i = a ↔ i = a) {lam R : ℝ}
    (hlam : 0 ≤ lam) (hR : 0 ≤ R) (ss : List Seg) (hss : ∀ s ∈ ss, 0 ≤ s.1 ∧ 0 ≤ s.2)
    (f : Cfg → ℝ) : popOp {a} lam R ss f b = Real.exp (-lam * segSU ss) * f b := by
  have hba : b a = a := (ha a).2 rfl
  have hm : mergePairs {a} b = ∅ := by
    rw [mergePairs, filter_eq_empty_iff]
    rintro ⟨l, l'⟩ _ ⟨hlt, -, -, hl, hl'⟩
    simp only [mem_singleton] at hl hl' hlt
    rw [hl, hl'] at hlt
    exact lt_irrefl _ hlt
  have hs : splitLabels {a} b = ∅ := by
    rw [splitLabels, filter_eq_empty_iff]
    rintro l _ ⟨hl2, -, hlA, hmix⟩
    rw [mem_singleton] at hlA
    subst hlA
    rcases hmix with h | h
    · have := (ha 2).1 h; rw [← this] at hl2; exact absurd hl2 (by decide)
    · have := (ha 3).1 h; rw [← this] at hl2; exact absurd hl2 (by decide)
  have hap : apart {a} b = 1 := by
    rw [apart, filter_singleton, ite_eq_left, card_singleton]
    rw [hba]
    intro h
    have := (ha (partner a)).1 h.symm
    revert this
    fin_cases a <;> decide
  have hkernel : ∀ {c : ℝ} (g : Cfg → ℝ),
      kernel {a} {a} R c g b = (1 - c / unifRate R c) * g b := by
    intro c g
    rw [kernel_eq, totRate, hm, hs, hap]
    simp
  have hiter : ∀ {c : ℝ} (n : ℕ) (g : Cfg → ℝ),
      (kernel {a} {a} R c)^[n] g b = (1 - c / unifRate R c) ^ n * g b := by
    intro c n
    induction n with
    | zero => intro g; simp
    | succ n ih =>
      intro g
      rw [Function.iterate_succ_apply', hkernel, ih, pow_succ]
      ring
  rw [popOp_eq_popOpK]
  induction ss generalizing f with
  | nil => simp [popOpK, segSU]
  | cons s ss ih =>
    have hs1 := hss s List.mem_cons_self
    have hrest : ∀ t ∈ ss, 0 ≤ t.1 ∧ 0 ≤ t.2 := fun t ht => hss t (List.mem_cons_of_mem _ ht)
    have hc : 0 ≤ lam * s.2 := mul_nonneg hlam hs1.2
    have hu := unifRate_pos hR hc
    simp only [popOpK, segOp]
    simp only [hiter]
    rw [show (fun n => poissonW (unifRate R (lam * s.2) * s.1) n *
        ((1 - lam * s.2 / unifRate R (lam * s.2)) ^ n * popOpK {a} {a} lam R ss f b)) =
      fun n => (poissonW (unifRate R (lam * s.2) * s.1) n *
        (1 - lam * s.2 / unifRate R (lam * s.2)) ^ n) * popOpK {a} {a} lam R ss f b from
        funext fun n => by ring, tsum_mul_right, tsum_poissonW_pow, ih hrest, segSU_cons,
      ← mul_assoc, ← Real.exp_add]
    congr 2
    field_simp
    ring

end HudsonForms

/-! ### Populations -/

theorem popOpK_append (A K : Finset (Fin 4)) (lam R : ℝ) :
    ∀ (ss ss' : List Seg) (f : Cfg → ℝ),
      popOpK A K lam R (ss ++ ss') f = popOpK A K lam R ss (popOpK A K lam R ss' f)
  | [], _, _ => rfl
  | s :: ss, ss', f => by
    simp only [List.cons_append, popOpK, popOpK_append A K lam R ss ss' f]

theorem popOp_append (A : Finset (Fin 4)) (lam R : ℝ) (ss ss' : List Seg) (f : Cfg → ℝ) :
    popOp A lam R (ss ++ ss') f = popOp A lam R ss (popOp A lam R ss' f) := by
  simp only [popOp_eq_popOpK, popOpK_append]

/-- Two consecutive segments of the same rate are one segment. -/
theorem popOpK_merge_segs (A K : Finset (Fin 4)) {lam R : ℝ} (hlam : 0 ≤ lam) (hR : 0 ≤ R)
    {x y μ : ℝ} (hμ : 0 ≤ μ) (ss : List Seg) (f : Cfg → ℝ) :
    popOpK A K lam R ((x, μ) :: (y, μ) :: ss) f = popOpK A K lam R ((x + y, μ) :: ss) f := by
  simp only [popOpK]
  rw [segOp_add_length hR (mul_nonneg hlam hμ)]

end Caster.Hudson.PairUnit
