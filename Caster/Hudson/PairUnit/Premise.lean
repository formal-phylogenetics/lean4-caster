module

public import Caster.Hudson.PairUnit.Internal
public import Caster.Weights

/-!
# Premise 3 for a pair unit under the coalescent with recombination

Zhang, Nielsen, Mirarab (2025), main text p. 8, supplementary p. S5 (`supp:hudson`): "CASTER can
be shown statistically consistent under the Hudson coalescent model". For CASTER-pair the unit is a
pair of sites that share their substitution parameters (rate field, frequencies, rate matrix); its
two sites have the genealogies of the two-locus coalescent, with a recombination rate between
them. Premise 3 of Theorem 1 for one such unit: on every quartet the expected weight of the
species tree's quartet tree exceeds that of each alternative, for every recombination rate, with a
margin that does not depend on the recombination rates.

## The quartet

A `PairTree` is the rooted species tree of a quartet `a, b, c, d = 0, 1, 2, 3` with the split
`ab|cd`: the caterpillar `(((a, b), c), d)` or the balanced tree `((a, b), (c, d))`, with the
substitution-unit (SU) length of each pendant branch, and each other population cut into segments
of constant substitution rate (`Seg`): `pop1` above the node `ab` (to the node `abc`, or to the
root), `pop2` above the node `abc` (caterpillar) or `cd` (balanced), and the root population, of
finite segments `rootSegs` and then of rate `rootRate` for ever. `Recomb` gives the recombination
rate between the two sites in each of these populations.

* `pairValue T ρ lam x y z w`: `E[exp (-lam (d_{G₁}(x, y) + d_{G₂}(z, w)))]` for the chain of
  `Caster.Hudson.PairUnit.Chain`: the first site of `x, y` are the atoms `0, 1`, the second site of
  `z, w` the atoms `2, 3`.
* `chainWeight T ρ lam p t`: the expected LM weight `-8p² + 4p² (F(xy, zw) + F(zw, xy))` of the
  topology `t = xy|zw` for a lumping with `p = π_κ (1 - π_κ)` and lumped rate `lam` (Lemma A).
* `pairBound T lam`: the margin, which does not depend on the recombination rates.

## The argument

* **Lemma A** (`lemmaA`): for two sites with independent pattern laws whose classes differ at
  `u, v` with probability `2p (1 - Aᵢ(u, v))`, the expected `lmWeight` of `xy|zw` is
  `-8p² + 4p² (A₁(xy) A₂(zw) + A₂(xy) A₁(zw)) + 4p² (A₁(xy) + A₁(zw) - A₂(xy) - A₂(zw))`.
* **Lemma C** (`kernel_lump1`, `kernel_lump2`, and their integrated forms `rootFnK_lump2`,
  `cat2_lump`, …): from any configuration in which a pair of atoms is apart, the time at which
  they meet does not depend on the recombination rate nor on the other atoms.
* **Lemma D** (`true01_init`, …, `alt02_init`, …): below the top `τ*` of the quartet's internal
  edge, the true pairs stay apart with probability `p0 = e^{-x}` (`pairCoeffs_fst`), and once
  merged they are no longer killed (`refund_ge`); an alternative's atoms are all apart at `τ*` with
  probability at least `p0`, and its killing below `τ*` does not depend on the path.
* **Lemma E**: the configurations with all atoms apart at `τ*` have the same value for the true
  topology and the alternatives: the atoms are numbered (`atomOf`) so that they are the same
  configuration, and the populations above `τ*` move the same atoms.
* **Lemma F** (`catFn3_le`, `catFn3_m01`, `rootFn_le2`, `rootFn_m01`, …): every configuration of
  an alternative at `τ*` is worth at most the value `U` of the pair that meets last alone; every
  configuration of the true topology with a merged pair at least `U`.
* **The gaps** (`gap_cat3`, `gap_cat1`, `gap_bal3`, `gap_bal1`): for each rooted shape and each
  numbering of the atoms, the value of the true topology exceeds that of each alternative by at
  least `pairBound T lam`.

## Main results

* `chainWeight_gap` (part (b)), `pairBound_nonneg`, `pairBound_pos`, `chainWeight_lt` (part (a)):
  the theorem on the chain.
* `integral_pairWeight`: under a law of the two genealogies that the chain describes
  (`PairUnitLaw`), the expected `lmWeight` of each topology is `chainWeight`.
* `premise3_pairUnit`, `premise3_lm1`, `premise3_pairUnit_sum`: premise 3 for a pair unit, for one
  lumping, for `lm1Weight`, and for the weights summed over lumpings (LM1 + LM2 + LM3 under F81
  and K81).

The rates of a population are constant on finitely many segments.
-/

@[expose] public noncomputable section

open Finset MeasureTheory Phylogenetics

namespace Caster.Hudson.PairUnit

/-! ### The quartet -/

/-- **The rooted quartet species tree of a pair unit**, leaves `a, b, c, d = 0, 1, 2, 3`, split
`ab|cd`. -/
structure PairTree where
  /-- `false`: the caterpillar `(((a, b), c), d)`; `true`: the balanced tree `((a, b), (c, d))`. -/
  balanced : Bool
  /-- The SU length of each pendant branch, from the leaf to the first node above it. -/
  pend : Fin 4 → ℝ
  /-- The population above the node `ab`, from the bottom up. -/
  pop1 : List Seg
  /-- The population above the node `abc` (caterpillar) or `cd` (balanced). -/
  pop2 : List Seg
  /-- The finite segments of the root population. -/
  rootSegs : List Seg
  /-- The substitution rate of the root population above its finite segments. -/
  rootRate : ℝ

/-- The recombination rates between the two sites, per CU and per lineage, in `pop1`, `pop2` and
the root population. -/
structure Recomb where
  /-- In `pop1`. -/
  r1 : ℝ
  /-- In `pop2`. -/
  r2 : ℝ
  /-- In the root population. -/
  r3 : ℝ

/-- Nonnegative lengths and rates. -/
def PairTree.Valid (T : PairTree) : Prop :=
  (∀ s ∈ T.pop1 ++ T.pop2 ++ T.rootSegs, 0 ≤ s.1 ∧ 0 ≤ s.2) ∧ 0 ≤ T.rootRate

/-- Nonnegative recombination rates. -/
def Recomb.Valid (ρ : Recomb) : Prop := 0 ≤ ρ.r1 ∧ 0 ≤ ρ.r2 ∧ 0 ≤ ρ.r3

/-- The atom of each species for the first site of `x, y` and the second site of `z, w`. -/
def atomOf (x y z w : Fin 4) (s : Fin 4) : Fin 4 :=
  if s = x then 0 else if s = y then 1 else if s = z then 2 else if s = w then 3 else 0

/-- **`E[exp (-lam (d_{G₁}(x, y) + d_{G₂}(z, w)))]` under the chain**: the pendant branches, then
the populations of the quartet, each moving the atoms of the species below it. -/
def pairValue (T : PairTree) (ρ : Recomb) (lam : ℝ) (x y z w : Fin 4) : ℝ :=
  let act : Finset (Fin 4) → Finset (Fin 4) := fun S => S.image (atomOf x y z w)
  let root : Cfg → ℝ :=
    popOp univ lam ρ.r3 T.rootSegs (rootVal ρ.r3 (lam * T.rootRate))
  Real.exp (-lam * ∑ s, T.pend s) *
    (if T.balanced then
      popOp (act {0, 1}) lam ρ.r1 T.pop1 (popOp (act {2, 3}) lam ρ.r2 T.pop2 root) Cfg.init
    else
      popOp (act {0, 1}) lam ρ.r1 T.pop1 (popOp (act {0, 1, 2}) lam ρ.r2 T.pop2 root) Cfg.init)

/-- The three topologies of the quartet. -/
inductive QTopo where
  | ab_cd
  | ac_bd
  | ad_bc
  deriving DecidableEq

/-- The leaves `x, y, z, w` of the topology `xy|zw`. -/
def QTopo.leaves : QTopo → Fin 4 × Fin 4 × Fin 4 × Fin 4
  | .ab_cd => (0, 1, 2, 3)
  | .ac_bd => (0, 2, 1, 3)
  | .ad_bc => (0, 3, 1, 2)

/-- **The expected LM weight of a topology** for a lumping with `p = π_κ (1 - π_κ)` and lumped
rate `lam`: `-8p² + 4p² (F(xy, zw) + F(zw, xy))` (Lemma A with equal one-site laws). -/
def chainWeight (T : PairTree) (ρ : Recomb) (lam p : ℝ) (t : QTopo) : ℝ :=
  -8 * p ^ 2 + 4 * p ^ 2 *
    (pairValue T ρ lam t.leaves.1 t.leaves.2.1 t.leaves.2.2.1 t.leaves.2.2.2 +
      pairValue T ρ lam t.leaves.2.2.1 t.leaves.2.2.2 t.leaves.1 t.leaves.2.1)

/-! ### The margin -/

/-- The value of one pair of atoms apart at the bottom of the root population. -/
def rootPair (T : PairTree) (lam : ℝ) : ℝ :=
  (pairCoeffs lam T.rootSegs).1 / (1 + 2 * lam * T.rootRate) + (pairCoeffs lam T.rootSegs).2

/-- **The value `U`** of the pair that meets last, alone, from the top `τ*` of the internal edge:
in the caterpillar one of its atoms crosses `pop2` (the other is in the pendant of `d`). -/
def pairU (T : PairTree) (lam : ℝ) : ℝ :=
  if T.balanced then rootPair T lam else Real.exp (-lam * segSU T.pop2) * rootPair T lam

/-- **The margin** of premise 3, which does not depend on the recombination rates: what the true
topology gains over `e^{-κ} (p0 V(S0) + (1 - p0) U)` because the killing of a true pair stops when
it merges below `τ*` (and, in the balanced tree, because both pairs may merge). -/
def pairBound (T : PairTree) (lam : ℝ) : ℝ :=
  let pref := Real.exp (-lam * ∑ s, T.pend s)
  let U := pairU T lam
  let c1 := pairCoeffs lam T.pop1
  let c2 := pairCoeffs lam T.pop2
  let k1 := Real.exp (-(2 * lam) * segSU T.pop1)
  let k2 := Real.exp (-(2 * lam) * segSU T.pop2)
  if T.balanced then
    pref * (((c1.1 + c1.2) * (c2.1 + c2.2) - k1 * k2) * U + c1.2 * c2.2 * (1 - U))
  else pref * U * (c1.2 - k1 * (1 - Real.exp (-segLength T.pop1)))

/-! ### The populations above `τ*` (Lemmas C, E, F) -/

section Upper

variable {T : PairTree} {ρ : Recomb} {lam : ℝ}

theorem PairTree.Valid.segs1 (hT : T.Valid) : SegsValid T.pop1 :=
  fun s hs => hT.1 s (by simp [hs])

theorem PairTree.Valid.segs2 (hT : T.Valid) : SegsValid T.pop2 :=
  fun s hs => hT.1 s (by simp [hs])

theorem PairTree.Valid.segsR (hT : T.Valid) : SegsValid T.rootSegs :=
  fun s hs => hT.1 s (by simp [hs])

/-- The root population with the killed atoms `K`. -/
def rootFnK (K : Finset (Fin 4)) (T : PairTree) (ρ : Recomb) (lam : ℝ) : Cfg → ℝ :=
  popOpK univ K lam ρ.r3 T.rootSegs (rootValK K ρ.r3 (lam * T.rootRate))

theorem inv_univ {z : Cfg} (hz : Canonical z) : Inv univ z := ⟨hz, fun _ => by simp⟩

section Hyp

variable (hT : T.Valid) (hρ : ρ.Valid) (hlam : 0 ≤ lam)
include hT hρ hlam

theorem rootFnK_nonneg (K : Finset (Fin 4)) (z : Cfg) : 0 ≤ rootFnK K T ρ lam z :=
  popOpK_nonneg hlam hρ.2.2 hT.segsR
    (rootValK_nonneg hρ.2.2 (mul_nonneg hlam hT.2)) z

theorem rootFnK_le_one (K : Finset (Fin 4)) (z : Cfg) : rootFnK K T ρ lam z ≤ 1 :=
  popOpK_le_one hlam hρ.2.2 hT.segsR (rootValK_le_one hρ.2.2 (mul_nonneg hlam hT.2)) z

theorem rootFnK_kill {K K' : Finset (Fin 4)} (hK : K ⊆ K') (z : Cfg) :
    rootFnK K' T ρ lam z ≤ rootFnK K T ρ lam z :=
  (popOpK_kill hK hlam hρ.2.2 hT.segsR
      (rootValK_nonneg hρ.2.2 (mul_nonneg hlam hT.2)) z).trans
    (popOpK_mono hlam hρ.2.2 hT.segsR
      (rootValK_kill hK hρ.2.2 (mul_nonneg hlam hT.2)) z)

/-- **Lemma C in the root, second pair**. -/
theorem rootFnK_lump2 {z : Cfg} (hz : Inv univ z) :
    rootFnK {2, 3} T ρ lam z =
      lumpPop 1 2 lam T.rootSegs (rootLump (lam * T.rootRate * 2)) (st2 z) := by
  have hl : ∀ c, 0 ≤ c → ∀ b, Inv univ b → ∀ g : Bool → ℝ,
      kernel univ {2, 3} ρ.r3 c (fun b => g (st2 b)) b =
        lumpK 1 (c * 2) (unifRate ρ.r3 c) g (st2 b) := by
    intro c _ b hb g
    rw [kernel_lump2 subset_rfl hb g]
    simp
  have hc := mul_nonneg hlam hT.2
  unfold rootFnK
  rw [popOpK_congr (evClosed_inv univ) T.rootSegs
    (g := fun b => rootLump (lam * T.rootRate * 2) (st2 b))
    (fun b hb => rootValK_lump (evClosed_inv univ) (hl _ hc) (by positivity) (by linarith)
      hρ.2.2 hc hb) hz]
  exact popOpK_lump (evClosed_inv univ) hl (Or.inr rfl) (by norm_num) hlam hρ.2.2 hT.segsR _ hz

/-- **Lemma C in the root, first pair**. -/
theorem rootFnK_lump1 {z : Cfg} (hz : Inv univ z) :
    rootFnK {0, 1} T ρ lam z =
      lumpPop 1 2 lam T.rootSegs (rootLump (lam * T.rootRate * 2)) (st1 z) := by
  have hl : ∀ c, 0 ≤ c → ∀ b, Inv univ b → ∀ g : Bool → ℝ,
      kernel univ {0, 1} ρ.r3 c (fun b => g (st1 b)) b =
        lumpK 1 (c * 2) (unifRate ρ.r3 c) g (st1 b) := by
    intro c _ b hb g
    rw [kernel_lump1 subset_rfl hb g]
    simp
  have hc := mul_nonneg hlam hT.2
  unfold rootFnK
  rw [popOpK_congr (evClosed_inv univ) T.rootSegs
    (g := fun b => rootLump (lam * T.rootRate * 2) (st1 b))
    (fun b hb => rootValK_lump (evClosed_inv univ) (hl _ hc) (by positivity) (by linarith)
      hρ.2.2 hc hb) hz]
  exact popOpK_lump (evClosed_inv univ) hl (Or.inr rfl) (by norm_num) hlam hρ.2.2 hT.segsR _ hz

end Hyp

theorem lumpPop_root_false (T : PairTree) (lam : ℝ) :
    lumpPop 1 2 lam T.rootSegs (rootLump (lam * T.rootRate * 2)) false = rootPair T lam := by
  rw [(lumpPop_one lam T.rootSegs _).1, rootPair]
  simp only [rootLump, Bool.false_eq_true, ite_false, ite_true]
  rw [show 1 + lam * T.rootRate * 2 = 1 + 2 * lam * T.rootRate by ring]
  ring

theorem lumpPop_root_true (T : PairTree) (lam : ℝ) :
    lumpPop 1 2 lam T.rootSegs (rootLump (lam * T.rootRate * 2)) true = 1 := by
  rw [(lumpPop_one lam T.rootSegs _).2]
  simp [rootLump]

/-- The atoms of the first pair merged: the other atoms are killed as in `rootFnK {2, 3}`. -/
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

section Hyp2

variable (hT : T.Valid) (hρ : ρ.Valid) (hlam : 0 ≤ lam)
include hT hρ hlam

/-- **Lemma F in the root**: the second pair apart, the root is worth at most `rootPair`. -/
theorem rootFn_le2 {z : Cfg} (hz : Canonical z) (h : z 2 ≠ z 3) :
    rootFnK univ T ρ lam z ≤ rootPair T lam := by
  refine (rootFnK_kill hT hρ hlam (subset_univ ({2, 3} : Finset (Fin 4))) z).trans_eq ?_
  rw [rootFnK_lump2 hT hρ hlam (inv_univ hz), show st2 z = false from decide_eq_false h,
    lumpPop_root_false]

theorem rootFn_le1 {z : Cfg} (hz : Canonical z) (h : z 0 ≠ z 1) :
    rootFnK univ T ρ lam z ≤ rootPair T lam := by
  refine (rootFnK_kill hT hρ hlam (subset_univ ({0, 1} : Finset (Fin 4))) z).trans_eq ?_
  rw [rootFnK_lump1 hT hρ hlam (inv_univ hz), show st1 z = false from decide_eq_false h,
    lumpPop_root_false]

omit hT hρ hlam in
/-- The first pair merged: the root is `rootFnK {2, 3}` there. -/
theorem rootFn_eq2 {z : Cfg} (hz : Canonical z) (h0 : z 0 = z 1) :
    rootFnK univ T ρ lam z = rootFnK {2, 3} T ρ lam z := by
  have hS : EvClosed univ fun b => Inv univ b ∧ b 0 = b 1 :=
    (evClosed_inv univ).and (evClosed_merged1 univ)
  have hK : ∀ b, (Inv univ b ∧ b 0 = b 1) → apart univ b = apart {2, 3} b :=
    fun b hb => apart_of_merged1 hb.2 (by decide)
  unfold rootFnK
  exact popOpK_agree hS hK T.rootSegs (fun b hb => rootValK_agree hS hK hb) ⟨inv_univ hz, h0⟩

omit hT hρ hlam in
theorem rootFn_eq1 {z : Cfg} (hz : Canonical z) (h2 : z 2 = z 3) :
    rootFnK univ T ρ lam z = rootFnK {0, 1} T ρ lam z := by
  have hS : EvClosed univ fun b => Inv univ b ∧ b 2 = b 3 :=
    (evClosed_inv univ).and (evClosed_merged2 univ)
  have hK : ∀ b, (Inv univ b ∧ b 2 = b 3) → apart univ b = apart {0, 1} b :=
    fun b hb => apart_of_merged2 hb.2 (by decide)
  unfold rootFnK
  exact popOpK_agree hS hK T.rootSegs (fun b hb => rootValK_agree hS hK hb) ⟨inv_univ hz, h2⟩

theorem rootFn_m01 : rootFnK univ T ρ lam m01 = rootPair T lam := by
  rw [rootFn_eq2 (by unfold Canonical; decide) (by decide),
    rootFnK_lump2 hT hρ hlam (inv_univ (by unfold Canonical; decide)),
    show st2 m01 = false by decide, lumpPop_root_false]

theorem rootFn_m23 : rootFnK univ T ρ lam m23 = rootPair T lam := by
  rw [rootFn_eq1 (by unfold Canonical; decide) (by decide),
    rootFnK_lump1 hT hρ hlam (inv_univ (by unfold Canonical; decide)),
    show st1 m23 = false by decide, lumpPop_root_false]

theorem rootFn_m0123 : rootFnK univ T ρ lam m0123 = 1 := by
  rw [rootFn_eq2 (by unfold Canonical; decide) (by decide),
    rootFnK_lump2 hT hρ hlam (inv_univ (by unfold Canonical; decide)),
    show st2 m0123 = true by decide, lumpPop_root_true]

/-- The population above `abc` in the caterpillar, the atom of `d` being `3`. -/
def catFn3 (T : PairTree) (ρ : Recomb) (lam : ℝ) : Cfg → ℝ :=
  popOpK {0, 1, 2} {0, 1, 2} lam ρ.r2 T.pop2 (rootFnK univ T ρ lam)

/-- The population above `abc` in the caterpillar, the atom of `d` being `1`. -/
def catFn1 (T : PairTree) (ρ : Recomb) (lam : ℝ) : Cfg → ℝ :=
  popOpK {0, 2, 3} {0, 2, 3} lam ρ.r2 T.pop2 (rootFnK univ T ρ lam)

theorem catFn3_nonneg (z : Cfg) : 0 ≤ catFn3 T ρ lam z :=
  popOpK_nonneg hlam hρ.2.1 hT.segs2 (rootFnK_nonneg hT hρ hlam univ) z

theorem catFn1_nonneg (z : Cfg) : 0 ≤ catFn1 T ρ lam z :=
  popOpK_nonneg hlam hρ.2.1 hT.segs2 (rootFnK_nonneg hT hρ hlam univ) z

/-- The second pair alone above `abc`, killed at its atom `2` only: its lumped value. -/
theorem cat2_lump {z : Cfg} (hz : Inv {0, 1, 2} z) (h : z 2 ≠ z 3) :
    popOpK {0, 1, 2} {2} lam ρ.r2 T.pop2 (rootFnK {2, 3} T ρ lam) z =
      Real.exp (-lam * segSU T.pop2) * rootPair T lam := by
  have hl : ∀ c, 0 ≤ c → ∀ b, Inv {0, 1, 2} b → ∀ g : Bool → ℝ,
      kernel {0, 1, 2} {2} ρ.r2 c (fun b => g (st2 b)) b =
        lumpK 0 (c * 1) (unifRate ρ.r2 c) g (st2 b) := by
    intro c _ b hb g
    have h3 : ¬ ((2 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)) ∧
        (3 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4))) := by decide
    rw [kernel_lump2 (by decide) hb g, ite_eq_right h3]
    simp
  rw [popOpK_congr (evClosed_inv _) T.pop2
    (g := fun b => lumpPop 1 2 lam T.rootSegs (rootLump (lam * T.rootRate * 2)) (st2 b))
    (fun b hb => rootFnK_lump2 hT hρ hlam (inv_univ hb.1)) hz,
    popOpK_lump (evClosed_inv _) hl (Or.inl rfl) (by norm_num) hlam hρ.2.1 hT.segs2 _ hz,
    show st2 z = false from decide_eq_false h, lumpPop_zero, lumpPop_root_false]
  ring_nf

theorem cat1_lump {z : Cfg} (hz : Inv {0, 2, 3} z) (h : z 0 ≠ z 1) :
    popOpK {0, 2, 3} {0} lam ρ.r2 T.pop2 (rootFnK {0, 1} T ρ lam) z =
      Real.exp (-lam * segSU T.pop2) * rootPair T lam := by
  have hl : ∀ c, 0 ≤ c → ∀ b, Inv {0, 2, 3} b → ∀ g : Bool → ℝ,
      kernel {0, 2, 3} {0} ρ.r2 c (fun b => g (st1 b)) b =
        lumpK 0 (c * 1) (unifRate ρ.r2 c) g (st1 b) := by
    intro c _ b hb g
    have h3 : ¬ ((0 : Fin 4) ∈ ({0, 2, 3} : Finset (Fin 4)) ∧
        (1 : Fin 4) ∈ ({0, 2, 3} : Finset (Fin 4))) := by decide
    rw [kernel_lump1 (by decide) hb g, ite_eq_right h3]
    simp
  rw [popOpK_congr (evClosed_inv _) T.pop2
    (g := fun b => lumpPop 1 2 lam T.rootSegs (rootLump (lam * T.rootRate * 2)) (st1 b))
    (fun b hb => rootFnK_lump1 hT hρ hlam (inv_univ hb.1)) hz,
    popOpK_lump (evClosed_inv _) hl (Or.inl rfl) (by norm_num) hlam hρ.2.1 hT.segs2 _ hz,
    show st1 z = false from decide_eq_false h, lumpPop_zero, lumpPop_root_false]
  ring_nf

/-- **Lemma F above `abc`** (atom of `d` = `3`): at most `U` when the second pair is apart. -/
theorem catFn3_le {z : Cfg} (hz : Inv {0, 1, 2} z) (h : z 2 ≠ z 3) :
    catFn3 T ρ lam z ≤ Real.exp (-lam * segSU T.pop2) * rootPair T lam := by
  rw [← cat2_lump hT hρ hlam hz h]
  exact (popOpK_kill (by decide) hlam hρ.2.1 hT.segs2 (rootFnK_nonneg hT hρ hlam univ) z).trans
    (popOpK_mono hlam hρ.2.1 hT.segs2 (rootFnK_kill hT hρ hlam (subset_univ _)) z)

theorem catFn1_le {z : Cfg} (hz : Inv {0, 2, 3} z) (h : z 0 ≠ z 1) :
    catFn1 T ρ lam z ≤ Real.exp (-lam * segSU T.pop2) * rootPair T lam := by
  rw [← cat1_lump hT hρ hlam hz h]
  exact (popOpK_kill (by decide) hlam hρ.2.1 hT.segs2 (rootFnK_nonneg hT hρ hlam univ) z).trans
    (popOpK_mono hlam hρ.2.1 hT.segs2 (rootFnK_kill hT hρ hlam (subset_univ _)) z)

/-- **Lemma F above `abc`, the true pair merged**: exactly `U`. -/
theorem catFn3_m01 : catFn3 T ρ lam m01 = Real.exp (-lam * segSU T.pop2) * rootPair T lam := by
  have hz : Inv {0, 1, 2} m01 := by unfold Inv Canonical Closed; decide
  rw [← cat2_lump hT hρ hlam hz (by decide)]
  have hS : EvClosed {0, 1, 2} fun b => Inv {0, 1, 2} b ∧ b 0 = b 1 :=
    (evClosed_inv _).and (evClosed_merged1 _)
  have hK : ∀ b, (Inv {0, 1, 2} b ∧ b 0 = b 1) → apart {0, 1, 2} b = apart {2} b :=
    fun b hb => apart_of_merged1 hb.2 (by decide)
  exact popOpK_agree hS hK T.pop2 (fun b hb => rootFn_eq2 hb.1.1 hb.2) ⟨hz, rfl⟩

theorem catFn1_m23 : catFn1 T ρ lam m23 = Real.exp (-lam * segSU T.pop2) * rootPair T lam := by
  have hz : Inv {0, 2, 3} m23 := by unfold Inv Canonical Closed; decide
  rw [← cat1_lump hT hρ hlam hz (by decide)]
  have hS : EvClosed {0, 2, 3} fun b => Inv {0, 2, 3} b ∧ b 2 = b 3 :=
    (evClosed_inv _).and (evClosed_merged2 _)
  have hK : ∀ b, (Inv {0, 2, 3} b ∧ b 2 = b 3) → apart {0, 2, 3} b = apart {0} b :=
    fun b hb => apart_of_merged2 hb.2 (by decide)
  exact popOpK_agree hS hK T.pop2 (fun b hb => rootFn_eq1 hb.1.1 hb.2) ⟨hz, rfl⟩

end Hyp2

end Upper

/-! ### The gaps of the two orientations -/

section Gap

variable {T : PairTree} {ρ : Recomb} {lam : ℝ}

theorem pairValue_eq (T : PairTree) (ρ : Recomb) (lam : ℝ) (x y z w : Fin 4) :
    pairValue T ρ lam x y z w = Real.exp (-lam * ∑ s, T.pend s) *
      (if T.balanced then
        popOpK (({0, 1} : Finset (Fin 4)).image (atomOf x y z w))
          (({0, 1} : Finset (Fin 4)).image (atomOf x y z w)) lam ρ.r1 T.pop1
          (popOpK (({2, 3} : Finset (Fin 4)).image (atomOf x y z w))
            (({2, 3} : Finset (Fin 4)).image (atomOf x y z w)) lam ρ.r2 T.pop2
            (rootFnK univ T ρ lam)) Cfg.init
      else
        popOpK (({0, 1} : Finset (Fin 4)).image (atomOf x y z w))
          (({0, 1} : Finset (Fin 4)).image (atomOf x y z w)) lam ρ.r1 T.pop1
          (popOpK (({0, 1, 2} : Finset (Fin 4)).image (atomOf x y z w))
            (({0, 1, 2} : Finset (Fin 4)).image (atomOf x y z w)) lam ρ.r2 T.pop2
            (rootFnK univ T ρ lam)) Cfg.init) := by
  simp only [pairValue, popOp_eq_popOpK, rootVal_eq_rootValK, rootFnK]

/-- The refund of one segment: `b + a - e^{-cx} ≥ 0`, with `a = e^{-(1+c)x}`,
`b = (1 - a) / (1 + c)`. -/
theorem refund_seg {c x : ℝ} (hc : 0 ≤ c) :
    0 ≤ (1 - Real.exp (-(1 + c) * x)) / (1 + c) + Real.exp (-(1 + c) * x) -
      Real.exp (-c * x) := by
  have h1c : 0 < 1 + c := by linarith
  have e : (1 - Real.exp (-(1 + c) * x)) / (1 + c) + Real.exp (-(1 + c) * x) -
      Real.exp (-c * x) =
      (1 - Real.exp (-c * x) * (1 + c * (1 - Real.exp (-x)))) / (1 + c) := by
    rw [show -(1 + c) * x = -c * x + -x by ring, Real.exp_add]
    field_simp
    ring
  rw [e]
  apply div_nonneg _ h1c.le
  have h2 : 1 - Real.exp (-x) ≤ x := by linarith [Real.add_one_le_exp (-x)]
  have h3 : 1 + c * (1 - Real.exp (-x)) ≤ Real.exp (c * x) := by
    nlinarith [Real.add_one_le_exp (c * x), mul_le_mul_of_nonneg_left h2 hc]
  have h4 : Real.exp (-c * x) * Real.exp (c * x) = 1 := by
    rw [← Real.exp_add]; simp
  have h5 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (-c * x)).le
  linarith

theorem refund_seg_pos {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    0 < (1 - Real.exp (-(1 + c) * x)) / (1 + c) + Real.exp (-(1 + c) * x) -
      Real.exp (-c * x) := by
  have h1c : 0 < 1 + c := by linarith
  have e : (1 - Real.exp (-(1 + c) * x)) / (1 + c) + Real.exp (-(1 + c) * x) -
      Real.exp (-c * x) =
      (1 - Real.exp (-c * x) * (1 + c * (1 - Real.exp (-x)))) / (1 + c) := by
    rw [show -(1 + c) * x = -c * x + -x by ring, Real.exp_add]
    field_simp
    ring
  rw [e]
  apply div_pos _ h1c
  have h2 : 1 - Real.exp (-x) < x := by
    linarith [Real.add_one_lt_exp (show -x ≠ 0 by linarith)]
  have h3 : 1 + c * (1 - Real.exp (-x)) < Real.exp (c * x) := by
    nlinarith [Real.add_one_le_exp (c * x), mul_lt_mul_of_pos_left h2 hc]
  have h4 : Real.exp (-c * x) * Real.exp (c * x) = 1 := by
    rw [← Real.exp_add]; simp
  have h5 := mul_lt_mul_of_pos_left h3 (Real.exp_pos (-c * x))
  linarith

/-- **The refund of a population**: the merged weight of a true pair exceeds the probability of
merging times the full killing, `(pairCoeffs).2 ≥ e^{-κ} (1 - p0)`. -/
theorem refund_ge (hlam : 0 ≤ lam) :
    ∀ {ss : List Seg}, SegsValid ss →
      Real.exp (-(2 * lam) * segSU ss) * (1 - Real.exp (-segLength ss)) ≤
        (pairCoeffs lam ss).2 ∧
      ((∃ s ∈ ss, 0 < s.1 ∧ 0 < s.2) → 0 < lam →
        Real.exp (-(2 * lam) * segSU ss) * (1 - Real.exp (-segLength ss)) <
          (pairCoeffs lam ss).2)
  | [], _ => by simp [pairCoeffs, segSU, segLength]
  | s :: ss, hss => by
    have hs := hss s List.mem_cons_self
    have hrest : SegsValid ss := fun t ht => hss t (List.mem_cons_of_mem _ ht)
    obtain ⟨ih, ihs⟩ := refund_ge hlam hrest
    have hc : 0 ≤ 2 * lam * s.2 := by have := hs.2; positivity
    have hSU : 0 ≤ segSU ss := by
      unfold segSU
      exact List.sum_nonneg (by
        intro a ha
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
        exact mul_nonneg (hrest t ht).1 (hrest t ht).2)
    set K' := Real.exp (-(2 * lam) * segSU ss)
    set P' := Real.exp (-segLength ss)
    set a := Real.exp (-(1 + 2 * lam * s.2) * s.1)
    set bb := (1 - a) / (1 + 2 * lam * s.2)
    have hK'1 : K' ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have hK'0 : 0 < K' := Real.exp_pos _
    have ha0 : 0 < a := Real.exp_pos _
    have hbb : 0 ≤ bb := by
      apply div_nonneg _ (by linarith)
      rw [sub_nonneg]; exact Real.exp_le_one_iff.2 (by nlinarith [hs.1])
    have hr1 : (pairCoeffs lam ss).1 = K' * P' := pairCoeffs_fst lam ss
    have hK : Real.exp (-(2 * lam) * segSU (s :: ss)) =
        Real.exp (-(2 * lam * s.2) * s.1) * K' := by
      rw [segSU_cons, ← Real.exp_add]; congr 1; ring
    have hP : Real.exp (-segLength (s :: ss)) = Real.exp (-s.1) * P' := by
      rw [segLength_cons, ← Real.exp_add]; congr 1; ring
    have ha : a = Real.exp (-(2 * lam * s.2) * s.1) * Real.exp (-s.1) := by
      simp only [a]; rw [← Real.exp_add]; congr 1; ring
    have hg := refund_seg (x := s.1) hc
    have key : (pairCoeffs lam (s :: ss)).2 -
        Real.exp (-(2 * lam) * segSU (s :: ss)) * (1 - Real.exp (-segLength (s :: ss))) =
        a * ((pairCoeffs lam ss).2 - K' * (1 - P')) + bb * (1 - K') +
          K' * (bb + a - Real.exp (-(2 * lam * s.2) * s.1)) := by
      have hpc : (pairCoeffs lam (s :: ss)).2 = bb + a * (pairCoeffs lam ss).2 := rfl
      rw [hpc, hK, hP, ha]
      ring
    have hΔ := sub_nonneg.2 ih
    refine ⟨?_, fun hex hl => ?_⟩
    · have : 0 ≤ (pairCoeffs lam (s :: ss)).2 -
          Real.exp (-(2 * lam) * segSU (s :: ss)) * (1 - Real.exp (-segLength (s :: ss))) := by
        rw [key]
        have := mul_nonneg hbb (sub_nonneg.2 hK'1)
        have := mul_nonneg ha0.le hΔ
        have := mul_nonneg hK'0.le hg
        linarith
      linarith
    · have hpos : 0 < (pairCoeffs lam (s :: ss)).2 -
          Real.exp (-(2 * lam) * segSU (s :: ss)) * (1 - Real.exp (-segLength (s :: ss))) := by
        rw [key]
        have h1 := mul_nonneg hbb (sub_nonneg.2 hK'1)
        rcases List.mem_cons.1 (hex.choose_spec.1) with e | e
        · have hpos2 : 0 < 2 * lam * s.2 := by
            have := hex.choose_spec.2.2; rw [e] at this; positivity
          have hx : 0 < s.1 := by have := hex.choose_spec.2.1; rwa [e] at this
          have := mul_pos hK'0 (refund_seg_pos hpos2 hx)
          have := mul_nonneg ha0.le hΔ
          linarith
        · have := ihs ⟨hex.choose, e, hex.choose_spec.2⟩ hl
          have := mul_pos ha0 (sub_pos.2 this)
          have := mul_nonneg hK'0.le hg
          linarith
      linarith

theorem pairCoeffs_nonneg (hlam : 0 ≤ lam) :
    ∀ {ss : List Seg}, SegsValid ss → 0 ≤ (pairCoeffs lam ss).1 ∧ 0 ≤ (pairCoeffs lam ss).2
  | [], _ => by simp [pairCoeffs]
  | s :: ss, hss => by
    have hs := hss s List.mem_cons_self
    have hrest : SegsValid ss := fun t ht => hss t (List.mem_cons_of_mem _ ht)
    obtain ⟨h1, h2⟩ := pairCoeffs_nonneg hlam hrest
    have hc : 0 ≤ 2 * lam * s.2 := by have := hs.2; positivity
    have ha0 : 0 < Real.exp (-(1 + 2 * lam * s.2) * s.1) := Real.exp_pos _
    have hb : 0 ≤ (1 - Real.exp (-(1 + 2 * lam * s.2) * s.1)) / (1 + 2 * lam * s.2) := by
      apply div_nonneg _ (by linarith)
      rw [sub_nonneg]; exact Real.exp_le_one_iff.2 (by nlinarith [hs.1])
    simp only [pairCoeffs]
    exact ⟨mul_nonneg ha0.le h1, add_nonneg hb (mul_nonneg ha0.le h2)⟩

theorem rootPair_pos (hT : T.Valid) (hlam : 0 ≤ lam) : 0 < rootPair T lam := by
  unfold rootPair
  rw [pairCoeffs_fst]
  have := (pairCoeffs_nonneg hlam hT.segsR).2
  have h := hT.2
  have : 0 < 1 + 2 * lam * T.rootRate := by positivity
  positivity

theorem pairU_pos (hT : T.Valid) (hlam : 0 ≤ lam) : 0 < pairU T lam := by
  unfold pairU
  have := rootPair_pos hT hlam
  split_ifs <;> positivity

/-- **The gap of one orientation, caterpillar**: `F(t) ≥ F(r) + pairBound`, from
`F(t) = pref (α V0 + β U)` (Lemmas C, D, E, F) and `F(r) ≤ pref e^{-κ} (U + (V0 - U) p0)`. -/
theorem cat_gap {Ft Fr V0 U pref α β κ p0 : ℝ} (hα : α = κ * p0)
    (ht : Ft = pref * (α * V0 + β * U)) (hr : Fr ≤ pref * (κ * (U + (V0 - U) * p0))) :
    Fr + pref * U * (β - κ * (1 - p0)) ≤ Ft := by
  subst hα ht
  have e : pref * (κ * (U + (V0 - U) * p0)) + pref * U * (β - κ * (1 - p0)) =
      pref * (κ * p0 * V0 + β * U) := by ring
  linarith

theorem bal_gap {Ft Fr V0 U pref α₁ β₁ α₂ β₂ κ₁ κ₂ p₁ p₂ : ℝ} (hα₁ : α₁ = κ₁ * p₁)
    (hα₂ : α₂ = κ₂ * p₂) (ht : Ft = pref * (α₁ * (α₂ * V0 + β₂ * U) + β₁ * (α₂ * U + β₂)))
    (hr : Fr ≤ pref * (κ₁ * κ₂ * (U + (V0 - U) * (p₁ * p₂)))) :
    Fr + pref * (((α₁ + β₁) * (α₂ + β₂) - κ₁ * κ₂) * U + β₁ * β₂ * (1 - U)) ≤ Ft := by
  subst hα₁ hα₂ ht
  have e : pref * (κ₁ * κ₂ * (U + (V0 - U) * (p₁ * p₂))) +
      pref * (((κ₁ * p₁ + β₁) * (κ₂ * p₂ + β₂) - κ₁ * κ₂) * U + β₁ * β₂ * (1 - U)) =
      pref * (κ₁ * p₁ * (κ₂ * p₂ * V0 + β₂ * U) + β₁ * (κ₂ * p₂ * U + β₂)) := by ring
  linarith

section Main

variable (hT : T.Valid) (hρ : ρ.Valid) (hlam : 0 ≤ lam)
include hT hρ hlam

/-- **The caterpillar, orientation with the atom of `d` equal to `3`.** -/
theorem gap_cat3 (hb : T.balanced = false) {x y z w : Fin 4}
    (hxyzw : (x, y, z, w) = (0, 2, 1, 3) ∨ (x, y, z, w) = (1, 2, 0, 3)) :
    pairValue T ρ lam x y z w + pairBound T lam ≤ pairValue T ρ lam 0 1 2 3 := by
  have hpref := (Real.exp_pos (-lam * ∑ s, T.pend s)).le
  set U := Real.exp (-lam * segSU T.pop2) * rootPair T lam
  have hft : pairValue T ρ lam 0 1 2 3 = Real.exp (-lam * ∑ s, T.pend s) *
      ((pairCoeffs lam T.pop1).1 * catFn3 T ρ lam Cfg.init +
        (pairCoeffs lam T.pop1).2 * U) := by
    have hUm : catFn3 T ρ lam m01 = U := catFn3_m01 hT hρ hlam
    rw [pairValue_eq, hb, ← hUm]
    simp only [Bool.false_eq_true, ite_false]
    rw [show ({0, 1} : Finset (Fin 4)).image (atomOf 0 1 2 3) = {0, 1} by decide,
      show ({0, 1, 2} : Finset (Fin 4)).image (atomOf 0 1 2 3) = {0, 1, 2} by decide]
    exact congrArg _ (true01_init hlam hρ.1 hT.segs1 _)
  have hle : ∀ v, (v = Cfg.init ∨ v = l02) → catFn3 T ρ lam v ≤ U := by
    rintro v (rfl | rfl)
    · exact catFn3_le hT hρ hlam (by unfold Inv Canonical Closed; decide) (by decide)
    · exact catFn3_le hT hρ hlam (by unfold Inv Canonical Closed; decide) (by decide)
  have hfr : pairValue T ρ lam x y z w ≤ Real.exp (-lam * ∑ s, T.pend s) *
      (Real.exp (-(2 * lam) * segSU T.pop1) *
        (U + (catFn3 T ρ lam Cfg.init - U) * Real.exp (-segLength T.pop1))) := by
    have e : pairValue T ρ lam x y z w = Real.exp (-lam * ∑ s, T.pend s) *
        popOpK {0, 2} {0, 2} lam ρ.r1 T.pop1 (catFn3 T ρ lam) Cfg.init := by
      rw [pairValue_eq, hb]
      simp only [Bool.false_eq_true, ite_false]
      rcases hxyzw with h | h <;> simp only [Prod.mk.injEq] at h <;>
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h <;>
        rw [show ({0, 1} : Finset (Fin 4)).image (atomOf _ _ _ _) = {0, 2} by decide,
          show ({0, 1, 2} : Finset (Fin 4)).image (atomOf _ _ _ _) = {0, 1, 2} by decide] <;>
        rfl
    rw [e]
    exact mul_le_mul_of_nonneg_left (alt02_init hlam hρ.1 hT.segs1 hle) hpref
  have hpb : pairBound T lam = Real.exp (-lam * ∑ s, T.pend s) * U *
      ((pairCoeffs lam T.pop1).2 - Real.exp (-(2 * lam) * segSU T.pop1) *
        (1 - Real.exp (-segLength T.pop1))) := by
    simp only [pairBound, pairU, hb, Bool.false_eq_true, ite_false, U]
  rw [hpb]
  exact cat_gap (pairCoeffs_fst lam T.pop1) hft hfr

/-- **The caterpillar, orientation with the atom of `d` equal to `1`.** -/
theorem gap_cat1 (hb : T.balanced = false) {x y z w : Fin 4}
    (hxyzw : (x, y, z, w) = (1, 3, 0, 2) ∨ (x, y, z, w) = (0, 3, 1, 2)) :
    pairValue T ρ lam x y z w + pairBound T lam ≤ pairValue T ρ lam 2 3 0 1 := by
  have hpref := (Real.exp_pos (-lam * ∑ s, T.pend s)).le
  set U := Real.exp (-lam * segSU T.pop2) * rootPair T lam
  have hft : pairValue T ρ lam 2 3 0 1 = Real.exp (-lam * ∑ s, T.pend s) *
      ((pairCoeffs lam T.pop1).1 * catFn1 T ρ lam Cfg.init +
        (pairCoeffs lam T.pop1).2 * U) := by
    have hUm : catFn1 T ρ lam m23 = U := catFn1_m23 hT hρ hlam
    rw [pairValue_eq, hb, ← hUm]
    simp only [Bool.false_eq_true, ite_false]
    rw [show ({0, 1} : Finset (Fin 4)).image (atomOf 2 3 0 1) = {2, 3} by decide,
      show ({0, 1, 2} : Finset (Fin 4)).image (atomOf 2 3 0 1) = {0, 2, 3} by decide]
    exact congrArg _ (true23_init hlam hρ.1 hT.segs1 _)
  have hle : ∀ v, (v = Cfg.init ∨ v = l02) → catFn1 T ρ lam v ≤ U := by
    rintro v (rfl | rfl)
    · exact catFn1_le hT hρ hlam (by unfold Inv Canonical Closed; decide) (by decide)
    · exact catFn1_le hT hρ hlam (by unfold Inv Canonical Closed; decide) (by decide)
  have hfr : pairValue T ρ lam x y z w ≤ Real.exp (-lam * ∑ s, T.pend s) *
      (Real.exp (-(2 * lam) * segSU T.pop1) *
        (U + (catFn1 T ρ lam Cfg.init - U) * Real.exp (-segLength T.pop1))) := by
    have e : pairValue T ρ lam x y z w = Real.exp (-lam * ∑ s, T.pend s) *
        popOpK {0, 2} {0, 2} lam ρ.r1 T.pop1 (catFn1 T ρ lam) Cfg.init := by
      rw [pairValue_eq, hb]
      simp only [Bool.false_eq_true, ite_false]
      rcases hxyzw with h | h <;> simp only [Prod.mk.injEq] at h <;>
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h <;>
        rw [show ({0, 1} : Finset (Fin 4)).image (atomOf _ _ _ _) = {0, 2} by decide,
          show ({0, 1, 2} : Finset (Fin 4)).image (atomOf _ _ _ _) = {0, 2, 3} by decide] <;>
        rfl
    rw [e]
    exact mul_le_mul_of_nonneg_left (alt02_init hlam hρ.1 hT.segs1 hle) hpref
  have hpb : pairBound T lam = Real.exp (-lam * ∑ s, T.pend s) * U *
      ((pairCoeffs lam T.pop1).2 - Real.exp (-(2 * lam) * segSU T.pop1) *
        (1 - Real.exp (-segLength T.pop1))) := by
    simp only [pairBound, pairU, hb, Bool.false_eq_true, ite_false, U]
  rw [hpb]
  exact cat_gap (pairCoeffs_fst lam T.pop1) hft hfr

/-- The alternatives of the balanced tree, through the two internal populations. -/
private theorem bal_alt :
    popOpK {0, 2} {0, 2} lam ρ.r1 T.pop1
        (popOpK {1, 3} {1, 3} lam ρ.r2 T.pop2 (rootFnK univ T ρ lam)) Cfg.init ≤
      Real.exp (-(2 * lam) * segSU T.pop1) * Real.exp (-(2 * lam) * segSU T.pop2) *
        (rootPair T lam + (rootFnK univ T ρ lam Cfg.init - rootPair T lam) *
          (Real.exp (-segLength T.pop1) * Real.exp (-segLength T.pop2))) := by
  set U := rootPair T lam
  set R := rootFnK univ T ρ lam
  set κ₂ := Real.exp (-(2 * lam) * segSU T.pop2)
  set p₂ := Real.exp (-segLength T.pop2)
  have hRle : ∀ v, Canonical v → v 2 ≠ v 3 → R v ≤ U := fun v hv h => rootFn_le2 hT hρ hlam hv h
  have h1 : popOpK {1, 3} {1, 3} lam ρ.r2 T.pop2 R Cfg.init ≤ κ₂ * (U + (R Cfg.init - U) * p₂) :=
    alt13_init hlam hρ.2.1 hT.segs2 (by
      rintro v (rfl | rfl)
      · exact hRle _ (by unfold Canonical; decide) (by decide)
      · exact hRle _ (by unfold Canonical; decide) (by decide))
  have h2 : popOpK {1, 3} {1, 3} lam ρ.r2 T.pop2 R l02 ≤ κ₂ * (U + (R l02 - U) * p₂) :=
    alt13_l02 hlam hρ.2.1 hT.segs2 (by
      rintro v (rfl | rfl)
      · exact hRle _ (by unfold Canonical; decide) (by decide)
      · exact hRle _ (by unfold Canonical; decide) (by decide))
  have hR0 : R Cfg.init ≤ U := hRle _ (by unfold Canonical; decide) (by decide)
  have hR1 : R l02 ≤ U := hRle _ (by unfold Canonical; decide) (by decide)
  have hκ₂ := Real.exp_pos (-(2 * lam) * segSU T.pop2)
  have hp₂ := Real.exp_pos (-segLength T.pop2)
  have hM : ∀ v, (v = Cfg.init ∨ v = l02) →
      popOpK {1, 3} {1, 3} lam ρ.r2 T.pop2 R v ≤ κ₂ * U := by
    rintro v (rfl | rfl)
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hR0) hp₂.le]
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hR1) hp₂.le]
  have h3 := alt02_init hlam hρ.1 hT.segs1 hM
  have hκ₁ := Real.exp_pos (-(2 * lam) * segSU T.pop1)
  have hp₁ := Real.exp_pos (-segLength T.pop1)
  calc _ ≤ _ := h3
    _ ≤ Real.exp (-(2 * lam) * segSU T.pop1) *
        (κ₂ * U + (κ₂ * (U + (R Cfg.init - U) * p₂) - κ₂ * U) *
          Real.exp (-segLength T.pop1)) := by
        apply mul_le_mul_of_nonneg_left _ hκ₁.le
        nlinarith
    _ = _ := by ring

/-- **The balanced tree, orientation with the atom of `d` equal to `3`.** -/
theorem gap_bal3 (hb : T.balanced = true) {x y z w : Fin 4}
    (hxyzw : (x, y, z, w) = (0, 2, 1, 3) ∨ (x, y, z, w) = (1, 2, 0, 3)) :
    pairValue T ρ lam x y z w + pairBound T lam ≤ pairValue T ρ lam 0 1 2 3 := by
  have hpref := (Real.exp_pos (-lam * ∑ s, T.pend s)).le
  have hft : pairValue T ρ lam 0 1 2 3 = Real.exp (-lam * ∑ s, T.pend s) *
      ((pairCoeffs lam T.pop1).1 * ((pairCoeffs lam T.pop2).1 * rootFnK univ T ρ lam Cfg.init +
        (pairCoeffs lam T.pop2).2 * rootPair T lam) +
        (pairCoeffs lam T.pop1).2 * ((pairCoeffs lam T.pop2).1 * rootPair T lam +
          (pairCoeffs lam T.pop2).2)) := by
    rw [pairValue_eq, hb]
    simp only [ite_true]
    rw [show ({0, 1} : Finset (Fin 4)).image (atomOf 0 1 2 3) = {0, 1} by decide,
      show ({2, 3} : Finset (Fin 4)).image (atomOf 0 1 2 3) = {2, 3} by decide,
      true01_init hlam hρ.1 hT.segs1, true23_init hlam hρ.2.1 hT.segs2,
      true23_m01 hlam hρ.2.1 hT.segs2, rootFn_m01 hT hρ hlam, rootFn_m23 hT hρ hlam,
      rootFn_m0123 hT hρ hlam, mul_one]
  have hfr : pairValue T ρ lam x y z w ≤ Real.exp (-lam * ∑ s, T.pend s) *
      (Real.exp (-(2 * lam) * segSU T.pop1) * Real.exp (-(2 * lam) * segSU T.pop2) *
        (rootPair T lam + (rootFnK univ T ρ lam Cfg.init - rootPair T lam) *
          (Real.exp (-segLength T.pop1) * Real.exp (-segLength T.pop2)))) := by
    have e : pairValue T ρ lam x y z w = Real.exp (-lam * ∑ s, T.pend s) *
        popOpK {0, 2} {0, 2} lam ρ.r1 T.pop1
          (popOpK {1, 3} {1, 3} lam ρ.r2 T.pop2 (rootFnK univ T ρ lam)) Cfg.init := by
      rw [pairValue_eq, hb]
      simp only [ite_true]
      rcases hxyzw with h | h <;> simp only [Prod.mk.injEq] at h <;>
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h <;>
        rw [show ({0, 1} : Finset (Fin 4)).image (atomOf _ _ _ _) = {0, 2} by decide,
          show ({2, 3} : Finset (Fin 4)).image (atomOf _ _ _ _) = {1, 3} by decide]
    rw [e]
    exact mul_le_mul_of_nonneg_left (bal_alt hT hρ hlam) hpref
  have hpb : pairBound T lam = Real.exp (-lam * ∑ s, T.pend s) *
      ((((pairCoeffs lam T.pop1).1 + (pairCoeffs lam T.pop1).2) *
        ((pairCoeffs lam T.pop2).1 + (pairCoeffs lam T.pop2).2) -
          Real.exp (-(2 * lam) * segSU T.pop1) * Real.exp (-(2 * lam) * segSU T.pop2)) *
        rootPair T lam + (pairCoeffs lam T.pop1).2 * (pairCoeffs lam T.pop2).2 *
          (1 - rootPair T lam)) := by
    simp only [pairBound, pairU, hb, ite_true]
  rw [hpb]
  have h := bal_gap (pairCoeffs_fst lam T.pop1) (pairCoeffs_fst lam T.pop2) hft hfr
  linarith

/-- **The balanced tree, orientation with the atom of `d` equal to `1`.** -/
theorem gap_bal1 (hb : T.balanced = true) {x y z w : Fin 4}
    (hxyzw : (x, y, z, w) = (1, 3, 0, 2) ∨ (x, y, z, w) = (0, 3, 1, 2)) :
    pairValue T ρ lam x y z w + pairBound T lam ≤ pairValue T ρ lam 2 3 0 1 := by
  have hpref := (Real.exp_pos (-lam * ∑ s, T.pend s)).le
  have hft : pairValue T ρ lam 2 3 0 1 = Real.exp (-lam * ∑ s, T.pend s) *
      ((pairCoeffs lam T.pop1).1 * ((pairCoeffs lam T.pop2).1 * rootFnK univ T ρ lam Cfg.init +
        (pairCoeffs lam T.pop2).2 * rootPair T lam) +
        (pairCoeffs lam T.pop1).2 * ((pairCoeffs lam T.pop2).1 * rootPair T lam +
          (pairCoeffs lam T.pop2).2)) := by
    rw [pairValue_eq, hb]
    simp only [ite_true]
    rw [show ({0, 1} : Finset (Fin 4)).image (atomOf 2 3 0 1) = {2, 3} by decide,
      show ({2, 3} : Finset (Fin 4)).image (atomOf 2 3 0 1) = {0, 1} by decide,
      true23_init hlam hρ.1 hT.segs1, true01_init hlam hρ.2.1 hT.segs2,
      true01_m23 hlam hρ.2.1 hT.segs2, rootFn_m01 hT hρ hlam, rootFn_m23 hT hρ hlam,
      rootFn_m0123 hT hρ hlam, mul_one]
  have hfr : pairValue T ρ lam x y z w ≤ Real.exp (-lam * ∑ s, T.pend s) *
      (Real.exp (-(2 * lam) * segSU T.pop1) * Real.exp (-(2 * lam) * segSU T.pop2) *
        (rootPair T lam + (rootFnK univ T ρ lam Cfg.init - rootPair T lam) *
          (Real.exp (-segLength T.pop1) * Real.exp (-segLength T.pop2)))) := by
    have e : pairValue T ρ lam x y z w = Real.exp (-lam * ∑ s, T.pend s) *
        popOpK {0, 2} {0, 2} lam ρ.r1 T.pop1
          (popOpK {1, 3} {1, 3} lam ρ.r2 T.pop2 (rootFnK univ T ρ lam)) Cfg.init := by
      rw [pairValue_eq, hb]
      simp only [ite_true]
      rcases hxyzw with h | h <;> simp only [Prod.mk.injEq] at h <;>
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h <;>
        rw [show ({0, 1} : Finset (Fin 4)).image (atomOf _ _ _ _) = {0, 2} by decide,
          show ({2, 3} : Finset (Fin 4)).image (atomOf _ _ _ _) = {1, 3} by decide]
    rw [e]
    exact mul_le_mul_of_nonneg_left (bal_alt hT hρ hlam) hpref
  have hpb : pairBound T lam = Real.exp (-lam * ∑ s, T.pend s) *
      ((((pairCoeffs lam T.pop1).1 + (pairCoeffs lam T.pop1).2) *
        ((pairCoeffs lam T.pop2).1 + (pairCoeffs lam T.pop2).2) -
          Real.exp (-(2 * lam) * segSU T.pop1) * Real.exp (-(2 * lam) * segSU T.pop2)) *
        rootPair T lam + (pairCoeffs lam T.pop1).2 * (pairCoeffs lam T.pop2).2 *
          (1 - rootPair T lam)) := by
    simp only [pairBound, pairU, hb, ite_true]
  rw [hpb]
  have h := bal_gap (pairCoeffs_fst lam T.pop1) (pairCoeffs_fst lam T.pop2) hft hfr
  linarith

end Main

end Gap

/-! ### The theorem on the chain -/

/-- **Premise 3 for a pair unit, part (b)** (`supp:hudson`): for every recombination rate, the
expected LM weight of the species tree's topology `ab|cd` exceeds that of each alternative by at
least `8p² pairBound T lam`, which does not depend on the recombination rates. -/
theorem chainWeight_gap {T : PairTree} (hT : T.Valid) {ρ : Recomb} (hρ : ρ.Valid) {lam : ℝ}
    (hlam : 0 ≤ lam) (p : ℝ) {t : QTopo} (ht : t ≠ .ab_cd) :
    chainWeight T ρ lam p t + 8 * p ^ 2 * pairBound T lam ≤ chainWeight T ρ lam p .ab_cd := by
  have gA : ∀ {x y z w : Fin 4},
      ((x, y, z, w) = (0, 2, 1, 3) ∨ (x, y, z, w) = (1, 2, 0, 3)) →
      pairValue T ρ lam x y z w + pairBound T lam ≤ pairValue T ρ lam 0 1 2 3 := by
    intro x y z w h
    cases hb : T.balanced
    · exact gap_cat3 hT hρ hlam hb h
    · exact gap_bal3 hT hρ hlam hb h
  have gB : ∀ {x y z w : Fin 4},
      ((x, y, z, w) = (1, 3, 0, 2) ∨ (x, y, z, w) = (0, 3, 1, 2)) →
      pairValue T ρ lam x y z w + pairBound T lam ≤ pairValue T ρ lam 2 3 0 1 := by
    intro x y z w h
    cases hb : T.balanced
    · exact gap_cat1 hT hρ hlam hb h
    · exact gap_bal1 hT hρ hlam hb h
  have hp : 0 ≤ 4 * p ^ 2 := by positivity
  cases t with
  | ab_cd => exact absurd rfl ht
  | ac_bd =>
    simp only [chainWeight, QTopo.leaves]
    have h1 := gA (x := 0) (y := 2) (z := 1) (w := 3) (Or.inl rfl)
    have h2 := gB (x := 1) (y := 3) (z := 0) (w := 2) (Or.inl rfl)
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add h1 h2) hp]
  | ad_bc =>
    simp only [chainWeight, QTopo.leaves]
    have h1 := gA (x := 1) (y := 2) (z := 0) (w := 3) (Or.inr rfl)
    have h2 := gB (x := 0) (y := 3) (z := 1) (w := 2) (Or.inr rfl)
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add h1 h2) hp]

theorem rootPair_le_one {T : PairTree} (hT : T.Valid) {lam : ℝ} (hlam : 0 ≤ lam) :
    rootPair T lam ≤ 1 := by
  have h0 : (⟨0, 0, 0⟩ : Recomb).Valid := ⟨le_rfl, le_rfl, le_rfl⟩
  rw [← rootFn_m01 hT h0 hlam]
  exact rootFnK_le_one hT h0 hlam univ m01

/-- The margin is nonnegative. -/
theorem pairBound_nonneg {T : PairTree} (hT : T.Valid) {lam : ℝ} (hlam : 0 ≤ lam) :
    0 ≤ pairBound T lam := by
  have hpref := (Real.exp_pos (-lam * ∑ s, T.pend s)).le
  have hU := (pairU_pos hT hlam).le
  have r1 := (refund_ge hlam hT.segs1).1
  have r2 := (refund_ge hlam hT.segs2).1
  have f1 := pairCoeffs_fst lam T.pop1
  have f2 := pairCoeffs_fst lam T.pop2
  have n1 := pairCoeffs_nonneg hlam hT.segs1
  have n2 := pairCoeffs_nonneg hlam hT.segs2
  unfold pairBound
  cases hb : T.balanced
  · simp only [Bool.false_eq_true, ite_false]
    exact mul_nonneg (mul_nonneg hpref hU) (sub_nonneg.2 r1)
  · simp only [ite_true]
    have hU1 : pairU T lam ≤ 1 := by
      simp only [pairU, hb, ite_true]; exact rootPair_le_one hT hlam
    have k1 := Real.exp_pos (-(2 * lam) * segSU T.pop1)
    have k2 := Real.exp_pos (-(2 * lam) * segSU T.pop2)
    have s1 : Real.exp (-(2 * lam) * segSU T.pop1) ≤
        (pairCoeffs lam T.pop1).1 + (pairCoeffs lam T.pop1).2 := by rw [f1]; nlinarith
    have s2 : Real.exp (-(2 * lam) * segSU T.pop2) ≤
        (pairCoeffs lam T.pop2).1 + (pairCoeffs lam T.pop2).2 := by rw [f2]; nlinarith
    have hprod := mul_le_mul s1 s2 k2.le (by linarith [n1.1, n1.2])
    apply mul_nonneg hpref
    have := mul_nonneg (mul_nonneg n1.2 n2.2) (sub_nonneg.2 hU1)
    nlinarith [mul_nonneg (sub_nonneg.2 hprod) hU]

/-- The margin is positive when the population above the node `ab` has a segment of positive
length and positive rate. -/
theorem pairBound_pos {T : PairTree} (hT : T.Valid) {lam : ℝ} (hlam : 0 < lam)
    (h : ∃ s ∈ T.pop1, 0 < s.1 ∧ 0 < s.2) : 0 < pairBound T lam := by
  have hpref := Real.exp_pos (-lam * ∑ s, T.pend s)
  have hU := pairU_pos hT hlam.le
  have r1 := (refund_ge hlam.le hT.segs1).2 h hlam
  have r2 := (refund_ge hlam.le hT.segs2).1
  have f1 := pairCoeffs_fst lam T.pop1
  have f2 := pairCoeffs_fst lam T.pop2
  have n1 := pairCoeffs_nonneg hlam.le hT.segs1
  have n2 := pairCoeffs_nonneg hlam.le hT.segs2
  unfold pairBound
  cases hb : T.balanced
  · simp only [Bool.false_eq_true, ite_false]
    exact mul_pos (mul_pos hpref hU) (sub_pos.2 r1)
  · simp only [ite_true]
    have hU1 : pairU T lam ≤ 1 := by
      simp only [pairU, hb, ite_true]; exact rootPair_le_one hT hlam.le
    have k1 := Real.exp_pos (-(2 * lam) * segSU T.pop1)
    have k2 := Real.exp_pos (-(2 * lam) * segSU T.pop2)
    have s1 : Real.exp (-(2 * lam) * segSU T.pop1) <
        (pairCoeffs lam T.pop1).1 + (pairCoeffs lam T.pop1).2 := by rw [f1]; nlinarith
    have s2 : Real.exp (-(2 * lam) * segSU T.pop2) ≤
        (pairCoeffs lam T.pop2).1 + (pairCoeffs lam T.pop2).2 := by rw [f2]; nlinarith
    have hprod : Real.exp (-(2 * lam) * segSU T.pop1) * Real.exp (-(2 * lam) * segSU T.pop2) <
        ((pairCoeffs lam T.pop1).1 + (pairCoeffs lam T.pop1).2) *
          ((pairCoeffs lam T.pop2).1 + (pairCoeffs lam T.pop2).2) :=
      mul_lt_mul s1 s2 k2 (by linarith [n1.1, n1.2])
    apply mul_pos hpref
    have := mul_nonneg (mul_nonneg n1.2 n2.2) (sub_nonneg.2 hU1)
    nlinarith [mul_pos (sub_pos.2 hprod) hU]

/-- **Premise 3 for a pair unit, part (a)** (`supp:hudson`): the expected LM weight of `ab|cd`
exceeds that of each alternative, for every recombination rate. -/
theorem chainWeight_lt {T : PairTree} (hT : T.Valid) {ρ : Recomb} (hρ : ρ.Valid) {lam : ℝ}
    (hlam : 0 < lam) {p : ℝ} (hp : p ≠ 0) (h : ∃ s ∈ T.pop1, 0 < s.1 ∧ 0 < s.2) {t : QTopo}
    (ht : t ≠ .ab_cd) : chainWeight T ρ lam p t < chainWeight T ρ lam p .ab_cd := by
  have h1 := chainWeight_gap hT hρ hlam.le p ht
  have h2 := pairBound_pos hT hlam h
  have h3 : 0 < 8 * p ^ 2 * pairBound T lam := by positivity
  linarith

/-! ### Lemma A: the expected weight of a pair with two genealogies -/

/-- The expected weight of the topology `xy|zw` (weights `w` read at `x, y, z, w`) for a pair of
independent sites, the first with the pattern law `P₁` and the second with `P₂`. -/
def pairWeightTwo (P₁ P₂ : (Fin 4 → Nucleotide) → ℝ)
    (w : Nucleotide × Nucleotide → Nucleotide × Nucleotide → Nucleotide × Nucleotide →
      Nucleotide × Nucleotide → ℝ) (t : QTopo) : ℝ :=
  ∑ X : Fin 4 → Nucleotide, ∑ Y : Fin 4 → Nucleotide, P₁ X * P₂ Y *
    w (X t.leaves.1, Y t.leaves.1) (X t.leaves.2.1, Y t.leaves.2.1)
      (X t.leaves.2.2.1, Y t.leaves.2.2.1) (X t.leaves.2.2.2, Y t.leaves.2.2.2)

/-- Lemma A for the leaves `x ≠ y`, `z ≠ w`. -/
theorem lemmaA_gen {κ : Nucleotide → Bool} {p : ℝ} {P₁ P₂ : (Fin 4 → Nucleotide) → ℝ}
    (h₂ : ∑ Y, P₂ Y = 1) {A₁ A₂ : Fin 4 → Fin 4 → ℝ}
    (hD₁ : ∀ u v, u ≠ v →
      ∑ X, P₁ X * (if κ (X u) ≠ κ (X v) then 1 else 0) = 2 * p * (1 - A₁ u v))
    (hD₂ : ∀ u v, u ≠ v →
      ∑ Y, P₂ Y * (if κ (Y u) ≠ κ (Y v) then 1 else 0) = 2 * p * (1 - A₂ u v))
    {x y z w : Fin 4} (hxy : x ≠ y) (hzw : z ≠ w) :
    ∑ X : Fin 4 → Nucleotide, ∑ Y : Fin 4 → Nucleotide, P₁ X * P₂ Y *
        lmWeight κ p (X x, Y x) (X y, Y y) (X z, Y z) (X w, Y w) =
      -8 * p ^ 2 + 4 * p ^ 2 * (A₁ x y * A₂ z w + A₂ x y * A₁ z w) +
        4 * p ^ 2 * (A₁ x y + A₁ z w - A₂ x y - A₂ z w) := by
  have e : ∀ X Y : Fin 4 → Nucleotide, P₁ X * P₂ Y *
      lmWeight κ p (X x, Y x) (X y, Y y) (X z, Y z) (X w, Y w) =
      (P₁ X * (if κ (X x) ≠ κ (X y) then 1 else 0)) *
          (P₂ Y * (if κ (Y z) ≠ κ (Y w) then 1 else 0)) +
        (P₁ X * (if κ (X z) ≠ κ (X w) then 1 else 0)) *
          (P₂ Y * (if κ (Y x) ≠ κ (Y y) then 1 else 0)) -
        4 * p * ((P₁ X * (if κ (X x) ≠ κ (X y) then 1 else 0)) * P₂ Y +
          (P₁ X * (if κ (X z) ≠ κ (X w) then 1 else 0)) * P₂ Y) := by
    intro X Y
    simp only [lmWeight, differFst, differSnd]
    ring
  rw [Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun Y _ => e X Y]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hD₁ x y hxy, hD₁ z w hzw, hD₂ x y hxy, hD₂ z w hzw, h₂]
  ring

/-- **Lemma A** (`supp:hudson`): two independent sites whose classes under `κ` differ at `u ≠ v`
with probability `2p (1 - Aᵢ(u, v))` (eq. S37-S38 for the genealogy of each) have the expected
`lmWeight` `-8p² + 4p² (A₁(xy) A₂(zw) + A₂(xy) A₁(zw)) + 4p² (A₁(xy) + A₁(zw) - A₂(xy) - A₂(zw))`
on the topology `xy|zw`. -/
theorem lemmaA {κ : Nucleotide → Bool} {p : ℝ} {P₁ P₂ : (Fin 4 → Nucleotide) → ℝ}
    (_h₁ : ∑ X, P₁ X = 1) (h₂ : ∑ Y, P₂ Y = 1) {A₁ A₂ : Fin 4 → Fin 4 → ℝ}
    (hD₁ : ∀ u v, u ≠ v →
      ∑ X, P₁ X * (if κ (X u) ≠ κ (X v) then 1 else 0) = 2 * p * (1 - A₁ u v))
    (hD₂ : ∀ u v, u ≠ v →
      ∑ Y, P₂ Y * (if κ (Y u) ≠ κ (Y v) then 1 else 0) = 2 * p * (1 - A₂ u v)) (t : QTopo) :
    pairWeightTwo P₁ P₂ (lmWeight κ p) t =
      -8 * p ^ 2 + 4 * p ^ 2 *
        (A₁ t.leaves.1 t.leaves.2.1 * A₂ t.leaves.2.2.1 t.leaves.2.2.2 +
          A₂ t.leaves.1 t.leaves.2.1 * A₁ t.leaves.2.2.1 t.leaves.2.2.2) +
      4 * p ^ 2 * (A₁ t.leaves.1 t.leaves.2.1 + A₁ t.leaves.2.2.1 t.leaves.2.2.2 -
        A₂ t.leaves.1 t.leaves.2.1 - A₂ t.leaves.2.2.1 t.leaves.2.2.2) := by
  have hne : t.leaves.1 ≠ t.leaves.2.1 ∧ t.leaves.2.2.1 ≠ t.leaves.2.2.2 := by
    cases t <;> decide
  exact lemmaA_gen h₂ hD₁ hD₂ hne.1 hne.2

/-! ### Premise 3 for a law of the pair of genealogies -/

/-- The orderings `x, y, z, w` of the four leaves. -/
def IsArrangement (x y z w : Fin 4) : Prop := ({x, y, z, w} : Finset (Fin 4)) = univ

/-- **A law of the genealogies of a pair unit that the chain describes**: the SU distances
`d₁ ω`, `d₂ ω` between the leaves of the quartet in the genealogies of the two sites, whose
Laplace functionals are those of the chain, and whose two sites have the same one-site law. -/
structure PairUnitLaw (T : PairTree) (ρ : Recomb) where
  /-- The probability space. -/
  Ω : Type
  /-- Its σ-algebra. -/
  [mΩ : MeasurableSpace Ω]
  /-- The law. -/
  μ : Measure Ω
  /-- A probability measure. -/
  [prob : IsProbabilityMeasure μ]
  /-- The SU distances between the leaves in the genealogy of the first site. -/
  d₁ : Ω → Fin 4 → Fin 4 → ℝ
  /-- The SU distances between the leaves in the genealogy of the second site. -/
  d₂ : Ω → Fin 4 → Fin 4 → ℝ
  meas₁ : ∀ u v, Measurable fun ω => d₁ ω u v
  meas₂ : ∀ u v, Measurable fun ω => d₂ ω u v
  nonneg₁ : ∀ ω u v, 0 ≤ d₁ ω u v
  nonneg₂ : ∀ ω u v, 0 ≤ d₂ ω u v
  /-- The Laplace functionals of the pairs of paths are those of the chain. -/
  laplace : ∀ lam, 0 ≤ lam → ∀ x y z w, IsArrangement x y z w →
    ∫ ω, Real.exp (-lam * (d₁ ω x y + d₂ ω z w)) ∂μ = pairValue T ρ lam x y z w
  /-- The two sites have the same one-site law of the paths. -/
  marginal : ∀ lam, 0 ≤ lam → ∀ u v,
    ∫ ω, Real.exp (-lam * d₁ ω u v) ∂μ = ∫ ω, Real.exp (-lam * d₂ ω u v) ∂μ

attribute [instance] PairUnitLaw.mΩ PairUnitLaw.prob

/-- Under a law described by the chain the expected weight of a pair is integrable. -/
theorem integrable_pairWeight {T : PairTree} {ρ : Recomb} (L : PairUnitLaw T ρ)
    {κ : Nucleotide → Bool} {p lam : ℝ} (hlam : 0 ≤ lam)
    (P₁ P₂ : L.Ω → (Fin 4 → Nucleotide) → ℝ) (h₁ : ∀ ω, ∑ X, P₁ ω X = 1)
    (h₂ : ∀ ω, ∑ Y, P₂ ω Y = 1)
    (hD₁ : ∀ ω u v, u ≠ v → ∑ X, P₁ ω X * (if κ (X u) ≠ κ (X v) then 1 else 0) =
      2 * p * (1 - Real.exp (-lam * L.d₁ ω u v)))
    (hD₂ : ∀ ω u v, u ≠ v → ∑ Y, P₂ ω Y * (if κ (Y u) ≠ κ (Y v) then 1 else 0) =
      2 * p * (1 - Real.exp (-lam * L.d₂ ω u v)))
    (t : QTopo) :
    Integrable (fun ω => pairWeightTwo (P₁ ω) (P₂ ω) (lmWeight κ p) t) L.μ := by
  have hm : ∀ (d : L.Ω → Fin 4 → Fin 4 → ℝ), (∀ u v, Measurable fun ω => d ω u v) →
      ∀ u v, Measurable fun ω => Real.exp (-lam * d ω u v) := fun d hd u v =>
    Real.measurable_exp.comp ((hd u v).const_mul _)
  have hmeas : Measurable fun ω =>
      -8 * p ^ 2 + 4 * p ^ 2 *
        (Real.exp (-lam * L.d₁ ω t.leaves.1 t.leaves.2.1) *
            Real.exp (-lam * L.d₂ ω t.leaves.2.2.1 t.leaves.2.2.2) +
          Real.exp (-lam * L.d₂ ω t.leaves.1 t.leaves.2.1) *
            Real.exp (-lam * L.d₁ ω t.leaves.2.2.1 t.leaves.2.2.2)) +
      4 * p ^ 2 * (Real.exp (-lam * L.d₁ ω t.leaves.1 t.leaves.2.1) +
        Real.exp (-lam * L.d₁ ω t.leaves.2.2.1 t.leaves.2.2.2) -
        Real.exp (-lam * L.d₂ ω t.leaves.1 t.leaves.2.1) -
        Real.exp (-lam * L.d₂ ω t.leaves.2.2.1 t.leaves.2.2.2)) := by
    have h1 := hm L.d₁ L.meas₁
    have h2 := hm L.d₂ L.meas₂
    fun_prop
  have hle : ∀ (d : L.Ω → Fin 4 → Fin 4 → ℝ), (∀ ω u v, 0 ≤ d ω u v) →
      ∀ ω u v, 0 ≤ Real.exp (-lam * d ω u v) ∧ Real.exp (-lam * d ω u v) ≤ 1 :=
    fun d hd ω u v => ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by nlinarith [hd ω u v])⟩
  refine Integrable.of_bound (hmeas.aestronglyMeasurable.congr (ae_of_all _ fun ω =>
    (lemmaA (h₁ ω) (h₂ ω) (hD₁ ω) (hD₂ ω) t).symm)) (32 * p ^ 2) (ae_of_all _ fun ω => ?_)
  rw [lemmaA (h₁ ω) (h₂ ω) (hD₁ ω) (hD₂ ω) t, Real.norm_eq_abs]
  obtain ⟨a1, b1⟩ := hle L.d₁ L.nonneg₁ ω t.leaves.1 t.leaves.2.1
  obtain ⟨a2, b2⟩ := hle L.d₂ L.nonneg₂ ω t.leaves.2.2.1 t.leaves.2.2.2
  obtain ⟨a3, b3⟩ := hle L.d₂ L.nonneg₂ ω t.leaves.1 t.leaves.2.1
  obtain ⟨a4, b4⟩ := hle L.d₁ L.nonneg₁ ω t.leaves.2.2.1 t.leaves.2.2.2
  have m1 := mul_nonneg a1 a2
  have m2 := mul_nonneg a3 a4
  have n1 : Real.exp (-lam * L.d₁ ω t.leaves.1 t.leaves.2.1) *
      Real.exp (-lam * L.d₂ ω t.leaves.2.2.1 t.leaves.2.2.2) ≤ 1 := by nlinarith
  have n2 : Real.exp (-lam * L.d₂ ω t.leaves.1 t.leaves.2.1) *
      Real.exp (-lam * L.d₁ ω t.leaves.2.2.1 t.leaves.2.2.2) ≤ 1 := by nlinarith
  have hp : 0 ≤ p ^ 2 := sq_nonneg p
  rw [abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left n1 hp, mul_le_mul_of_nonneg_left n2 hp,
    mul_nonneg hp m1, mul_nonneg hp m2, mul_nonneg hp a1, mul_nonneg hp a2, mul_nonneg hp a3,
    mul_nonneg hp a4, mul_le_mul_of_nonneg_left b1 hp, mul_le_mul_of_nonneg_left b2 hp,
    mul_le_mul_of_nonneg_left b3 hp, mul_le_mul_of_nonneg_left b4 hp]

/-- **The expected weight of a topology under a law described by the chain** is
`chainWeight`: Lemma A on each pair of genealogies, then the Laplace functionals of the chain,
the linear terms cancelling because the two sites have the same one-site law. -/
theorem integral_pairWeight {T : PairTree} {ρ : Recomb} (L : PairUnitLaw T ρ)
    {κ : Nucleotide → Bool} {p lam : ℝ} (hlam : 0 ≤ lam)
    (P₁ P₂ : L.Ω → (Fin 4 → Nucleotide) → ℝ) (h₁ : ∀ ω, ∑ X, P₁ ω X = 1)
    (h₂ : ∀ ω, ∑ Y, P₂ ω Y = 1)
    (hD₁ : ∀ ω u v, u ≠ v → ∑ X, P₁ ω X * (if κ (X u) ≠ κ (X v) then 1 else 0) =
      2 * p * (1 - Real.exp (-lam * L.d₁ ω u v)))
    (hD₂ : ∀ ω u v, u ≠ v → ∑ Y, P₂ ω Y * (if κ (Y u) ≠ κ (Y v) then 1 else 0) =
      2 * p * (1 - Real.exp (-lam * L.d₂ ω u v)))
    (t : QTopo) :
    ∫ ω, pairWeightTwo (P₁ ω) (P₂ ω) (lmWeight κ p) t ∂L.μ = chainWeight T ρ lam p t := by
  set x := t.leaves.1
  set y := t.leaves.2.1
  set z := t.leaves.2.2.1
  set w := t.leaves.2.2.2
  have harr : IsArrangement x y z w ∧ IsArrangement z w x y := by
    cases t <;> exact ⟨by unfold IsArrangement; decide, by unfold IsArrangement; decide⟩
  set E₁ : Fin 4 → Fin 4 → L.Ω → ℝ := fun u v ω => Real.exp (-lam * L.d₁ ω u v)
  set E₂ : Fin 4 → Fin 4 → L.Ω → ℝ := fun u v ω => Real.exp (-lam * L.d₂ ω u v)
  have hm₁ : ∀ u v, Measurable (E₁ u v) := fun u v =>
    Real.measurable_exp.comp ((L.meas₁ u v).const_mul _)
  have hm₂ : ∀ u v, Measurable (E₂ u v) := fun u v =>
    Real.measurable_exp.comp ((L.meas₂ u v).const_mul _)
  have hb₁ : ∀ u v ω, ‖E₁ u v ω‖ ≤ 1 := fun u v ω => by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    nlinarith [L.nonneg₁ ω u v]
  have hb₂ : ∀ u v ω, ‖E₂ u v ω‖ ≤ 1 := fun u v ω => by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    nlinarith [L.nonneg₂ ω u v]
  have hi₁ : ∀ u v, Integrable (E₁ u v) L.μ := fun u v =>
    Integrable.of_bound (hm₁ u v).aestronglyMeasurable 1 (ae_of_all _ (hb₁ u v))
  have hi₂ : ∀ u v, Integrable (E₂ u v) L.μ := fun u v =>
    Integrable.of_bound (hm₂ u v).aestronglyMeasurable 1 (ae_of_all _ (hb₂ u v))
  have hi₁₂ : ∀ u v u' v', Integrable (fun ω => E₁ u v ω * E₂ u' v' ω) L.μ :=
    fun u v u' v' => Integrable.of_bound ((hm₁ u v).mul (hm₂ u' v')).aestronglyMeasurable 1
      (ae_of_all _ fun ω => by
        rw [norm_mul]
        calc ‖E₁ u v ω‖ * ‖E₂ u' v' ω‖ ≤ 1 * 1 :=
              mul_le_mul (hb₁ u v ω) (hb₂ u' v' ω) (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1)
  have hA : ∀ ω, pairWeightTwo (P₁ ω) (P₂ ω) (lmWeight κ p) t =
      -8 * p ^ 2 + 4 * p ^ 2 * (E₁ x y ω * E₂ z w ω + (E₁ z w ω * E₂ x y ω)) +
        4 * p ^ 2 * ((E₁ x y ω - E₂ x y ω) + (E₁ z w ω - E₂ z w ω)) := by
    intro ω
    rw [lemmaA (h₁ ω) (h₂ ω) (A₁ := fun u v => E₁ u v ω) (A₂ := fun u v => E₂ u v ω)
      (hD₁ ω) (hD₂ ω) t]
    ring
  have hL₁ : ∫ ω, E₁ x y ω * E₂ z w ω ∂L.μ = pairValue T ρ lam x y z w := by
    rw [← L.laplace lam hlam x y z w harr.1]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [E₁, E₂]
    rw [← Real.exp_add]; ring_nf
  have hL₂ : ∫ ω, E₁ z w ω * E₂ x y ω ∂L.μ = pairValue T ρ lam z w x y := by
    rw [← L.laplace lam hlam z w x y harr.2]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [E₁, E₂]
    rw [← Real.exp_add]; ring_nf
  have hM : ∀ u v, ∫ ω, (E₁ u v ω - E₂ u v ω) ∂L.μ = 0 := fun u v => by
    rw [integral_sub (hi₁ u v) (hi₂ u v), sub_eq_zero]
    exact L.marginal lam hlam u v
  have hP : Integrable (fun ω => E₁ x y ω * E₂ z w ω + E₁ z w ω * E₂ x y ω) L.μ :=
    (hi₁₂ _ _ _ _).add (hi₁₂ _ _ _ _)
  have hQ : Integrable (fun ω => (E₁ x y ω - E₂ x y ω) + (E₁ z w ω - E₂ z w ω)) L.μ :=
    ((hi₁ x y).sub (hi₂ x y)).add ((hi₁ z w).sub (hi₂ z w))
  have hc : Integrable (fun ω => -8 * p ^ 2 +
      4 * p ^ 2 * (E₁ x y ω * E₂ z w ω + E₁ z w ω * E₂ x y ω)) L.μ :=
    (integrable_const _).add (hP.const_mul _)
  have hd : Integrable (fun ω => 4 * p ^ 2 * (E₁ x y ω * E₂ z w ω + E₁ z w ω * E₂ x y ω))
      L.μ := hP.const_mul _
  have he : Integrable (fun ω => 4 * p ^ 2 * ((E₁ x y ω - E₂ x y ω) + (E₁ z w ω - E₂ z w ω)))
      L.μ := hQ.const_mul _
  rw [integral_congr_ae (ae_of_all _ hA), integral_add hc he, integral_add (integrable_const _) hd,
    integral_const, integral_const_mul, integral_const_mul,
    integral_add (hi₁₂ _ _ _ _) (hi₁₂ _ _ _ _),
    integral_add (f := fun ω => E₁ x y ω - E₂ x y ω) (g := fun ω => E₁ z w ω - E₂ z w ω)
      ((hi₁ x y).sub (hi₂ x y)) ((hi₁ z w).sub (hi₂ z w)), hM, hM, hL₁, hL₂]
  simp [chainWeight, x, y, z, w]

/-- **Premise 3 for a pair unit** (`supp:hudson`), for a lumping `κ` with `p = π_κ (1 - π_κ)` and
lumped rate `lam` (`lm1Weight` under LM1-lumpable models; each of `lm1Weight`, `lm2Weight`,
`lm3Weight` under F81 and K81): when the pattern laws `P₁ ω`, `P₂ ω` of the two sites on their
genealogies satisfy eq. S37-S38, the expected `lmWeight` of `ab|cd` exceeds that of each
alternative by at least `8p² pairBound T lam`, for every recombination rate. -/
theorem premise3_pairUnit {T : PairTree} (hT : T.Valid) {ρ : Recomb} (hρ : ρ.Valid)
    (L : PairUnitLaw T ρ) {κ : Nucleotide → Bool} {p lam : ℝ} (hlam : 0 ≤ lam)
    (P₁ P₂ : L.Ω → (Fin 4 → Nucleotide) → ℝ) (h₁ : ∀ ω, ∑ X, P₁ ω X = 1)
    (h₂ : ∀ ω, ∑ Y, P₂ ω Y = 1)
    (hD₁ : ∀ ω u v, u ≠ v → ∑ X, P₁ ω X * (if κ (X u) ≠ κ (X v) then 1 else 0) =
      2 * p * (1 - Real.exp (-lam * L.d₁ ω u v)))
    (hD₂ : ∀ ω u v, u ≠ v → ∑ Y, P₂ ω Y * (if κ (Y u) ≠ κ (Y v) then 1 else 0) =
      2 * p * (1 - Real.exp (-lam * L.d₂ ω u v)))
    {t : QTopo} (ht : t ≠ .ab_cd) :
    ∫ ω, pairWeightTwo (P₁ ω) (P₂ ω) (lmWeight κ p) t ∂L.μ + 8 * p ^ 2 * pairBound T lam ≤
      ∫ ω, pairWeightTwo (P₁ ω) (P₂ ω) (lmWeight κ p) .ab_cd ∂L.μ := by
  rw [integral_pairWeight L hlam P₁ P₂ h₁ h₂ hD₁ hD₂,
    integral_pairWeight L hlam P₁ P₂ h₁ h₂ hD₁ hD₂]
  exact chainWeight_gap hT hρ hlam p ht

/-- **Premise 3 for a pair unit under LM1** (fig. S2A): `lm1Weight π` is the weight of the lumping
`R/Y` with `p = π_R π_Y`. -/
theorem premise3_lm1 {T : PairTree} (hT : T.Valid) {ρ : Recomb} (hρ : ρ.Valid)
    (L : PairUnitLaw T ρ) (π : Nucleotide → ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (P₁ P₂ : L.Ω → (Fin 4 → Nucleotide) → ℝ) (h₁ : ∀ ω, ∑ X, P₁ ω X = 1)
    (h₂ : ∀ ω, ∑ Y, P₂ ω Y = 1)
    (hD₁ : ∀ ω u v, u ≠ v → ∑ X, P₁ ω X * (if classRY (X u) ≠ classRY (X v) then 1 else 0) =
      2 * (piR π * piY π) * (1 - Real.exp (-lam * L.d₁ ω u v)))
    (hD₂ : ∀ ω u v, u ≠ v → ∑ Y, P₂ ω Y * (if classRY (Y u) ≠ classRY (Y v) then 1 else 0) =
      2 * (piR π * piY π) * (1 - Real.exp (-lam * L.d₂ ω u v)))
    {t : QTopo} (ht : t ≠ .ab_cd) :
    ∫ ω, pairWeightTwo (P₁ ω) (P₂ ω) (lm1Weight π) t ∂L.μ +
        8 * (piR π * piY π) ^ 2 * pairBound T lam ≤
      ∫ ω, pairWeightTwo (P₁ ω) (P₂ ω) (lm1Weight π) .ab_cd ∂L.μ :=
  premise3_pairUnit hT hρ L hlam P₁ P₂ h₁ h₂ hD₁ hD₂ ht

/-- The expected weight of a sum of weights is the sum of the expected weights. -/
theorem pairWeightTwo_sum {ι : Type*} (s : Finset ι) (P₁ P₂ : (Fin 4 → Nucleotide) → ℝ)
    (w : ι → Nucleotide × Nucleotide → Nucleotide × Nucleotide → Nucleotide × Nucleotide →
      Nucleotide × Nucleotide → ℝ) (t : QTopo) :
    pairWeightTwo P₁ P₂ (fun a b c d => ∑ k ∈ s, w k a b c d) t =
      ∑ k ∈ s, pairWeightTwo P₁ P₂ (w k) t := by
  unfold pairWeightTwo
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Y _ => ?_
  rw [Finset.mul_sum]

/-- **Premise 3 for a pair unit with summed weights** (`supp:hudson`): LM1 + LM2 + LM3 under F81
and K81, each lumping `κ k` with its `p k = π_κ (1 - π_κ)` and its lumped rate `lam k`; the margin
is the sum of the margins. -/
theorem premise3_pairUnit_sum {T : PairTree} (hT : T.Valid) {ρ : Recomb} (hρ : ρ.Valid)
    (L : PairUnitLaw T ρ) {ι : Type*} (s : Finset ι) (κ : ι → Nucleotide → Bool)
    (p lam : ι → ℝ) (hlam : ∀ k, 0 ≤ lam k)
    (P₁ P₂ : L.Ω → (Fin 4 → Nucleotide) → ℝ) (h₁ : ∀ ω, ∑ X, P₁ ω X = 1)
    (h₂ : ∀ ω, ∑ Y, P₂ ω Y = 1)
    (hD₁ : ∀ k ω u v, u ≠ v → ∑ X, P₁ ω X * (if κ k (X u) ≠ κ k (X v) then 1 else 0) =
      2 * p k * (1 - Real.exp (-lam k * L.d₁ ω u v)))
    (hD₂ : ∀ k ω u v, u ≠ v → ∑ Y, P₂ ω Y * (if κ k (Y u) ≠ κ k (Y v) then 1 else 0) =
      2 * p k * (1 - Real.exp (-lam k * L.d₂ ω u v)))
    {t : QTopo} (ht : t ≠ .ab_cd) :
    ∫ ω, pairWeightTwo (P₁ ω) (P₂ ω) (fun a b c d => ∑ k ∈ s, lmWeight (κ k) (p k) a b c d) t
        ∂L.μ + ∑ k ∈ s, 8 * p k ^ 2 * pairBound T (lam k) ≤
      ∫ ω, pairWeightTwo (P₁ ω) (P₂ ω) (fun a b c d => ∑ k ∈ s, lmWeight (κ k) (p k) a b c d)
        .ab_cd ∂L.μ := by
  simp only [pairWeightTwo_sum]
  rw [integral_finsetSum _ fun k _ => integrable_pairWeight L (hlam k) P₁ P₂ h₁ h₂ (hD₁ k)
      (hD₂ k) t,
    integral_finsetSum _ fun k _ => integrable_pairWeight L (hlam k) P₁ P₂ h₁ h₂ (hD₁ k)
      (hD₂ k) .ab_cd, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ =>
    premise3_pairUnit hT hρ L (hlam k) P₁ P₂ h₁ h₂ (hD₁ k) (hD₂ k) ht

end Caster.Hudson.PairUnit
