module

public import Caster.Consistency

/-!
# JC69 site laws with saturated and glued edges

The JC69 transition matrix along an edge of length `ℓ` is `z I + (1 - z) U` with
`z = e^{-4ℓ/3}` and `U` the matrix with every entry `1/4` (`sw_jc_transition`, from eq. S22). The
site law on a tree is affine in the matrix of each edge (`edgeLaw_split`), so replacing the matrix
of one edge by `U` (saturating it) or by `I` (gluing it, the length `0`) moves the law by at most
`2 z` or `2 (1 - z)` in total variation.

* `edgeLaw H π M`: the site law on the rooted tree with clusters `H` with the matrix `M A` on the
  edge above each cluster `A`; `treePatternProb` is the case `M A = transition Q (len A)`.
* `satLaw H len S`: JC69 with the edges above the clusters of `S` saturated.
* `satLaw_mass`: it is a probability law when the saturated edges have positive lengths.
* `satLaw_saturate`, `satLaw_glue`: the total variation bounds for saturating and gluing edges.
* `edgeLaw_eq_zero_of_ne`, `edgeLaw_perm`, `edgeLaw_update_sat`: with the edges between two
  leaves `a` and `d` glued, the law vanishes when `a` and `d` carry different letters; JC69 laws
  do not change when the letters are relabelled; a leaf with a saturated edge carries a uniform
  letter independent of the others.
* `satLaw_degenerate`: with every leaf other than `a` and `d` saturated and the path between `a`
  and `d` glued, the law is uniform on the columns in which `a` and `d` agree.
* `treePatternProb_close`: the JC69 law on a tree is within `2 Σ e^{-4ℓ/3}` (over the pendant
  edges of the other leaves) plus `8/3` times the length of the path between `a` and `d` of the
  degenerate law, in total variation.
* `pairExpect_close`: two site laws close in total variation give close expectations to a bounded
  function of a pair of independent sites.
-/

@[expose] public noncomputable section

open Finset Phylogenetics Phylogenetics.Nucleotide

namespace Caster

/-! ### JC69 -/

/-- A sum over the four nucleotides, term by term. -/
@[deprecated "use `Phylogenetics.Nucleotide.sum_univ`" (since := "2026-12-14")]
theorem sw_sum_nucleotide (f : Nucleotide → ℝ) : ∑ x, f x = f A + f G + f C + f T :=
  Nucleotide.sum_univ f

/-- JC69 is a rate matrix. -/
theorem sw_isRateMatrix_jc69 : IsRateMatrix jc69Rate := by
  refine ⟨fun x y hxy => ?_, fun x => ?_⟩
  · simp only [jc69Rate, hxy, ite_false]
    norm_num
  · rw [Nucleotide.sum_univ]
    cases x <;> norm_num [jc69Rate]

/-- The uniform frequencies are stationary for JC69. -/
theorem sw_isStationary_jc69 : IsStationary uniformFreq jc69Rate := by
  intro y
  rw [Nucleotide.sum_univ]
  cases y <;> norm_num [uniformFreq, jc69Rate]

/-- The uniform frequencies sum to one. -/
theorem sw_sum_uniformFreq : ∑ x, uniformFreq x = 1 := by
  rw [Nucleotide.sum_univ]
  norm_num [uniformFreq]

/-- The matrix of a saturated edge: every entry `1/4`. -/
def unifMat : Matrix Nucleotide Nucleotide ℝ := fun _ _ => 1 / 4

/-- **The JC69 transition matrix** (eq. S22): `z I + (1 - z) U` with `z = e^{-4ℓ/3}`. -/
theorem sw_jc_transition (ℓ : ℝ) (i j : Nucleotide) :
    transition jc69Rate ℓ i j = Real.exp (-(4 / 3) * ℓ) * (if i = j then 1 else 0) +
      (1 - Real.exp (-(4 / 3) * ℓ)) * (1 / 4) := by
  rw [eq_S22]
  split_ifs <;> ring

/-- An edge of length `0` is the identity. -/
theorem sw_transition_zero : transition jc69Rate 0 = 1 := by
  ext i j
  rw [sw_jc_transition, Matrix.one_apply]
  simp

/-- The JC69 transition probabilities are nonnegative on edges of nonnegative length. -/
theorem sw_transition_nonneg {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (i j : Nucleotide) :
    0 ≤ transition jc69Rate ℓ i j := by
  rw [sw_jc_transition]
  have h1 : Real.exp (-(4 / 3) * ℓ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h0 := Real.exp_pos (-(4 / 3) * ℓ)
  split_ifs <;> nlinarith

/-- `1 - e^{-4ℓ/3} ≤ 4ℓ/3`. -/
theorem sw_one_sub_exp_le (ℓ : ℝ) : 1 - Real.exp (-(4 / 3) * ℓ) ≤ 4 / 3 * ℓ := by
  have := Real.add_one_le_exp (-(4 / 3) * ℓ)
  linarith

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### Site laws with given edge matrices -/

/-- The factor of the edge above the cluster `A` in the site law with edge matrices `M`, for the
assignment `s` of letters to the clusters. -/
def edgeFactor (H : Finset (Finset X)) (M : Finset X → Matrix Nucleotide Nucleotide ℝ)
    (s : H → Nucleotide) (A : H) : ℝ :=
  if hA : A.1 ≠ univ ∧ parentCluster H A.1 ∈ H then
    M A.1 (s ⟨parentCluster H A.1, hA.2⟩) (s A) else 1

/-- The factor of the root. -/
def rootFactor (H : Finset (Finset X)) (π : Nucleotide → ℝ) (s : H → Nucleotide) : ℝ :=
  if h : (univ : Finset X) ∈ H then π (s ⟨univ, h⟩) else 0

/-- **The site law with edge matrices `M`**: the letter at the root is drawn from `π` and the edge
above each cluster `A` transforms the letter of its parent by `M A`. -/
def edgeLaw (H : Finset (Finset X)) (π : Nucleotide → ℝ)
    (M : Finset X → Matrix Nucleotide Nucleotide ℝ) (x : X → Nucleotide) : ℝ :=
  ∑ s : H → Nucleotide,
    if ∀ (a : X) (h : {a} ∈ H), s ⟨{a}, h⟩ = x a then
      rootFactor H π s * ∏ A : H, edgeFactor H M s A
    else 0

/-- The pattern law on a tree is the site law with the transition matrices of the edges. -/
theorem treePatternProb_eq_edgeLaw (H : Finset (Finset X)) (len : Finset X → ℝ)
    (π : Nucleotide → ℝ) (Q : Matrix Nucleotide Nucleotide ℝ) (x : X → Nucleotide) :
    treePatternProb H len π Q x = edgeLaw H π (fun A => transition Q (len A)) x := rfl

/-- **The site law is affine in the matrix of each edge**: when `M B = z I + (1 - z) U`, the law
is `z` times the law with `M B = I` plus `1 - z` times the law with `M B = U`. -/
theorem edgeLaw_split {H : Finset (Finset X)} (π : Nucleotide → ℝ)
    (M : Finset X → Matrix Nucleotide Nucleotide ℝ) {B : Finset X} (hB : B ∈ H) {z : ℝ}
    (hM : ∀ i j, M B i j = z * (if i = j then 1 else 0) + (1 - z) * (1 / 4))
    (x : X → Nucleotide) :
    edgeLaw H π M x = z * edgeLaw H π (Function.update M B 1) x +
      (1 - z) * edgeLaw H π (Function.update M B unifMat) x := by
  unfold edgeLaw
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  split_ifs with hl
  · set β : H := ⟨B, hB⟩
    have hrest : ∀ c : Matrix Nucleotide Nucleotide ℝ,
        ∏ A ∈ univ.erase β, edgeFactor H (Function.update M B c) s A =
          ∏ A ∈ univ.erase β, edgeFactor H M s A := by
      intro c
      refine prod_congr rfl fun A hA => ?_
      have hAB : A.1 ≠ B := fun h => (mem_erase.1 hA).1 (Subtype.ext h)
      simp only [edgeFactor, Function.update_of_ne hAB]
    have key : edgeFactor H M s β = z * edgeFactor H (Function.update M B 1) s β +
        (1 - z) * edgeFactor H (Function.update M B unifMat) s β := by
      unfold edgeFactor
      by_cases hβ : β.1 ≠ univ ∧ parentCluster H β.1 ∈ H
      · rw [dite_eq_left hβ, dite_eq_left hβ, dite_eq_left hβ]
        simp only [β, Function.update_self, Matrix.one_apply, unifMat]
        rw [hM]
      · rw [dite_eq_right hβ, dite_eq_right hβ, dite_eq_right hβ]
        ring
    rw [← mul_prod_erase univ (edgeFactor H M s) (mem_univ β),
      ← mul_prod_erase univ (edgeFactor H (Function.update M B 1) s) (mem_univ β),
      ← mul_prod_erase univ (edgeFactor H (Function.update M B unifMat) s) (mem_univ β),
      hrest, hrest, key]
    ring
  · ring

/-- The site law with nonnegative edge matrices and root law is nonnegative. -/
theorem edgeLaw_nonneg {H : Finset (Finset X)} {π : Nucleotide → ℝ}
    {M : Finset X → Matrix Nucleotide Nucleotide ℝ} (hπ : ∀ i, 0 ≤ π i)
    (hM : ∀ A ∈ H, A ≠ univ → ∀ i j, 0 ≤ M A i j) (x : X → Nucleotide) :
    0 ≤ edgeLaw H π M x := by
  unfold edgeLaw
  refine sum_nonneg fun s _ => ?_
  split_ifs
  · refine mul_nonneg ?_ (prod_nonneg fun A _ => ?_)
    · unfold rootFactor
      split_ifs
      · exact hπ _
      · exact le_rfl
    · unfold edgeFactor
      split_ifs with hA
      · exact hM A.1 A.2 hA.1 _ _
      · exact zero_le_one
  · exact le_rfl

/-! ### Saturated edges -/

/-- **JC69 with the edges above the clusters of `S` saturated**: the matrix `U` on those edges,
the transition matrix of the length `len A` on the others, the uniform law at the root. -/
def satLaw (H : Finset (Finset X)) (len : Finset X → ℝ) (S : Finset (Finset X))
    (x : X → Nucleotide) : ℝ :=
  edgeLaw H uniformFreq (fun A => if A ∈ S then unifMat else transition jc69Rate (len A)) x

/-- With no saturated edge, `satLaw` is the JC69 pattern law. -/
theorem satLaw_empty (H : Finset (Finset X)) (len : Finset X → ℝ) (x : X → Nucleotide) :
    satLaw H len ∅ x = treePatternProb H len uniformFreq jc69Rate x := by
  simp only [satLaw, notMem_empty, ite_false]
  rfl

/-- `satLaw` is nonnegative on nonnegative lengths. -/
theorem satLaw_nonneg {H : Finset (Finset X)} {len : Finset X → ℝ}
    (hlen : ∀ A ∈ H, A ≠ univ → 0 ≤ len A) (S : Finset (Finset X)) (x : X → Nucleotide) :
    0 ≤ satLaw H len S x := by
  refine edgeLaw_nonneg (fun _ => by norm_num [uniformFreq]) (fun A hA hAu i j => ?_) x
  split_ifs
  · norm_num [unifMat]
  · exact sw_transition_nonneg (hlen A hA hAu) i j

/-- **Saturating or gluing one more edge** (`edgeLaw_split` for JC69): the law with `B` not
saturated is `z` times the law with `B` of length `0` plus `1 - z` times the law with `B`
saturated, `z = e^{-4 len B / 3}`. -/
theorem satLaw_split {H : Finset (Finset X)} (len : Finset X → ℝ) {S : Finset (Finset X)}
    {B : Finset X} (hB : B ∈ H) (hBS : B ∉ S) (x : X → Nucleotide) :
    satLaw H len S x = Real.exp (-(4 / 3) * len B) * satLaw H (Function.update len B 0) S x +
      (1 - Real.exp (-(4 / 3) * len B)) * satLaw H len (insert B S) x := by
  have h := edgeLaw_split uniformFreq
    (fun A => if A ∈ S then unifMat else transition jc69Rate (len A)) hB
    (z := Real.exp (-(4 / 3) * len B)) (fun i j => by
      simp only [hBS, ite_false]
      exact sw_jc_transition (len B) i j) x
  have h1 : Function.update (fun A => if A ∈ S then unifMat else transition jc69Rate (len A)) B 1 =
      fun A => if A ∈ S then unifMat else transition jc69Rate (Function.update len B 0 A) := by
    funext A
    by_cases hAB : A = B
    · subst hAB
      simp [hBS, sw_transition_zero]
    · simp [Function.update_of_ne hAB]
  have h2 : Function.update (fun A => if A ∈ S then unifMat else transition jc69Rate (len A)) B
      unifMat = fun A => if A ∈ insert B S then unifMat else transition jc69Rate (len A) := by
    funext A
    by_cases hAB : A = B
    · subst hAB
      simp
    · simp [hAB]
  unfold satLaw
  rw [h, h1, h2]

/-- **`satLaw` is a probability law** when the saturated edges have positive lengths. -/
theorem satLaw_mass [Nonempty X] {H : Finset (Finset X)} (hH : IsHierarchy H)
    (S : Finset (Finset X)) :
    ∀ len : Finset X → ℝ, (∀ A ∈ S, A ∈ H ∧ 0 < len A) → ∑ x, satLaw H len S x = 1 := by
  induction S using Finset.induction_on with
  | empty =>
    intro len _
    simp_rw [satLaw_empty]
    exact cons_treePatternProb_sum hH sw_isRateMatrix_jc69 sw_isStationary_jc69
      sw_sum_uniformFreq
  | @insert B S hBS ih =>
    intro len hS
    obtain ⟨hB, hlen⟩ := hS B (mem_insert_self B S)
    have hS' : ∀ A ∈ S, A ∈ H ∧ 0 < len A := fun A hA => hS A (mem_insert_of_mem hA)
    have hS'' : ∀ A ∈ S, A ∈ H ∧ 0 < Function.update len B 0 A := fun A hA => by
      have hAB : A ≠ B := fun h => hBS (h ▸ hA)
      rw [Function.update_of_ne hAB]
      exact hS' A hA
    have e := fun x => satLaw_split len hB hBS x (H := H)
    have hsum : ∑ x, satLaw H len S x = Real.exp (-(4 / 3) * len B) *
        ∑ x, satLaw H (Function.update len B 0) S x +
        (1 - Real.exp (-(4 / 3) * len B)) * ∑ x, satLaw H len (insert B S) x := by
      simp_rw [e, sum_add_distrib, ← mul_sum]
    rw [ih len hS', ih _ hS''] at hsum
    have hz : Real.exp (-(4 / 3) * len B) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    have hne : (1 - Real.exp (-(4 / 3) * len B)) ≠ 0 := by linarith
    have : (1 - Real.exp (-(4 / 3) * len B)) * (∑ x, satLaw H len (insert B S) x - 1) = 0 := by
      linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hne
    · linarith

/-- The total variation of an affine combination: `|z a + (1 - z) b - b| ≤ z (a + b)` summed. -/
private theorem sw_sum_abs_le {ι : Type*} (s : Finset ι) {a b : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ i, 0 ≤ b i) {c : ℝ} (hc : 0 ≤ c) :
    ∑ i ∈ s, |c * (a i - b i)| ≤ c * (∑ i ∈ s, a i + ∑ i ∈ s, b i) := by
  rw [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul, abs_of_nonneg hc]
  refine mul_le_mul_of_nonneg_left ?_ hc
  rw [abs_le]
  constructor <;> linarith [ha i, hb i]

/-- **Saturating one edge** moves the law by at most `2 e^{-4 len B / 3}` in total variation. -/
theorem satLaw_sat_step [Nonempty X] {H : Finset (Finset X)} (hH : IsHierarchy H)
    {len : Finset X → ℝ} (hnn : ∀ A ∈ H, A ≠ univ → 0 ≤ len A) {S : Finset (Finset X)}
    (hS : ∀ A ∈ S, A ∈ H ∧ 0 < len A) {B : Finset X} (hB : B ∈ H) (hBS : B ∉ S)
    (hlen : 0 < len B) :
    ∑ x, |satLaw H len S x - satLaw H len (insert B S) x| ≤
      2 * Real.exp (-(4 / 3) * len B) := by
  set z := Real.exp (-(4 / 3) * len B)
  have hnn' : ∀ A ∈ H, A ≠ univ → 0 ≤ Function.update len B 0 A := fun A hA hAu => by
    by_cases hAB : A = B
    · subst hAB; simp
    · rw [Function.update_of_ne hAB]; exact hnn A hA hAu
  have hS'' : ∀ A ∈ S, A ∈ H ∧ 0 < Function.update len B 0 A := fun A hA => by
    have hAB : A ≠ B := fun h => hBS (h ▸ hA)
    rw [Function.update_of_ne hAB]
    exact hS A hA
  have hins : ∀ A ∈ insert B S, A ∈ H ∧ 0 < len A := fun A hA => by
    rcases mem_insert.1 hA with rfl | hA
    · exact ⟨hB, hlen⟩
    · exact hS A hA
  have e : ∀ x, satLaw H len S x - satLaw H len (insert B S) x =
      z * (satLaw H (Function.update len B 0) S x - satLaw H len (insert B S) x) := fun x => by
    rw [satLaw_split len hB hBS x]
    ring
  simp_rw [e]
  have := sw_sum_abs_le univ (satLaw_nonneg hnn' S) (satLaw_nonneg hnn (insert B S))
    (Real.exp_pos (-(4 / 3) * len B)).le
  rw [satLaw_mass hH S _ hS'', satLaw_mass hH (insert B S) len hins] at this
  linarith

/-- **Gluing one edge** (setting its length to `0`) moves the law by at most
`2 (1 - e^{-4 len B / 3})` in total variation. -/
theorem satLaw_glue_step [Nonempty X] {H : Finset (Finset X)} (hH : IsHierarchy H)
    {len : Finset X → ℝ} (hnn : ∀ A ∈ H, A ≠ univ → 0 ≤ len A) {S : Finset (Finset X)}
    (hS : ∀ A ∈ S, A ∈ H ∧ 0 < len A) {B : Finset X} (hB : B ∈ H) (hBS : B ∉ S)
    (hlen : 0 ≤ len B) :
    ∑ x, |satLaw H len S x - satLaw H (Function.update len B 0) S x| ≤
      2 * (1 - Real.exp (-(4 / 3) * len B)) := by
  rcases hlen.eq_or_lt with h0 | hpos
  · have : Function.update len B 0 = len := by
      funext A
      by_cases hAB : A = B
      · subst hAB; simp [h0]
      · rw [Function.update_of_ne hAB]
    simp [this, ← h0]
  set z := Real.exp (-(4 / 3) * len B)
  have hnn' : ∀ A ∈ H, A ≠ univ → 0 ≤ Function.update len B 0 A := fun A hA hAu => by
    by_cases hAB : A = B
    · subst hAB; simp
    · rw [Function.update_of_ne hAB]; exact hnn A hA hAu
  have hS'' : ∀ A ∈ S, A ∈ H ∧ 0 < Function.update len B 0 A := fun A hA => by
    have hAB : A ≠ B := fun h => hBS (h ▸ hA)
    rw [Function.update_of_ne hAB]
    exact hS A hA
  have hins : ∀ A ∈ insert B S, A ∈ H ∧ 0 < len A := fun A hA => by
    rcases mem_insert.1 hA with rfl | hA
    · exact ⟨hB, hpos⟩
    · exact hS A hA
  have e : ∀ x, satLaw H len S x - satLaw H (Function.update len B 0) S x =
      (1 - z) * (satLaw H len (insert B S) x - satLaw H (Function.update len B 0) S x) :=
    fun x => by
      rw [satLaw_split len hB hBS x]
      ring
  simp_rw [e]
  have hz : z ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have := sw_sum_abs_le univ (satLaw_nonneg hnn (insert B S)) (satLaw_nonneg hnn' S)
    (sub_nonneg.2 hz)
  rw [satLaw_mass hH (insert B S) len hins, satLaw_mass hH S _ hS''] at this
  linarith

/-- **Saturating a set of edges**: the JC69 law moves by at most `Σ 2 e^{-4 len B / 3}` over the
saturated edges. -/
theorem satLaw_saturate [Nonempty X] {H : Finset (Finset X)} (hH : IsHierarchy H)
    {len : Finset X → ℝ} (hnn : ∀ A ∈ H, A ≠ univ → 0 ≤ len A) (S : Finset (Finset X))
    (hS : ∀ A ∈ S, A ∈ H ∧ 0 < len A) :
    ∑ x, |treePatternProb H len uniformFreq jc69Rate x - satLaw H len S x| ≤
      ∑ B ∈ S, 2 * Real.exp (-(4 / 3) * len B) := by
  induction S using Finset.induction_on with
  | empty => simp [satLaw_empty]
  | @insert B S hBS ih =>
    have hS' : ∀ A ∈ S, A ∈ H ∧ 0 < len A := fun A hA => hS A (mem_insert_of_mem hA)
    obtain ⟨hB, hlen⟩ := hS B (mem_insert_self B S)
    have h1 := ih hS'
    have h2 := satLaw_sat_step hH hnn hS' hB hBS hlen
    rw [sum_insert hBS]
    calc ∑ x, |treePatternProb H len uniformFreq jc69Rate x - satLaw H len (insert B S) x|
        ≤ ∑ x, (|treePatternProb H len uniformFreq jc69Rate x - satLaw H len S x| +
            |satLaw H len S x - satLaw H len (insert B S) x|) :=
          sum_le_sum fun x _ => abs_sub_le _ _ _
      _ ≤ _ := by rw [sum_add_distrib]; linarith

/-- **Gluing a set of edges**: setting the lengths of the edges of `G` to `0` moves the law by at
most `Σ 2 (1 - e^{-4 len B / 3})` over `G`. -/
theorem satLaw_glue [Nonempty X] {H : Finset (Finset X)} (hH : IsHierarchy H)
    {S : Finset (Finset X)} (G : Finset (Finset X)) :
    ∀ len : Finset X → ℝ, (∀ A ∈ H, A ≠ univ → 0 ≤ len A) → (∀ A ∈ S, A ∈ H ∧ 0 < len A) →
      (∀ B ∈ G, B ∈ H ∧ B ∉ S ∧ B ≠ univ) →
      ∑ x, |satLaw H len S x - satLaw H (fun A => if A ∈ G then 0 else len A) S x| ≤
        ∑ B ∈ G, 2 * (1 - Real.exp (-(4 / 3) * len B)) := by
  induction G using Finset.induction_on with
  | empty =>
    intro len _ _ _
    simp
  | @insert B G hBG ih =>
    intro len hnn hS hG
    have hG' : ∀ C ∈ G, C ∈ H ∧ C ∉ S ∧ C ≠ univ := fun C hC => hG C (mem_insert_of_mem hC)
    obtain ⟨hB, hBS, hBu⟩ := hG B (mem_insert_self B G)
    set lenG := fun A => if A ∈ G then 0 else len A
    have hnnG : ∀ A ∈ H, A ≠ univ → 0 ≤ lenG A := fun A hA hAu => by
      simp only [lenG]; split_ifs
      · exact le_rfl
      · exact hnn A hA hAu
    have hSG : ∀ A ∈ S, A ∈ H ∧ 0 < lenG A := fun A hA => by
      have hAG : A ∉ G := fun h => (hG' A h).2.1 hA
      simp only [lenG, hAG, ite_false]
      exact hS A hA
    have hlenB : lenG B = len B := by simp [lenG, hBG]
    have h2 := satLaw_glue_step hH hnnG hSG hB hBS (hlenB ▸ hnn B hB hBu)
    have hupd : Function.update lenG B 0 = fun A => if A ∈ insert B G then 0 else len A := by
      funext A
      by_cases hAB : A = B
      · subst hAB; simp
      · simp [lenG, hAB]
    rw [hupd, hlenB] at h2
    have h1 := ih len hnn hS hG'
    rw [sum_insert hBG]
    calc ∑ x, |satLaw H len S x - satLaw H (fun A => if A ∈ insert B G then 0 else len A) S x|
        ≤ ∑ x, (|satLaw H len S x - satLaw H lenG S x| +
            |satLaw H lenG S x - satLaw H (fun A => if A ∈ insert B G then 0 else len A) S x|) :=
          sum_le_sum fun x _ => abs_sub_le _ _ _
      _ ≤ _ := by rw [sum_add_distrib]; linarith

/-! ### Glued paths, relabelled letters, saturated leaves -/

/-- **A glued path**: when every edge whose cluster separates `a` from `d` has the identity matrix,
the law vanishes on the columns in which `a` and `d` carry different letters (the letters along
the path between them all agree). -/
theorem edgeLaw_eq_zero_of_ne {H : Finset (Finset X)} (hH : IsHierarchy H) (π : Nucleotide → ℝ)
    {M : Finset X → Matrix Nucleotide Nucleotide ℝ} {a d : X} (had : a ≠ d)
    (hM : ∀ C ∈ H, (a ∈ C ∧ d ∉ C) ∨ (d ∈ C ∧ a ∉ C) → M C = 1) {x : X → Nucleotide}
    (hx : x a ≠ x d) : edgeLaw H π M x = 0 := by
  unfold edgeLaw
  refine sum_eq_zero fun s _ => ?_
  split_ifs with hl
  · by_contra hne
    have hfac : ∀ A : H, edgeFactor H M s A ≠ 0 := fun A h0 =>
      hne (by rw [prod_eq_zero (mem_univ A) h0, mul_zero])
    have hstep : ∀ (C : Finset X) (hC : C ∈ H), ((a ∈ C ∧ d ∉ C) ∨ (d ∈ C ∧ a ∉ C)) →
        ∀ hP : parentCluster H C ∈ H, s ⟨C, hC⟩ = s ⟨parentCluster H C, hP⟩ := by
      intro C hC hCad hP
      have hCu : C ≠ univ := by
        rintro rfl
        rcases hCad with ⟨-, h⟩ | ⟨-, h⟩ <;> exact h (mem_univ _)
      have h := hfac ⟨C, hC⟩
      simp only [edgeFactor, dite_eq_left (show C ≠ univ ∧ parentCluster H C ∈ H from ⟨hCu, hP⟩),
        hM C hC hCad, Matrix.one_apply] at h
      split_ifs at h with h'
      · exact h'.symm
      · exact absurd rfl h
    set L := lca H {a, d}
    have hL : L ∈ H := hH.lca_mem (insert_nonempty _ _)
    have haL : a ∈ L := subset_lca H {a, d} (mem_insert_self _ _)
    have hdL : d ∈ L := subset_lca H {a, d} (mem_insert_of_mem (mem_singleton_self _))
    have chain : ∀ u v : X, ((u = a ∧ v = d) ∨ (u = d ∧ v = a)) → ∀ n : ℕ, ∀ C (hC : C ∈ H),
        (univ : Finset X).card - C.card = n → u ∈ C → v ∉ C → s ⟨C, hC⟩ = s ⟨L, hL⟩ := by
      intro u v huv n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
      intro C hC hn huC hvC
      have huL : u ∈ L := by rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      have hvL : v ∈ L := by rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      have hsep : (a ∈ C ∧ d ∉ C) ∨ (d ∈ C ∧ a ∉ C) := by
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨huC, hvC⟩
        · exact Or.inr ⟨huC, hvC⟩
      have hCu : C ≠ univ := by rintro rfl; exact hvC (mem_univ v)
      have hP := hH.parentCluster_mem hC hCu
      have hCP := hH.ssubset_parentCluster hC hCu
      rw [hstep C hC hsep hP]
      by_cases hvP : v ∈ parentCluster H C
      · have hCL : C ⊂ L := by
          rcases hH.2.2.2 C hC L hL with h | h | h
          · exact ssubset_of_subset_of_ne h fun h' => hvC (h' ▸ hvL)
          · exact absurd (h hvL) hvC
          · exact absurd huL (disjoint_left.1 h huC)
        have hPL : parentCluster H C = L := by
          refine Subset.antisymm (parentCluster_subset hL hCL) (lca_subset hP ?_)
          intro z hz
          simp only [mem_insert, mem_singleton] at hz
          rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hz with rfl | rfl
          · exact hCP.subset huC
          · exact hvP
          · exact hvP
          · exact hCP.subset huC
        simp only [hPL]
      · have hlt : (univ : Finset X).card - (parentCluster H C).card < n := by
          have h1 := card_lt_card hCP
          have h2 := card_le_card (subset_univ (parentCluster H C))
          omega
        exact ih _ hlt _ hP rfl (hCP.subset huC) hvP
    have ha := chain a d (Or.inl ⟨rfl, rfl⟩) _ {a} (hH.2.1 a) rfl (mem_singleton_self a)
      (by simpa using had.symm)
    have hd := chain d a (Or.inr ⟨rfl, rfl⟩) _ {d} (hH.2.1 d) rfl (mem_singleton_self d)
      (by simpa using had)
    exact hx ((hl a (hH.2.1 a)).symm.trans (ha.trans (hd.symm.trans (hl d (hH.2.1 d)))))
  · rfl

/-- **Relabelling the letters**: the law does not change when the letters of all the leaves are
relabelled by a permutation that preserves `π` and the edge matrices. -/
theorem edgeLaw_perm {H : Finset (Finset X)} {π : Nucleotide → ℝ}
    {M : Finset X → Matrix Nucleotide Nucleotide ℝ} (σ : Equiv.Perm Nucleotide)
    (hπ : ∀ i, π (σ i) = π i) (hM : ∀ A i j, M A (σ i) (σ j) = M A i j) (x : X → Nucleotide) :
    edgeLaw H π M (fun y => σ (x y)) = edgeLaw H π M x := by
  let e : (H → Nucleotide) ≃ (H → Nucleotide) :=
    { toFun := fun s A => σ (s A)
      invFun := fun s A => σ.symm (s A)
      left_inv := fun s => by simp
      right_inv := fun s => by simp }
  unfold edgeLaw
  refine (Fintype.sum_equiv e _ _ fun s => ?_).symm
  change _ = (if ∀ (a : X) (h : {a} ∈ H), σ (s ⟨{a}, h⟩) = σ (x a) then
      rootFactor H π (fun A => σ (s A)) * ∏ A : H, edgeFactor H M (fun A => σ (s A)) A else 0)
  have hleaf : (∀ (a : X) (h : {a} ∈ H), σ (s ⟨{a}, h⟩) = σ (x a)) ↔
      (∀ (a : X) (h : {a} ∈ H), s ⟨{a}, h⟩ = x a) := by
    simp only [EmbeddingLike.apply_eq_iff_eq]
  have hroot : rootFactor H π (fun A => σ (s A)) = rootFactor H π s := by
    unfold rootFactor
    split_ifs
    · exact hπ _
    · rfl
  have hprod : ∏ A : H, edgeFactor H M (fun A => σ (s A)) A = ∏ A : H, edgeFactor H M s A := by
    refine prod_congr rfl fun A _ => ?_
    unfold edgeFactor
    split_ifs
    · exact hM _ _ _
    · rfl
  simp only [hleaf, hroot, hprod]

/-- **A saturated leaf**: when the edge above the leaf `b` has the matrix `U`, changing the letter
of `b` does not change the law. -/
theorem edgeLaw_update_sat {H : Finset (Finset X)} (hH : IsHierarchy H) (π : Nucleotide → ℝ)
    {M : Finset X → Matrix Nucleotide Nucleotide ℝ} {b : X} (hbu : ({b} : Finset X) ≠ univ)
    (hM : M {b} = unifMat) (x : X → Nucleotide) (y : Nucleotide) :
    edgeLaw H π M (Function.update x b y) = edgeLaw H π M x := by
  set β : H := ⟨{b}, hH.2.1 b⟩
  let τ := Equiv.swap (x b) y
  have hττ : ∀ u, τ (τ u) = u := fun u => Equiv.swap_apply_self _ _ _
  let e : (H → Nucleotide) ≃ (H → Nucleotide) :=
    { toFun := fun s => Function.update s β (τ (s β))
      invFun := fun s => Function.update s β (τ (s β))
      left_inv := fun s => by
        simp only [Function.update_self, Function.update_idem, hττ, Function.update_eq_self]
      right_inv := fun s => by
        simp only [Function.update_self, Function.update_idem, hττ, Function.update_eq_self] }
  unfold edgeLaw
  refine (Fintype.sum_equiv e _ _ fun s => ?_).symm
  have he : ∀ A : H, A ≠ β → e s A = s A := fun A hA => Function.update_of_ne hA _ _
  have heβ : e s β = τ (s β) := Function.update_self _ _ _
  have hleaf : (∀ (a : X) (h : {a} ∈ H), e s ⟨{a}, h⟩ = Function.update x b y a) ↔
      (∀ (a : X) (h : {a} ∈ H), s ⟨{a}, h⟩ = x a) := by
    refine forall_congr' fun a => forall_congr' fun h => ?_
    by_cases hab : a = b
    · subst hab
      have : (⟨{a}, h⟩ : H) = β := rfl
      rw [this, heβ, Function.update_self, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
    · have hne : (⟨{a}, h⟩ : H) ≠ β := fun h' => hab (singleton_injective (congrArg Subtype.val h'))
      rw [he _ hne, Function.update_of_ne hab]
  have hroot : rootFactor H π (e s) = rootFactor H π s := by
    unfold rootFactor
    split_ifs with hu
    · have hne : (⟨univ, hu⟩ : H) ≠ β := fun h' => hbu (congrArg Subtype.val h').symm
      rw [he _ hne]
    · rfl
  have hprod : ∏ A : H, edgeFactor H M (e s) A = ∏ A : H, edgeFactor H M s A := by
    refine prod_congr rfl fun A _ => ?_
    unfold edgeFactor
    split_ifs with hA
    · by_cases hAβ : A = β
      · subst hAβ
        simp only [β, hM, unifMat]
      · have hpar : (⟨parentCluster H A.1, hA.2⟩ : H) ≠ β := by
          intro h'
          have hP : parentCluster H A.1 = {b} := congrArg Subtype.val h'
          have hss := hH.ssubset_parentCluster A.2 hA.1
          rw [hP] at hss
          rcases subset_singleton_iff.1 hss.subset with h0 | h1
          · exact (hH.2.2.1 A.1 A.2).ne_empty h0
          · exact hss.ne h1
        rw [he _ hpar, he _ hAβ]
    · rfl
  simp only [hleaf, hroot, hprod]

/-- A function invariant under changing the letter of any leaf other than `a` and `d` takes the
same value on two columns that agree at `a` and `d`. -/
theorem eq_of_update_invariant {P : (X → Nucleotide) → ℝ} {a d : X}
    (hP : ∀ x b y, b ≠ a → b ≠ d → P (Function.update x b y) = P x) {u v : X → Nucleotide}
    (ha : u a = v a) (hd : u d = v d) : P u = P v := by
  have key : ∀ D : Finset X, (∀ z ∈ D, z ≠ a ∧ z ≠ d) →
      P u = P (fun z => if z ∈ D then v z else u z) := by
    intro D
    induction D using Finset.induction_on with
    | empty => intro _; simp
    | @insert w D hwD ih =>
      intro hD
      have hw := hD w (mem_insert_self w D)
      have h1 : (fun z => if z ∈ insert w D then v z else u z) =
          Function.update (fun z => if z ∈ D then v z else u z) w (v w) := by
        funext z
        by_cases hzw : z = w
        · subst hzw; simp
        · simp [hzw]
      rw [h1, hP _ w _ hw.1 hw.2, ih fun z hz => hD z (mem_insert_of_mem hz)]
  rw [key (univ.filter fun z => z ≠ a ∧ z ≠ d) fun z hz => (mem_filter.1 hz).2]
  congr 1
  funext z
  by_cases h : z ≠ a ∧ z ≠ d
  · simp [h]
  · have : z = a ∨ z = d := by tauto
    rcases this with rfl | rfl
    · simp [ha]
    · simp [hd]

/-! ### The degenerate law -/

/-- The columns in which `a` and `d` carry the same letter. -/
def agreeSet (a d : X) : Finset (X → Nucleotide) := univ.filter fun x => x a = x d

/-- **The degenerate law**: uniform on the columns in which `a` and `d` agree (the letters of `a`
and `d` equal and uniform, those of the other leaves independent and uniform). -/
def degLaw (a d : X) (x : X → Nucleotide) : ℝ :=
  if x a = x d then 1 / (agreeSet a d).card else 0

/-- The degenerate law is a probability law. -/
theorem degLaw_nonneg (a d : X) (x : X → Nucleotide) : 0 ≤ degLaw a d x := by
  unfold degLaw
  split_ifs
  · positivity
  · exact le_rfl

theorem degLaw_sum (a d : X) : ∑ x, degLaw a d x = 1 := by
  unfold degLaw
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hpos : 0 < (agreeSet a d).card :=
    card_pos.2 ⟨fun _ => A, mem_filter.2 ⟨mem_univ _, rfl⟩⟩
  have : ((univ.filter fun x : X → Nucleotide => x a = x d).card : ℝ) ≠ 0 := by
    exact_mod_cast hpos.ne'
  simp only [agreeSet] at *
  field_simp

/-- The other leaves, saturated in the degenerate law. -/
def satLeaves (a d : X) : Finset (Finset X) :=
  (univ.filter fun y => y ≠ a ∧ y ≠ d).image fun y => ({y} : Finset X)

/-- The edges of the path between `a` and `d`, glued in the degenerate law. -/
def pathEdges (H : Finset (Finset X)) (a d : X) : Finset (Finset X) :=
  H.filter fun C => (a ∈ C ∧ d ∉ C) ∨ (d ∈ C ∧ a ∉ C)

/-- **The degenerate law on a tree**: with the pendant edges of the leaves other than `a` and `d`
saturated and the path between `a` and `d` glued, the JC69 law is the degenerate law. -/
theorem satLaw_degenerate [Nonempty X] {H : Finset (Finset X)} (hH : IsHierarchy H)
    (len : Finset X → ℝ) {a d : X} (had : a ≠ d) (hpos : ∀ y, y ≠ a → y ≠ d → 0 < len {y})
    (x : X → Nucleotide) :
    satLaw H (fun A => if A ∈ pathEdges H a d then 0 else len A) (satLeaves a d) x =
      degLaw a d x := by
  set lenG := fun A => if A ∈ pathEdges H a d then 0 else len A
  set M : Finset X → Matrix Nucleotide Nucleotide ℝ :=
    fun A => if A ∈ satLeaves a d then unifMat else transition jc69Rate (lenG A)
  set P := satLaw H lenG (satLeaves a d)
  have hsat : ∀ A ∈ satLeaves a d, ∃ y, y ≠ a ∧ y ≠ d ∧ A = {y} := by
    intro A hA
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hA
    exact ⟨y, (mem_filter.1 hy).2.1, (mem_filter.1 hy).2.2, rfl⟩
  have hmass : ∑ x, P x = 1 := by
    refine satLaw_mass hH _ lenG fun A hA => ?_
    obtain ⟨y, hya, hyd, rfl⟩ := hsat A hA
    refine ⟨hH.2.1 y, ?_⟩
    have : ({y} : Finset X) ∉ pathEdges H a d := by
      simp [pathEdges, Ne.symm hya, Ne.symm hyd]
    simp only [lenG, this, ite_false]
    exact hpos y hya hyd
  -- the support
  have hsupp : ∀ x : X → Nucleotide, x a ≠ x d → P x = 0 := fun x hx =>
    edgeLaw_eq_zero_of_ne hH _ had (fun C hC hsep => by
      have hCs : C ∉ satLeaves a d := by
        intro h
        obtain ⟨y, hya, hyd, rfl⟩ := hsat C h
        rcases hsep with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact hya (mem_singleton.1 h1).symm
        · exact hyd (mem_singleton.1 h1).symm
      have hCG : C ∈ pathEdges H a d := mem_filter.2 ⟨hC, hsep⟩
      simp only [hCs, ite_false, lenG, hCG, ite_true, sw_transition_zero]) hx
  -- relabelling the letters
  have hperm : ∀ (σ : Equiv.Perm Nucleotide) (x : X → Nucleotide),
      P (fun y => σ (x y)) = P x := fun σ x =>
    edgeLaw_perm σ (fun _ => rfl) (fun A i j => by
      by_cases hA : A ∈ satLeaves a d
      · rw [ite_eq_left hA]
        rfl
      · rw [ite_eq_right hA, sw_jc_transition, sw_jc_transition]
        simp only [EmbeddingLike.apply_eq_iff_eq]) x
  -- the saturated leaves
  have hupd : ∀ x b y, b ≠ a → b ≠ d → P (Function.update x b y) = P x := by
    intro x b y hba hbd
    have hbu : ({b} : Finset X) ≠ univ := fun h => hba (by
      have : a ∈ ({b} : Finset X) := h ▸ mem_univ a
      exact (mem_singleton.1 this).symm)
    have hbS : ({b} : Finset X) ∈ satLeaves a d :=
      mem_image.2 ⟨b, mem_filter.2 ⟨mem_univ _, hba, hbd⟩, rfl⟩
    exact edgeLaw_update_sat hH _ hbu (by simp only [hbS, ite_true]) x y
  -- constant on the agreeing columns
  set κ := P fun _ => A
  have hconst : ∀ x : X → Nucleotide, x a = x d → P x = κ := by
    intro x hx
    rw [← hperm (Equiv.swap (x a) A) x]
    refine eq_of_update_invariant hupd ?_ ?_
    · simp
    · simp [← hx]
  have hPx : ∀ x, P x = if x a = x d then κ else 0 := fun x => by
    split_ifs with h
    · exact hconst x h
    · exact hsupp x h
  have hκ : κ = 1 / (agreeSet a d).card := by
    have h1 : ∑ x, P x = (agreeSet a d).card * κ := by
      simp_rw [hPx]
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      rfl
    have hpos' : 0 < (agreeSet a d).card :=
      card_pos.2 ⟨fun _ => A, mem_filter.2 ⟨mem_univ _, rfl⟩⟩
    have : ((agreeSet a d).card : ℝ) ≠ 0 := by exact_mod_cast hpos'.ne'
    rw [hmass] at h1
    field_simp
    linarith
  change P x = degLaw a d x
  rw [hPx, degLaw, hκ]

/-- **The JC69 law on a tree is close to the degenerate law**: in total variation, within
`Σ 2 e^{-4ℓ/3}` over the pendant edges of the leaves other than `a` and `d`, plus `8/3` times the
length of the path between `a` and `d`. -/
theorem treePatternProb_close [Nonempty X] {H : Finset (Finset X)} (hH : IsHierarchy H)
    {len : Finset X → ℝ} (hnn : ∀ A ∈ H, A ≠ univ → 0 ≤ len A) {a d : X} (had : a ≠ d)
    (hpos : ∀ y, y ≠ a → y ≠ d → 0 < len {y}) :
    ∑ x, |treePatternProb H len uniformFreq jc69Rate x - degLaw a d x| ≤
      ∑ y ∈ univ.filter (fun y => y ≠ a ∧ y ≠ d), 2 * Real.exp (-(4 / 3) * len {y}) +
        8 / 3 * ∑ C ∈ pathEdges H a d, len C := by
  have hS : ∀ A ∈ satLeaves a d, A ∈ H ∧ 0 < len A := fun A hA => by
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hA
    exact ⟨hH.2.1 y, hpos y (mem_filter.1 hy).2.1 (mem_filter.1 hy).2.2⟩
  have h1 := satLaw_saturate hH hnn _ hS
  rw [show ∑ B ∈ satLeaves a d, 2 * Real.exp (-(4 / 3) * len B) =
      ∑ y ∈ univ.filter (fun y => y ≠ a ∧ y ≠ d), 2 * Real.exp (-(4 / 3) * len {y}) from
    sum_image fun y _ z _ h => singleton_injective h] at h1
  have hG : ∀ B ∈ pathEdges H a d, B ∈ H ∧ B ∉ satLeaves a d ∧ B ≠ univ := by
    intro B hB
    obtain ⟨hBH, hsep⟩ := mem_filter.1 hB
    refine ⟨hBH, fun h => ?_, fun h => ?_⟩
    · obtain ⟨y, hy, rfl⟩ := mem_image.1 h
      rcases hsep with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact (mem_filter.1 hy).2.1 (mem_singleton.1 h1).symm
      · exact (mem_filter.1 hy).2.2 (mem_singleton.1 h1).symm
    · subst h
      rcases hsep with ⟨-, h⟩ | ⟨-, h⟩ <;> exact h (mem_univ _)
  have h2 := satLaw_glue hH (S := satLeaves a d) (pathEdges H a d) len hnn hS hG
  have h3 : ∑ B ∈ pathEdges H a d, 2 * (1 - Real.exp (-(4 / 3) * len B)) ≤
      8 / 3 * ∑ C ∈ pathEdges H a d, len C := by
    rw [mul_sum]
    refine sum_le_sum fun B _ => ?_
    linarith [sw_one_sub_exp_le (len B)]
  simp_rw [satLaw_degenerate hH len had hpos] at h2
  calc ∑ x, |treePatternProb H len uniformFreq jc69Rate x - degLaw a d x|
      ≤ ∑ x, (|treePatternProb H len uniformFreq jc69Rate x - satLaw H len (satLeaves a d) x| +
          |satLaw H len (satLeaves a d) x - degLaw a d x|) :=
        sum_le_sum fun x _ => abs_sub_le _ _ _
    _ ≤ _ := by rw [sum_add_distrib]; linarith

/-! ### Pairs of sites -/

/-- **Close site laws give close expectations on pairs of sites**: for two probability laws `P`,
`P'` on the columns and a function `f` of a pair of columns bounded by `K`, the expectations of
`f` under two independent sites of `P` and of `P'` differ by at most `2 K` times the total
variation `Σ |P - P'|`. -/
theorem pairExpect_close {P P' : (X → Nucleotide) → ℝ} (hP0 : ∀ x, 0 ≤ P x)
    (hP1 : ∑ x, P x = 1) (hP0' : ∀ x, 0 ≤ P' x) (hP1' : ∑ x, P' x = 1)
    (f : (X → Nucleotide × Nucleotide) → ℝ) {K : ℝ} (hf : ∀ m, |f m| ≤ K) :
    |∑ m, P (fun i => (m i).1) * P (fun i => (m i).2) * f m -
        ∑ m, P' (fun i => (m i).1) * P' (fun i => (m i).2) * f m| ≤
      2 * K * ∑ x, |P x - P' x| := by
  have hK : 0 ≤ K := (abs_nonneg _).trans (hf fun _ => (A, A))
  set e := Equiv.arrowProdEquivProdArrow X (fun _ => Nucleotide) (fun _ => Nucleotide)
  have hsplit : ∀ Q : (X → Nucleotide) → ℝ,
      ∑ m, Q (fun i => (m i).1) * Q (fun i => (m i).2) * f m =
        ∑ u, ∑ v, Q u * Q v * f (fun i => (u i, v i)) := fun Q => by
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv e _ _ fun m => rfl
  rw [hsplit, hsplit, ← sum_sub_distrib]
  simp_rw [← sum_sub_distrib, ← sub_mul]
  set d := ∑ x, |P x - P' x|
  calc |∑ u, ∑ v, (P u * P v - P' u * P' v) * f (fun i => (u i, v i))|
      ≤ ∑ u, ∑ v, (P u * |P v - P' v| + P' v * |P u - P' u|) * K := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => ?_)
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_)
        rw [abs_mul]
        refine mul_le_mul ?_ (hf _) (abs_nonneg _)
          (add_nonneg (mul_nonneg (hP0 u) (abs_nonneg _)) (mul_nonneg (hP0' v) (abs_nonneg _)))
        have : P u * P v - P' u * P' v = P u * (P v - P' v) + P' v * (P u - P' u) := by ring
        rw [this]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (hP0 u), abs_of_nonneg (hP0' v)]
    _ = 2 * K * d := by
        have e : ∀ u v, (P u * |P v - P' v| + P' v * |P u - P' u|) * K =
            P u * (|P v - P' v| * K) + (|P u - P' u| * K) * P' v := fun u v => by ring
        simp_rw [e, sum_add_distrib, ← Finset.sum_mul_sum, hP1, hP1', ← sum_mul]
        ring

end Caster
