module

public import Caster.Foundations.Substitution
public import Phylogenetics.Hierarchy.Basic

/-!
# The pruning recursion for the law of a site pattern on a tree

A site evolves along a rooted tree with clusters `H`: the state at the root is drawn from `π`, and
the edge above a cluster `A`, of length `len A`, transforms the state of its parent by
`transition Q (len A)`. Each cluster `A` carries an *evidence* vector `E A : α → ℝ` (for the law
of a pattern `x`, the indicator of `x a` at the leaf `{a}` and `1` elsewhere). The law sums, over
the assignments of states to the clusters, the product of `π` at the root, the evidence and the
transition probabilities.

* `siteLaw_weight`, `siteLaw_sum`: the summand and the sum, over the assignments of states to the
  clusters of an upward-closed family `D ⊆ H` (the clusters of `H` that remain once the subtrees
  below some clusters are summed out).
* `siteLaw_cond H D len Q E A i`: the conditional likelihood of the evidence below `A` given the
  state `i` at `A` (Felsenstein's pruning recursion): `E A i` times, for each child `B` of `A` in
  `D`, `∑ j, transition Q (len B) i j * siteLaw_cond H D len Q E B j`.
* `siteLaw_sum_eq_cond`: the law is `∑ i, π i * siteLaw_cond H H len Q E univ i`. Summing out the
  state of a cluster `M` that has no child left (a leaf of the remaining family) multiplies the
  evidence at its parent by `∑ j, transition Q (len M) i j * E M j` and does not change the
  conditional likelihoods of the other clusters; repeating this down to the root gives the
  recursion.
* `siteLaw_leafEv e`: the evidence `e a` at each leaf `{a}` and `1` at the other clusters.
* `siteLaw_cond_restrict`: summing out the leaves outside a set `S` (the evidence
  `siteLaw_restrictEv S y`), the conditional likelihood at a cluster `A` that meets `S` is that of
  the trace of `A` in the induced tree on `S`, carried along the chain of edges from `A` down to the
  smallest cluster with the same trace (`siteLaw_chainLen`). Subtrees with no leaf in `S` carry no
  evidence (`siteLaw_cond_disjoint`).
* `siteLaw_transition_add`, `siteLaw_sum_transition`, `siteLaw_stationary`, `siteLaw_reversible`:
  Chapman–Kolmogorov, rows summing to one, stationarity and detailed balance for the transition
  matrices.
-/

@[expose] public noncomputable section

open Finset

namespace Phylogenetics

variable {α : Type*} [Fintype α] [DecidableEq α]
variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### Transition matrices -/

/-- The transition matrix of a branch of length zero is the identity. -/
theorem siteLaw_transition_zero (Q : Matrix α α ℝ) : transition Q 0 = 1 := by
  simp [transition]

/-- **Chapman–Kolmogorov**: two consecutive branches act as one branch of the summed length. -/
theorem siteLaw_transition_add (Q : Matrix α α ℝ) (s t : ℝ) (i k : α) :
    transition Q (s + t) i k = ∑ j, transition Q s i j * transition Q t j k := by
  rw [transition, Matrix.exp_add_smul, Matrix.mul_apply]
  rfl

/-- The rows of a transition matrix of a rate matrix sum to one. -/
theorem siteLaw_sum_transition {Q : Matrix α α ℝ} (hQ : IsRateMatrix Q) (t : ℝ) (i : α) :
    ∑ j, transition Q t i j = 1 := by
  have h1 : Matrix.mulVec Q (fun _ => (1 : ℝ)) = 0 := by
    funext x
    simpa [Matrix.mulVec, dotProduct] using hQ.row_sum x
  have := congrFun (Matrix.exp_smul_mulVec_one h1 t) i
  simpa [Matrix.mulVec, dotProduct, transition] using this

/-- A stationary distribution is fixed by every transition matrix. -/
theorem siteLaw_stationary {π : α → ℝ} {Q : Matrix α α ℝ} (hπ : IsStationary π Q) (t : ℝ)
    (j : α) : ∑ i, π i * transition Q t i j = π j := by
  have h0 : Matrix.vecMul π Q = 0 := by
    funext y
    simpa [Matrix.vecMul, dotProduct] using hπ y
  have := congrFun (Matrix.vecMul_exp_smul_of_vecMul_eq_zero h0 t) j
  simpa [Matrix.vecMul, dotProduct, transition] using this

/-- **Detailed balance** for the transition matrices of a reversible rate matrix. -/
theorem siteLaw_reversible {π : α → ℝ} {Q : Matrix α α ℝ} (hrev : IsReversible π Q) (t : ℝ)
    (i j : α) : π i * transition Q t i j = π j * transition Q t j i :=
  Matrix.exp_smul_detailed_balance hrev t i j

/-! ### Sums over the assignments of states to a family of clusters -/

/-- The assignment `s` of states to the clusters of `D`, extended to all sets by `default`. -/
def siteLaw_ext [Inhabited α] (D : Finset (Finset X)) (s : D → α) : Finset X → α :=
  fun A => if h : A ∈ D then s ⟨A, h⟩ else default

/-- The assignment `s` on `D.erase M`, extended by the state `j` at `M`. -/
def siteLaw_extend {D : Finset (Finset X)} {M : Finset X} (s : D.erase M → α) (j : α) :
    D → α :=
  fun A => if h : A.1 = M then j else s ⟨A.1, mem_erase.2 ⟨h, A.2⟩⟩

omit [DecidableEq α] [Fintype X] in
/-- A sum over the assignments on `D` is a sum over the assignments on `D.erase M` and over the
state at `M`. -/
theorem siteLaw_sum_split {D : Finset (Finset X)} {M : Finset X} (hM : M ∈ D)
    (f : (D → α) → ℝ) :
    ∑ s, f s = ∑ s : D.erase M → α, ∑ j, f (siteLaw_extend s j) := by
  let e : (D.erase M → α) × α ≃ (D → α) :=
    { toFun := fun p => siteLaw_extend p.1 p.2
      invFun := fun s => (fun A => s ⟨A.1, mem_of_mem_erase A.2⟩, s ⟨M, hM⟩)
      left_inv := by
        rintro ⟨s, j⟩
        ext A
        · simp [siteLaw_extend, (mem_erase.1 A.2).1]
        · simp [siteLaw_extend]
      right_inv := by
        intro s
        funext A
        by_cases h : A.1 = M
        · simp only [siteLaw_extend, h, dite_true]
          exact congrArg s (Subtype.ext h.symm)
        · simp [siteLaw_extend, h] }
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv e (fun p => f (e p)) f (fun _ => rfl)).symm

omit [Fintype α] [DecidableEq α] [Fintype X] in
/-- Extending an assignment on `D.erase M` by the state `j` at `M` updates its extension at `M`. -/
theorem siteLaw_ext_extend [Inhabited α] {D : Finset (Finset X)} {M : Finset X} (hM : M ∈ D)
    (s : D.erase M → α) (j : α) :
    siteLaw_ext D (siteLaw_extend s j) = Function.update (siteLaw_ext (D.erase M) s) M j := by
  funext A
  by_cases hA : A = M
  · subst hA
    simp [siteLaw_ext, siteLaw_extend, hM]
  · rw [Function.update_of_ne hA]
    by_cases hAD : A ∈ D
    · have hAD' : A ∈ D.erase M := mem_erase.2 ⟨hA, hAD⟩
      simp [siteLaw_ext, siteLaw_extend, hAD, hAD', hA]
    · have hAD' : A ∉ D.erase M := fun h => hAD (mem_of_mem_erase h)
      simp [siteLaw_ext, hAD, hAD']

/-! ### The law with evidence -/

/-- The summand of the law for an assignment `t` of states: `π` at the root, the evidence at the
clusters of `D`, and the transition probabilities along the edges above the clusters of `D` other
than the root. -/
def siteLaw_weight (H D : Finset (Finset X)) (len : Finset X → ℝ) (π : α → ℝ)
    (Q : Matrix α α ℝ) (E : Finset X → α → ℝ) (t : Finset X → α) : ℝ :=
  π (t univ) * (∏ A ∈ D, E A (t A)) *
    ∏ A ∈ D.erase univ, transition Q (len A) (t (parentCluster H A)) (t A)

/-- The law with evidence `E` on the family of clusters `D`: the sum of `siteLaw_weight` over the
assignments of states to the clusters of `D`. -/
def siteLaw_sum [Inhabited α] (H D : Finset (Finset X)) (len : Finset X → ℝ) (π : α → ℝ)
    (Q : Matrix α α ℝ) (E : Finset X → α → ℝ) : ℝ :=
  ∑ s : D → α, siteLaw_weight H D len π Q E (siteLaw_ext D s)

/-- **The conditional likelihood** (Felsenstein's pruning recursion) of the evidence below the
cluster `A`, given the state `i` at `A`, in the family `D`: `E A i` times, for each child `B` of
`A` in `D`, the sum over the state `j` at `B` of `transition Q (len B) i j` times the conditional
likelihood at `B`. -/
def siteLaw_cond (H D : Finset (Finset X)) (len : Finset X → ℝ) (Q : Matrix α α ℝ)
    (E : Finset X → α → ℝ) (A : Finset X) (i : α) : ℝ :=
  E A i * ∏ B ∈ ((childClusters H A).filter (· ∈ D)).attach,
    ∑ j, transition Q (len B) i j * siteLaw_cond H D len Q E B j
termination_by #A
decreasing_by exact card_lt_card (mem_childClusters.1 (mem_filter.1 B.2).1).2.1

/-- The pruning recursion, as an equation. -/
theorem siteLaw_cond_eq (H D : Finset (Finset X)) (len : Finset X → ℝ) (Q : Matrix α α ℝ)
    (E : Finset X → α → ℝ) (A : Finset X) (i : α) :
    siteLaw_cond H D len Q E A i = E A i * ∏ B ∈ (childClusters H A).filter (· ∈ D),
      ∑ j, transition Q (len B) i j * siteLaw_cond H D len Q E B j := by
  rw [siteLaw_cond]
  exact congrArg _ (prod_attach _ (fun B => ∑ j, transition Q (len B) i j *
    siteLaw_cond H D len Q E B j))

/-! ### Summing out a leaf of the family -/

section Elimination

variable {H D : Finset (Finset X)} {M : Finset X}

/-- The evidence after summing out the state of the cluster `M`: the evidence at the parent `P`
of `M` is multiplied by `∑ j, transition Q (len M) i j * E M j`. -/
def siteLaw_absorb (H : Finset (Finset X)) (len : Finset X → ℝ) (Q : Matrix α α ℝ)
    (E : Finset X → α → ℝ) (M : Finset X) : Finset X → α → ℝ :=
  Function.update E (parentCluster H M)
    fun i => E (parentCluster H M) i * ∑ j, transition Q (len M) i j * E M j

/-- The summand with the state `j` at a cluster `M ≠ univ` of `D` that has no child in `D`: the
summand on `D.erase M` times the evidence at `M` and the transition probability along the edge
above `M`. -/
theorem siteLaw_weight_update (hH : IsHierarchy H) (hDH : D ⊆ H) (hMD : M ∈ D)
    (hMu : M ≠ univ) (hmin : ∀ B ∈ D, ¬ B ⊂ M) (len : Finset X → ℝ) (π : α → ℝ)
    (Q : Matrix α α ℝ) (E : Finset X → α → ℝ) (t : Finset X → α) (j : α) :
    siteLaw_weight H D len π Q E (Function.update t M j) =
      siteLaw_weight H (D.erase M) len π Q E t *
        (E M j * transition Q (len M) (t (parentCluster H M)) j) := by
  have hMH : M ∈ H := hDH hMD
  have hPM : parentCluster H M ≠ M := (hH.ssubset_parentCluster hMH hMu).ne'
  have hpar : ∀ A ∈ (D.erase M).erase univ, parentCluster H A ≠ M := by
    intro A hA h
    obtain ⟨hAu, hA⟩ := mem_erase.1 hA
    have hAD := mem_of_mem_erase hA
    exact hmin A hAD (h ▸ hH.ssubset_parentCluster (hDH hAD) hAu)
  have hE : ∏ A ∈ D, E A (Function.update t M j A) = E M j * ∏ A ∈ D.erase M, E A (t A) := by
    rw [← mul_prod_erase D _ hMD, Function.update_self]
    congr 1
    refine prod_congr rfl fun A hA => ?_
    rw [Function.update_of_ne (mem_erase.1 hA).1]
  have hT : ∏ A ∈ D.erase univ, transition Q (len A)
      (Function.update t M j (parentCluster H A)) (Function.update t M j A) =
      transition Q (len M) (t (parentCluster H M)) j *
        ∏ A ∈ (D.erase M).erase univ, transition Q (len A) (t (parentCluster H A)) (t A) := by
    rw [← mul_prod_erase (D.erase univ) _ (mem_erase.2 ⟨hMu, hMD⟩), Function.update_self,
      Function.update_of_ne hPM, erase_right_comm]
    congr 1
    refine prod_congr rfl fun A hA => ?_
    rw [Function.update_of_ne (hpar A hA),
      Function.update_of_ne (mem_erase.1 (mem_of_mem_erase hA)).1]
  unfold siteLaw_weight
  rw [hE, hT, Function.update_of_ne (Ne.symm hMu)]
  ring

/-- The summand on `D.erase M` with the evidence of `siteLaw_absorb`: the evidence at the parent
of `M` carries the message of `M`. -/
theorem siteLaw_weight_absorb (hPD : parentCluster H M ∈ D)
    (hPM : parentCluster H M ≠ M) (len : Finset X → ℝ) (π : α → ℝ) (Q : Matrix α α ℝ)
    (E : Finset X → α → ℝ) (t : Finset X → α) :
    siteLaw_weight H (D.erase M) len π Q (siteLaw_absorb H len Q E M) t =
      siteLaw_weight H (D.erase M) len π Q E t *
        ∑ j, E M j * transition Q (len M) (t (parentCluster H M)) j := by
  set P := parentCluster H M
  have hP : P ∈ D.erase M := mem_erase.2 ⟨hPM, hPD⟩
  unfold siteLaw_weight siteLaw_absorb
  rw [← mul_prod_erase _ _ hP, ← mul_prod_erase (D.erase M) _ hP, Function.update_self]
  have : ∏ A ∈ (D.erase M).erase P, Function.update E P
      (fun i => E P i * ∑ j, transition Q (len M) i j * E M j) A (t A) =
      ∏ A ∈ (D.erase M).erase P, E A (t A) :=
    prod_congr rfl fun A hA => by rw [Function.update_of_ne (mem_erase.1 hA).1]
  rw [this]
  simp only [mul_comm (E M _)]
  ring

/-- **Summing out a leaf.** If the cluster `M ≠ univ` of the upward-closed family `D` has no
child in `D`, summing out its state multiplies the evidence at its parent by
`∑ j, transition Q (len M) i j * E M j`. -/
theorem siteLaw_sum_erase [Inhabited α] (hH : IsHierarchy H) (hDH : D ⊆ H)
    (hclosed : ∀ A ∈ D, A ≠ univ → parentCluster H A ∈ D) (hMD : M ∈ D) (hMu : M ≠ univ)
    (hmin : ∀ B ∈ D, ¬ B ⊂ M) (len : Finset X → ℝ) (π : α → ℝ) (Q : Matrix α α ℝ)
    (E : Finset X → α → ℝ) :
    siteLaw_sum H D len π Q E = siteLaw_sum H (D.erase M) len π Q (siteLaw_absorb H len Q E M) := by
  have hPM : parentCluster H M ≠ M := (hH.ssubset_parentCluster (hDH hMD) hMu).ne'
  unfold siteLaw_sum
  rw [siteLaw_sum_split hMD]
  refine sum_congr rfl fun s _ => ?_
  simp_rw [siteLaw_ext_extend hMD, siteLaw_weight_update hH hDH hMD hMu hmin]
  rw [← mul_sum, siteLaw_weight_absorb (hclosed M hMD hMu) hPM]

/-- Summing out a leaf `M` of the family does not change the conditional likelihoods of the
other clusters. -/
theorem siteLaw_cond_absorb (hH : IsHierarchy H) (hDH : D ⊆ H) (hMD : M ∈ D) (hMu : M ≠ univ)
    (hmin : ∀ B ∈ D, ¬ B ⊂ M) (len : Finset X → ℝ) (Q : Matrix α α ℝ)
    (E : Finset X → α → ℝ) (A : Finset X) (hA : A ∈ H) (hAM : A ≠ M) (i : α) :
    siteLaw_cond H (D.erase M) len Q (siteLaw_absorb H len Q E M) A i =
      siteLaw_cond H D len Q E A i := by
  have hMH : M ∈ H := hDH hMD
  induction A using Finset.strongInduction generalizing i with
  | H A ih =>
  set P := parentCluster H M
  have hchild : ∀ A' B, B ∈ childClusters H A' → B ⊂ A' :=
    fun _ _ hB => (mem_childClusters.1 hB).2.1
  rw [siteLaw_cond_eq, siteLaw_cond_eq]
  by_cases hAP : A = P
  · have hMch : M ∈ (childClusters H A).filter (· ∈ D) :=
      mem_filter.2 ⟨hAP ▸ hH.mem_childClusters_parentCluster hMH hMu, hMD⟩
    have hfilt : (childClusters H A).filter (· ∈ D.erase M) =
        ((childClusters H A).filter (· ∈ D)).erase M := by
      ext B
      simp only [mem_filter, mem_erase]
      tauto
    have hcondM : ∀ j, siteLaw_cond H D len Q E M j = E M j := by
      intro j
      rw [siteLaw_cond_eq]
      have : (childClusters H M).filter (· ∈ D) = ∅ :=
        filter_eq_empty_iff.2 fun B hB hBD => hmin B hBD (hchild _ B hB)
      rw [this, prod_empty, mul_one]
    rw [hfilt, ← mul_prod_erase _ _ hMch]
    simp only [hcondM]
    rw [show siteLaw_absorb H len Q E M A i = E A i * ∑ j, transition Q (len M) i j * E M j by
      rw [siteLaw_absorb, hAP, Function.update_self], mul_assoc]
    congr 2
    refine prod_congr rfl fun B hB => ?_
    obtain ⟨hBM, hB'⟩ := mem_erase.1 hB
    have hBch := (mem_filter.1 hB').1
    refine sum_congr rfl fun j _ => ?_
    rw [ih B (hchild _ _ hBch) (mem_childClusters.1 hBch).1 hBM]
  · have hMch : M ∉ childClusters H A := fun h =>
      hAP (hH.parentCluster_eq_of_mem_childClusters hA h).symm
    have hfilt : (childClusters H A).filter (· ∈ D.erase M) =
        (childClusters H A).filter (· ∈ D) := by
      ext B
      simp only [mem_filter, mem_erase]
      constructor
      · rintro ⟨h1, -, h2⟩
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun h => hMch (h ▸ h1), h2⟩
    have habs : siteLaw_absorb H len Q E M A = E A := Function.update_of_ne hAP _ _
    rw [hfilt, habs]
    congr 1
    refine prod_congr rfl fun B hB => ?_
    have hBch := (mem_filter.1 hB).1
    have hBM : B ≠ M := fun h => hMch (h ▸ hBch)
    refine sum_congr rfl fun j _ => ?_
    rw [ih B (hchild _ _ hBch) (mem_childClusters.1 hBch).1 hBM]

/-- **Pruning**, on an upward-closed family `D ⊆ H`: the law is `∑ i, π i` times the conditional
likelihood at the root. By induction on `D`: summing out a cluster of `D` of least size
(`siteLaw_sum_erase`) leaves the conditional likelihood at the root unchanged
(`siteLaw_cond_absorb`). -/
theorem siteLaw_sum_eq_cond_of_closed [Inhabited α] (hH : IsHierarchy H) (len : Finset X → ℝ)
    (π : α → ℝ) (Q : Matrix α α ℝ) (D : Finset (Finset X)) (hDH : D ⊆ H) (hu : univ ∈ D)
    (hclosed : ∀ A ∈ D, A ≠ univ → parentCluster H A ∈ D) (E : Finset X → α → ℝ) :
    siteLaw_sum H D len π Q E = ∑ i, π i * siteLaw_cond H D len Q E univ i := by
  induction D using Finset.strongInduction generalizing E with
  | H D ih =>
  by_cases hD : ∃ M ∈ D, M ≠ univ
  · obtain ⟨M, hM, hMmin⟩ := (D.erase univ).exists_min_image card
      (by obtain ⟨M, hM, hMu⟩ := hD; exact ⟨M, mem_erase.2 ⟨hMu, hM⟩⟩)
    obtain ⟨hMu, hMD⟩ := mem_erase.1 hM
    have hmin : ∀ B ∈ D, ¬ B ⊂ M := by
      intro B hB hBM
      have hBu : B ≠ univ := by
        rintro rfl
        exact hMu (eq_univ_of_forall fun x => hBM.subset (mem_univ x))
      exact absurd (hMmin B (mem_erase.2 ⟨hBu, hB⟩)) (not_le.2 (card_lt_card hBM))
    have hclosed' : ∀ A ∈ D.erase M, A ≠ univ → parentCluster H A ∈ D.erase M := by
      intro A hA hAu
      have hAD := mem_of_mem_erase hA
      refine mem_erase.2 ⟨fun h => hmin A hAD ?_, hclosed A hAD hAu⟩
      exact h ▸ hH.ssubset_parentCluster (hDH hAD) hAu
    rw [siteLaw_sum_erase hH hDH hclosed hMD hMu hmin,
      ih (D.erase M) (erase_ssubset hMD) ((erase_subset _ _).trans hDH)
        (mem_erase.2 ⟨Ne.symm hMu, hu⟩) hclosed']
    refine sum_congr rfl fun i _ => ?_
    rw [siteLaw_cond_absorb hH hDH hMD hMu hmin len Q E univ hH.1 (Ne.symm hMu)]
  · simp only [not_exists, not_and, not_not] at hD
    have hD1 : D = {univ} := eq_singleton_iff_unique_mem.2 ⟨hu, hD⟩
    subst hD1
    have hcond : ∀ i, siteLaw_cond H {univ} len Q E univ i = E univ i := by
      intro i
      rw [siteLaw_cond_eq]
      have : (childClusters H univ).filter (· ∈ ({univ} : Finset (Finset X))) = ∅ :=
        filter_eq_empty_iff.2 fun B hB hBu =>
          (mem_childClusters.1 hB).2.1.ne (mem_singleton.1 hBu)
      rw [this, prod_empty, mul_one]
    simp only [hcond]
    unfold siteLaw_sum siteLaw_weight
    rw [siteLaw_sum_split (mem_singleton_self univ)]
    simp [siteLaw_ext, siteLaw_extend]

end Elimination

/-! ### Pruning on a hierarchy -/

section Hierarchy

variable {H : Finset (Finset X)}

/-- **Pruning.** The law with evidence `E` on a hierarchy `H` is `∑ i, π i` times the conditional
likelihood at the root. -/
theorem siteLaw_sum_eq_cond [Inhabited α] (hH : IsHierarchy H) (len : Finset X → ℝ)
    (π : α → ℝ) (Q : Matrix α α ℝ) (E : Finset X → α → ℝ) :
    siteLaw_sum H H len π Q E = ∑ i, π i * siteLaw_cond H H len Q E univ i :=
  siteLaw_sum_eq_cond_of_closed hH len π Q H subset_rfl hH.1
    (fun _ hA hAu => hH.parentCluster_mem hA hAu) E

/-- The pruning recursion on a hierarchy: the product runs over all the children. -/
theorem siteLaw_cond_eq_self (H : Finset (Finset X)) (len : Finset X → ℝ) (Q : Matrix α α ℝ)
    (E : Finset X → α → ℝ) (A : Finset X) (i : α) :
    siteLaw_cond H H len Q E A i = E A i * ∏ B ∈ childClusters H A,
      ∑ j, transition Q (len B) i j * siteLaw_cond H H len Q E B j := by
  rw [siteLaw_cond_eq, filter_true_of_mem fun B hB => childClusters_subset H A hB]

/-- The evidence of a site pattern: `e a` at the leaf `{a}`, and `1` at the other clusters. -/
def siteLaw_leafEv (e : X → α → ℝ) (A : Finset X) (i : α) : ℝ :=
  ∏ a ∈ univ.filter (fun a => {a} = A), e a i

omit [Fintype α] [DecidableEq α] in
/-- The evidence of a site pattern at a leaf. -/
theorem siteLaw_leafEv_singleton (e : X → α → ℝ) (a : X) (i : α) :
    siteLaw_leafEv e {a} i = e a i := by
  have : univ.filter (fun b => ({b} : Finset X) = {a}) = {a} := by
    ext b
    simp
  rw [siteLaw_leafEv, this, prod_singleton]

omit [Fintype α] [DecidableEq α] in
/-- A site pattern carries no evidence at a cluster that is not a leaf. -/
theorem siteLaw_leafEv_of_ne (e : X → α → ℝ) {A : Finset X} (hA : ∀ a, {a} ≠ A) (i : α) :
    siteLaw_leafEv e A i = 1 := by
  rw [siteLaw_leafEv, filter_false_of_mem fun a _ => hA a, prod_empty]

omit [Fintype α] [DecidableEq α] in
/-- On a family containing every leaf, the product of the evidence of a site pattern is the
product over the leaves. -/
theorem siteLaw_prod_leafEv (hH : ∀ a : X, {a} ∈ H) (e : X → α → ℝ) (t : Finset X → α) :
    ∏ A ∈ H, siteLaw_leafEv e A (t A) = ∏ a, e a (t {a}) := by
  simp_rw [siteLaw_leafEv, prod_filter]
  rw [prod_comm]
  refine prod_congr rfl fun a _ => ?_
  rw [prod_ite_eq]
  simp [hH a]

/-- The summand of the law with the evidence of a site pattern on a family containing every
leaf. -/
theorem siteLaw_weight_leafEv (hH : ∀ a : X, {a} ∈ H) (len : Finset X → ℝ) (π : α → ℝ)
    (Q : Matrix α α ℝ) (e : X → α → ℝ) (t : Finset X → α) :
    siteLaw_weight H H len π Q (siteLaw_leafEv e) t = π (t univ) * (∏ a, e a (t {a})) *
      ∏ A ∈ H.erase univ, transition Q (len A) (t (parentCluster H A)) (t A) := by
  rw [siteLaw_weight, siteLaw_prod_leafEv hH]

/-- The conditional likelihood at a leaf is its evidence. -/
theorem siteLaw_cond_leaf (hH : IsHierarchy H) (len : Finset X → ℝ) (Q : Matrix α α ℝ)
    (e : X → α → ℝ) (a : X) (i : α) :
    siteLaw_cond H H len Q (siteLaw_leafEv e) {a} i = e a i := by
  rw [siteLaw_cond_eq_self, hH.childClusters_singleton, prod_empty, mul_one,
    siteLaw_leafEv_singleton]

/-- The conditional likelihood at a cluster that is not a leaf is the product of the messages of
its children. -/
theorem siteLaw_cond_node (len : Finset X → ℝ) (Q : Matrix α α ℝ) (e : X → α → ℝ)
    {A : Finset X} (hA : ∀ a, {a} ≠ A) (i : α) :
    siteLaw_cond H H len Q (siteLaw_leafEv e) A i = ∏ B ∈ childClusters H A,
      ∑ j, transition Q (len B) i j * siteLaw_cond H H len Q (siteLaw_leafEv e) B j := by
  rw [siteLaw_cond_eq_self, siteLaw_leafEv_of_ne e hA, one_mul]

end Hierarchy

/-- Two consecutive branches carry a message as one branch of the summed length
(Chapman–Kolmogorov). -/
theorem siteLaw_msg_comp (Q : Matrix α α ℝ) (s t : ℝ) (f : α → ℝ) (i : α) :
    ∑ j, transition Q s i j * ∑ k, transition Q t j k * f k =
      ∑ k, transition Q (s + t) i k * f k := by
  simp_rw [siteLaw_transition_add, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
  ring

/-- A branch of length zero carries a message unchanged. -/
theorem siteLaw_msg_zero (Q : Matrix α α ℝ) (f : α → ℝ) (i : α) :
    ∑ j, transition Q 0 i j * f j = f i := by
  simp [siteLaw_transition_zero, Matrix.one_apply]


/-! ### Summing out the leaves outside a set -/

section Restrict

variable {H : Finset (Finset X)} {S : Finset X}

/-- The evidence that the leaves of `S` have the states `y`, with no evidence at the other
leaves. -/
def siteLaw_restrictEv (S : Finset X) (y : S → α) : X → α → ℝ :=
  fun a i => if h : a ∈ S then (if i = y ⟨a, h⟩ then 1 else 0) else 1

/-- The length of the chain of edges below `A` down to the smallest cluster with the same trace
on `S` as `A`: the sum of the lengths of the edges above the clusters strictly inside `A` with the
same trace. -/
def siteLaw_chainLen (H : Finset (Finset X)) (len : Finset X → ℝ) (S A : Finset X) : ℝ :=
  ∑ B ∈ H with B ⊂ A ∧ B.subtype (· ∈ S) = A.subtype (· ∈ S), len B

/-- A subtree with no leaf in `S` carries no evidence: its conditional likelihood is `1`, since
the rows of the transition matrices sum to one. -/
theorem siteLaw_cond_disjoint (len : Finset X → ℝ) {Q : Matrix α α ℝ}
    (hQ : IsRateMatrix Q) (y : S → α) (A : Finset X) (hA : A ∈ H) (hAS : Disjoint A S)
    (i : α) : siteLaw_cond H H len Q (siteLaw_leafEv (siteLaw_restrictEv S y)) A i = 1 := by
  induction A using Finset.strongInduction generalizing i with
  | H A ih =>
  rw [siteLaw_cond_eq_self]
  have hE : siteLaw_leafEv (siteLaw_restrictEv S y) A i = 1 := by
    rw [siteLaw_leafEv]
    refine prod_eq_one fun a ha => ?_
    have haA : a ∈ A := by
      rw [← (mem_filter.1 ha).2]
      exact mem_singleton_self a
    simp [siteLaw_restrictEv, disjoint_left.1 hAS haA]
  rw [hE, one_mul]
  refine prod_eq_one fun B hB => ?_
  obtain ⟨hBH, hBA, -⟩ := mem_childClusters.1 hB
  simp_rw [ih B hBA hBH (disjoint_of_subset_left hBA.subset hAS), mul_one]
  exact siteLaw_sum_transition hQ _ _

/-- **Marginalization, below a cluster.** For a cluster `A` that meets `S`, the conditional
likelihood of the evidence `y` on `S` below `A` is the conditional likelihood below the trace of
`A` in the induced tree on `S` (with the lengths `len'`, the sums of the lengths of the edges above
the clusters with a given trace), carried along the chain of edges from `A` down to the smallest
cluster with the same trace. By induction on `A`: the children of `A` that miss `S` carry no
evidence; if one child `B` meets `S`, `A` has the trace of `B` and its chain is the edge above `B`
followed by the chain of `B` (Chapman–Kolmogorov); if several do, `A` is the smallest cluster with
its trace, and the children of its trace are the traces of these children. -/
theorem siteLaw_cond_restrict (hH : IsHierarchy H) (hS : S.Nonempty) (len : Finset X → ℝ)
    (len' : Finset S → ℝ)
    (hlen' : ∀ C, len' C = ∑ A ∈ H with A ≠ univ ∧ A.subtype (· ∈ S) = C, len A)
    {Q : Matrix α α ℝ} (hQ : IsRateMatrix Q) (y : S → α) (A : Finset X) (hA : A ∈ H)
    (hAS : (A ∩ S).Nonempty) (i : α) :
    siteLaw_cond H H len Q (siteLaw_leafEv (siteLaw_restrictEv S y)) A i =
      ∑ j, transition Q (siteLaw_chainLen H len S A) i j *
        siteLaw_cond (restrictClusters S H) (restrictClusters S H) len' Q
          (siteLaw_leafEv fun a j => if j = y a then 1 else 0) (A.subtype (· ∈ S)) j := by
  have hH' := hH.restrict S hS
  set e := siteLaw_restrictEv S y
  set e' : S → α → ℝ := fun a j => if j = y a then 1 else 0
  induction A using Finset.strongInduction generalizing i with
  | H A ih =>
  by_cases hA1 : ∃ a, {a} = A
  · obtain ⟨a, rfl⟩ := hA1
    have haS : a ∈ S := by
      obtain ⟨b, hb⟩ := hAS
      rw [mem_inter, mem_singleton] at hb
      exact hb.1 ▸ hb.2
    have htr : ({a} : Finset X).subtype (· ∈ S) = {⟨a, haS⟩} := by
      ext ⟨b, hb⟩
      simp
    have hd : siteLaw_chainLen H len S {a} = 0 := by
      refine sum_eq_zero fun B hB => absurd ?_ (hH.2.2.1 B (mem_filter.1 hB).1).ne_empty
      exact ssubset_singleton_iff.1 (mem_filter.1 hB).2.1
    rw [hd, siteLaw_msg_zero, htr, siteLaw_cond_leaf hH, siteLaw_cond_leaf hH']
    simp [e, e', siteLaw_restrictEv, haS]
  have hA2 : 2 ≤ #A := by
    have h1 : #A ≠ 1 := fun h => by
      obtain ⟨a, ha⟩ := card_eq_one.1 h
      exact hA1 ⟨a, ha.symm⟩
    have h0 : 0 < #A := card_pos.2 (hH.2.2.1 A hA)
    omega
  rw [siteLaw_cond_node len Q e (fun a h => hA1 ⟨a, h⟩)]
  set K := (childClusters H A).filter fun B => (B ∩ S).Nonempty with hK_def
  have hKch : ∀ B ∈ K, B ∈ childClusters H A := fun B hB => (mem_filter.1 hB).1
  have hKS : ∀ B ∈ K, (B ∩ S).Nonempty := fun B hB => (mem_filter.1 hB).2
  have hKH : ∀ B ∈ K, B ∈ H := fun B hB => (mem_childClusters.1 (hKch B hB)).1
  have hKA : ∀ B ∈ K, B ⊂ A := fun B hB => (mem_childClusters.1 (hKch B hB)).2.1
  -- every leaf of `A` in `S` lies in a child in `K`
  have hcover : ∀ x ∈ A, x ∈ S → ∃ B ∈ K, x ∈ B := by
    intro x hx hxS
    obtain ⟨B, hB, hxB⟩ := hH.exists_mem_childClusters hA2 hx
    exact ⟨B, mem_filter.2 ⟨hB, x, mem_inter.2 ⟨hxB, hxS⟩⟩, hxB⟩
  have hdisjK : ∀ B₁ ∈ K, ∀ B₂ ∈ K, B₁ ≠ B₂ → Disjoint B₁ B₂ := fun B₁ h₁ B₂ h₂ hne =>
    hH.disjoint_of_mem_childClusters (hKch B₁ h₁) (hKch B₂ h₂) hne
  have hprodK : ∏ B ∈ childClusters H A,
      ∑ j, transition Q (len B) i j * siteLaw_cond H H len Q (siteLaw_leafEv e) B j =
      ∏ B ∈ K, ∑ k, transition Q (len B + siteLaw_chainLen H len S B) i k *
        siteLaw_cond (restrictClusters S H) (restrictClusters S H) len' Q (siteLaw_leafEv e')
          (B.subtype (· ∈ S)) k := by
    rw [← prod_subset (filter_subset (fun B => (B ∩ S).Nonempty) (childClusters H A))]
    · refine prod_congr rfl fun B hB => ?_
      simp_rw [ih B (hKA B hB) (hKH B hB) (hKS B hB)]
      exact siteLaw_msg_comp Q _ _ _ i
    · intro B hB hBK
      have hBS : Disjoint B S := by
        rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
        exact fun h => hBK (mem_filter.2 ⟨hB, h⟩)
      have h1 : ∀ j, siteLaw_cond H H len Q (siteLaw_leafEv e) B j = 1 :=
        siteLaw_cond_disjoint len hQ y B (mem_childClusters.1 hB).1 hBS
      simp only [h1, mul_one]
      exact siteLaw_sum_transition hQ _ _
  rw [hprodK]
  obtain ⟨x₀, hx₀⟩ := hAS
  obtain ⟨B₀, hB₀K, -⟩ := hcover x₀ (mem_inter.1 hx₀).1 (mem_inter.1 hx₀).2
  rcases Nat.lt_or_ge 1 #K with hK2 | hK1
  · -- several children meet `S`: `A` is the smallest cluster with its trace
    have hother : ∀ B', ∃ B ∈ K, B ≠ B' := fun B' => exists_mem_ne hK2 B'
    have hpt : ∀ B ∈ K, ∃ b ∈ B, b ∈ S := fun B hB => by
      obtain ⟨b, hb⟩ := hKS B hB
      exact ⟨b, (mem_inter.1 hb).1, (mem_inter.1 hb).2⟩
    have hne_univ : ∀ C, C ⊂ A → C ≠ univ := fun C h hC =>
      not_subset_of_ssubset (hC ▸ h) (subset_univ A)
    have hchain : siteLaw_chainLen H len S A = 0 := by
      refine sum_eq_zero fun C hC => ?_
      obtain ⟨hC, hCA, htrC⟩ := mem_filter.1 hC
      exfalso
      obtain ⟨B₁, hB₁, hCB₁⟩ := hH.exists_mem_childClusters_superset hC hCA
      obtain ⟨B₂, hB₂K, hne⟩ := hother B₁
      obtain ⟨b, hbB, hbS⟩ := hpt B₂ hB₂K
      have hbA : (⟨b, hbS⟩ : S) ∈ A.subtype (· ∈ S) :=
        mem_subtype.2 ((hKA B₂ hB₂K).subset hbB)
      rw [← htrC, mem_subtype] at hbA
      exact disjoint_left.1 (hH.disjoint_of_mem_childClusters (hKch B₂ hB₂K) hB₁ hne) hbB
        (hCB₁ hbA)
    have hinj : Set.InjOn (fun B : Finset X => B.subtype (· ∈ S)) K := by
      intro B₁ h₁ B₂ h₂ heq
      by_contra hne
      obtain ⟨b, hbB, hbS⟩ := hpt B₁ h₁
      have hb : (⟨b, hbS⟩ : S) ∈ B₂.subtype (· ∈ S) := by
        have : (⟨b, hbS⟩ : S) ∈ B₁.subtype (· ∈ S) := mem_subtype.2 hbB
        have heq' : B₁.subtype (· ∈ S) = B₂.subtype (· ∈ S) := heq
        rwa [heq'] at this
      exact disjoint_left.1 (hdisjK B₁ h₁ B₂ h₂ hne) hbB (mem_subtype.1 hb)
    have hlenK : ∀ B ∈ K, len' (B.subtype (· ∈ S)) = len B + siteLaw_chainLen H len S B := by
      intro B hB
      rw [hlen', siteLaw_chainLen,
        ← sum_insert (s := H.filter fun C => C ⊂ B ∧ C.subtype (· ∈ S) = B.subtype (· ∈ S))
          (fun h => (mem_filter.1 h).2.1.ne rfl)]
      refine sum_congr ?_ fun _ _ => rfl
      ext C
      simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨hC, -, htrC⟩
        obtain ⟨b, hbB, hbS⟩ := hpt B hB
        have hbC : b ∈ C := by
          have : (⟨b, hbS⟩ : S) ∈ C.subtype (· ∈ S) := by
            rw [htrC]
            exact mem_subtype.2 hbB
          exact mem_subtype.1 this
        rcases hH.subset_or_subset_of_mem hC (hKH B hB) hbC hbB with h | h
        · rcases h.eq_or_ssubset with h' | h'
          · exact Or.inl h'
          · exact Or.inr ⟨hC, h', htrC⟩
        · rcases h.eq_or_ssubset with h' | h'
          · exact Or.inl h'.symm
          · exfalso
            have hAC : A ⊆ C := by
              rw [← hH.parentCluster_eq_of_mem_childClusters hA (hKch B hB)]
              exact parentCluster_subset hC h'
            obtain ⟨B₂, hB₂K, hne⟩ := hother B
            obtain ⟨b₂, hb₂B, hb₂S⟩ := hpt B₂ hB₂K
            have : (⟨b₂, hb₂S⟩ : S) ∈ C.subtype (· ∈ S) :=
              mem_subtype.2 (hAC ((hKA B₂ hB₂K).subset hb₂B))
            rw [htrC, mem_subtype] at this
            exact disjoint_left.1 (hdisjK B₂ hB₂K B hB hne) hb₂B this
      · rintro (rfl | ⟨hC, hCB, htrC⟩)
        · exact ⟨hKH C hB, hne_univ C (hKA C hB), rfl⟩
        · exact ⟨hC, hne_univ C (hCB.trans (hKA B hB)), htrC⟩
    have hch' : childClusters (restrictClusters S H) (A.subtype (· ∈ S)) =
        K.image fun B => B.subtype (· ∈ S) := by
      refine hH'.childClusters_eq ?_ ?_ ?_ ?_ ?_
      · intro C hC
        obtain ⟨B, hB, rfl⟩ := mem_image.1 hC
        exact subtype_mem_restrictClusters (hKH B hB) (hKS B hB)
      · intro C₁ hC₁ C₂ hC₂ hne
        obtain ⟨B₁, hB₁, rfl⟩ := mem_image.1 (mem_coe.1 hC₁)
        obtain ⟨B₂, hB₂, rfl⟩ := mem_image.1 (mem_coe.1 hC₂)
        have hB : B₁ ≠ B₂ := fun h => hne (h ▸ rfl)
        simp only [Function.onFun, id]
        exact disjoint_left.2 fun x hx₁ hx₂ =>
          disjoint_left.1 (hdisjK B₁ hB₁ B₂ hB₂ hB) (mem_subtype.1 hx₁) (mem_subtype.1 hx₂)
      · rw [sup_image]
        ext x
        rw [mem_sup]
        constructor
        · rintro ⟨B, hB, hx⟩
          exact mem_subtype.2 ((hKA B hB).subset (mem_subtype.1 hx))
        · intro hx
          obtain ⟨B, hB, hxB⟩ := hcover x.1 (mem_subtype.1 hx) x.2
          exact ⟨B, hB, mem_subtype.2 hxB⟩
      · rw [card_image_of_injOn hinj]
        exact hK2
      · intro E hE hEA
        obtain ⟨C, hC, hCS, rfl⟩ := mem_restrictClusters.1 hE
        obtain ⟨c, hc⟩ := hCS
        have hcC := (mem_inter.1 hc).1
        have hcS := (mem_inter.1 hc).2
        have hcA : c ∈ A := by
          have : (⟨c, hcS⟩ : S) ∈ C.subtype (· ∈ S) := mem_subtype.2 hcC
          exact mem_subtype.1 (hEA.subset this)
        rcases hH.subset_or_subset_of_mem hC hA hcC hcA with h | h
        · have hCA : C ⊂ A := by
            refine h.ssubset_of_ne ?_
            rintro rfl
            exact hEA.ne rfl
          obtain ⟨B, hB, hCB⟩ := hH.exists_mem_childClusters_superset hC hCA
          have hBK : B ∈ K := mem_filter.2 ⟨hB, c, mem_inter.2 ⟨hCB hcC, hcS⟩⟩
          exact ⟨_, mem_image_of_mem _ hBK, subtype_mono hCB⟩
        · exact absurd (subtype_mono h) (not_subset_of_ssubset hEA)
    have hnotleaf : ∀ a : S, {a} ≠ A.subtype (· ∈ S) := by
      intro a ha
      obtain ⟨B₂, hB₂, hne⟩ := hother B₀
      obtain ⟨b₁, hb₁B, hb₁S⟩ := hpt B₀ hB₀K
      obtain ⟨b₂, hb₂B, hb₂S⟩ := hpt B₂ hB₂
      have h₁ : (⟨b₁, hb₁S⟩ : S) ∈ A.subtype (· ∈ S) :=
        mem_subtype.2 ((hKA B₀ hB₀K).subset hb₁B)
      have h₂ : (⟨b₂, hb₂S⟩ : S) ∈ A.subtype (· ∈ S) :=
        mem_subtype.2 ((hKA B₂ hB₂).subset hb₂B)
      rw [← ha, mem_singleton] at h₁ h₂
      have h₁₂ : b₁ = b₂ := congrArg Subtype.val (h₁.trans h₂.symm)
      rw [← h₁₂] at hb₂B
      exact disjoint_left.1 (hdisjK B₀ hB₀K B₂ hB₂ hne.symm) hb₁B hb₂B
    rw [hchain, siteLaw_msg_zero,
      siteLaw_cond_node (H := restrictClusters S H) len' Q e' hnotleaf, hch', prod_image hinj]
    refine prod_congr rfl fun B hB => ?_
    rw [hlenK B hB]
  · -- a single child meets `S`
    obtain ⟨B, hKB⟩ := card_eq_one.1 (le_antisymm hK1 (card_pos.2 ⟨B₀, hB₀K⟩))
    have hBK : B ∈ K := by
      rw [hKB]
      exact mem_singleton_self B
    have hall : ∀ x ∈ A, x ∈ S → x ∈ B := by
      intro x hx hxS
      obtain ⟨B', hB', hxB'⟩ := hcover x hx hxS
      rw [hKB, mem_singleton] at hB'
      exact hB' ▸ hxB'
    have htr : A.subtype (· ∈ S) = B.subtype (· ∈ S) := by
      ext ⟨x, hx⟩
      simp only [mem_subtype]
      exact ⟨fun h => hall x h hx, fun h => (hKA B hBK).subset h⟩
    have hchain : siteLaw_chainLen H len S A = len B + siteLaw_chainLen H len S B := by
      unfold siteLaw_chainLen
      rw [← sum_insert (s := H.filter fun C => C ⊂ B ∧ C.subtype (· ∈ S) = B.subtype (· ∈ S))
        (fun h => (mem_filter.1 h).2.1.ne rfl)]
      refine sum_congr ?_ fun _ _ => rfl
      ext C
      simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨hC, hCA, htrC⟩
        obtain ⟨B', hB', hCB'⟩ := hH.exists_mem_childClusters_superset hC hCA
        obtain ⟨c, hc⟩ : (C.subtype (· ∈ S)).Nonempty := by
          rw [htrC, htr]
          exact subtype_nonempty_iff.2 (hKS B hBK)
        have hcC : c.1 ∈ C := mem_subtype.1 hc
        have hB'K : B' ∈ K := mem_filter.2 ⟨hB', c.1, mem_inter.2 ⟨hCB' hcC, c.2⟩⟩
        rw [hKB, mem_singleton] at hB'K
        subst hB'K
        rcases hCB'.eq_or_ssubset with h | h
        · exact Or.inl h
        · exact Or.inr ⟨hC, h, htrC.trans htr⟩
      · rintro (rfl | ⟨hC, hCB, htrC⟩)
        · exact ⟨hKH C hBK, hKA C hBK, htr.symm⟩
        · exact ⟨hC, hCB.trans (hKA B hBK), htrC.trans htr.symm⟩
    rw [hKB, prod_singleton, htr, hchain]

end Restrict

end Phylogenetics
