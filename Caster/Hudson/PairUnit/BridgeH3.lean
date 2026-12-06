module

public import Caster.Hudson.PairUnit.Bridge

/-!
# CASTER-pair under the Hudson coalescent: premise 3 for a pair of sites

For a genome of pairs of sites (`supp:hudson`), the two sites of a pair sharing their substitution
process, premise 3 holds for a pair with a margin that does not depend on the recombination rate
between its two sites, and CASTER-pair is consistent:

* `treePatternProb_two`, `sum_differ_two`, `sum_treePatternProb_differ`: on a tree, two leaves fall
  in different classes of a lumpable model (LM1, LM2, LM3) with probability
  `2 π_R π_Y (1 - e^{-λ d})`, `d` the length of the path between them (eq. S37-S38);
  `profileDist_eq_pathLength`: `d` is the SU distance `profileDist` of the genealogy.
* `premise3_hudson_ae`: `premise3_hudson` with its hypotheses on the pattern laws of the two sites
  almost surely.
* `ae_genealogy_patternProb`: the pattern law on the genealogy of a site satisfies them almost
  surely, the genealogy having the law of the gene tree of the multispecies coalescent
  (`hudson_marginal`), which is almost surely a binary tree with nonnegative SU lengths.
* `gap_ge`, `gap_scheme`: for one draw of the parameters, the expected weight of the true quartet
  tree exceeds that of an alternative by at least the margin `schemeMargin` of the scheme, the
  least of the margins of the lumpings of LM1, LM2 and LM3 with the total rates read off the rate
  matrix; it is positive (`schemeMargin_pos`) and measurable in the draw
  (`measurable_schemeMargin`).
* `premise3_pairLaw` (`h3` of `caster_pair_consistent_hudson_pairLaw`): premise 3 for the law
  `pairLaw σ R` of the genealogies of a pair, with the margin `∫ min (schemeMargin) 1 dν`, the same
  for every `R ≥ 0`.
* `caster_pair_consistent_hudson_full`: CASTER-pair is consistent under the coalescent with
  recombination, for pairs of sites that share their substitution process.
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory Filter Topology Phylogenetics Wastral
open Caster.Hudson.PairUnit

namespace Caster.Hudson

/-! ### The law of a site at two leaves -/

section TwoLeaves

variable {α : Type*} [Fintype α] [DecidableEq α] {W : Type*} [Fintype W] [DecidableEq W]

/-- A hierarchy on two taxa has the two leaves and the root as its clusters. -/
theorem eq_of_mem_hierarchy_two {H : Finset (Finset W)} (hH : IsHierarchy H) {a b : W}
    (hab : a ≠ b) (hW : ∀ w, w = a ∨ w = b) {C : Finset W} (hC : C ∈ H) :
    C = univ ∨ C = {a} ∨ C = {b} := by
  obtain ⟨z, hz⟩ := hH.2.2.1 C hC
  by_cases ha : a ∈ C <;> by_cases hb : b ∈ C
  · left
    ext w
    rcases hW w with rfl | rfl <;> simp [ha, hb]
  · right; left
    ext w
    rcases hW w with rfl | rfl <;> simp [ha, hb, Ne.symm hab]
  · right; right
    ext w
    rcases hW w with rfl | rfl <;> simp [ha, hb, hab]
  · exfalso
    rcases hW z with rfl | rfl
    · exact ha hz
    · exact hb hz

/-- **The law of a site at the two leaves of a tree**: the state at the root is drawn from `π`, and
the two pendant edges transform it independently. -/
theorem treePatternProb_two {H : Finset (Finset W)} (hH : IsHierarchy H) {a b : W} (hab : a ≠ b)
    (hW : ∀ w, w = a ∨ w = b) (len : Finset W → ℝ) (π : α → ℝ) (Q : Matrix α α ℝ)
    (y : W → α) :
    treePatternProb H len π Q y =
      ∑ r, π r * transition Q (len {a}) r (y a) * transition Q (len {b}) r (y b) := by
  have hmem := fun C (hC : C ∈ H) => eq_of_mem_hierarchy_two hH hab hW hC
  have hua : ({a} : Finset W) ≠ univ := fun h =>
    hab (mem_singleton.1 (h ▸ mem_univ b)).symm
  have hub : ({b} : Finset W) ≠ univ := fun h =>
    hab (mem_singleton.1 (h ▸ mem_univ a))
  have hab' : ({a} : Finset W) ≠ {b} := fun h => hab (singleton_inj.1 h)
  have hpar : ∀ c, c = a ∨ c = b → parentCluster H {c} = univ := by
    intro c hc
    have hcu : ({c} : Finset W) ≠ univ := by rcases hc with rfl | rfl <;> assumption
    have hP := hH.parentCluster_mem (hH.2.1 c) hcu
    have hss := hH.ssubset_parentCluster (hH.2.1 c) hcu
    rcases hmem _ hP with h | h | h
    · exact h
    · rw [h] at hss
      have := card_lt_card hss
      rcases hc with rfl | rfl
      · exact absurd this (lt_irrefl _)
      · simp at this
    · rw [h] at hss
      have := card_lt_card hss
      rcases hc with rfl | rfl
      · simp at this
      · exact absurd this (lt_irrefl _)
  set u : H := ⟨univ, hH.1⟩
  set A' : H := ⟨{a}, hH.2.1 a⟩
  set B' : H := ⟨{b}, hH.2.1 b⟩
  have huA : u ≠ A' := fun h => hua (congrArg Subtype.val h).symm
  have huB : u ≠ B' := fun h => hub (congrArg Subtype.val h).symm
  have hAB : A' ≠ B' := fun h => hab' (congrArg Subtype.val h)
  have hcases : ∀ C : H, C = u ∨ C = A' ∨ C = B' := fun C => by
    rcases hmem C.1 C.2 with h | h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Or.inl (Subtype.ext h))
    · exact Or.inr (Or.inr (Subtype.ext h))
  have huniv : (univ : Finset H) = {u, A', B'} := by
    ext C
    simp only [mem_univ, mem_insert, mem_singleton, true_iff]
    exact hcases C
  have hprod : ∀ s : H → α, (∏ C : H, if hC : C.1 ≠ univ ∧ parentCluster H C.1 ∈ H then
      transition Q (len C.1) (s ⟨parentCluster H C.1, hC.2⟩) (s C) else 1) =
      transition Q (len {a}) (s u) (s A') * transition Q (len {b}) (s u) (s B') := by
    intro s
    have hsa : ∀ h : parentCluster H {a} ∈ H, s ⟨parentCluster H {a}, h⟩ = s u :=
      fun h => congrArg s (Subtype.ext (hpar a (Or.inl rfl)))
    have hsb : ∀ h : parentCluster H {b} ∈ H, s ⟨parentCluster H {b}, h⟩ = s u :=
      fun h => congrArg s (Subtype.ext (hpar b (Or.inr rfl)))
    rw [huniv, prod_insert (by simp [huA, huB]), prod_insert (by simp [hAB]), prod_singleton,
      dite_eq_right (fun h => h.1 rfl), dite_eq_left ⟨hua, (hpar a (Or.inl rfl)) ▸ hH.1⟩,
      dite_eq_left ⟨hub, (hpar b (Or.inr rfl)) ▸ hH.1⟩, hsa, hsb, one_mul]
  have hleaf : ∀ s : H → α, (∀ (z : W) (h : {z} ∈ H), s ⟨{z}, h⟩ = y z) ↔
      s A' = y a ∧ s B' = y b := by
    intro s
    refine ⟨fun h => ⟨h a (hH.2.1 a), h b (hH.2.1 b)⟩, fun h z hz => ?_⟩
    rcases hW z with rfl | rfl
    · exact h.1
    · exact h.2
  unfold treePatternProb
  rw [Fintype.sum_bijective (fun s : H → α => (s u, s A', s B')) ?_ _
    (fun t : α × α × α => if t.2.1 = y a ∧ t.2.2 = y b then
      π t.1 * (transition Q (len {a}) t.1 t.2.1 * transition Q (len {b}) t.1 t.2.2) else 0)
    (fun s => ?_)]
  · rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun r _ => ?_
    rw [Fintype.sum_prod_type]
    simp only [ite_and, sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, ite_true]
    ring
  · refine ⟨fun s s' h => funext fun C => ?_, fun t => ?_⟩
    · simp only [Prod.mk.injEq] at h
      rcases hcases C with rfl | rfl | rfl
      · exact h.1
      · exact h.2.1
      · exact h.2.2
    · refine ⟨fun C => if C = u then t.1 else if C = A' then t.2.1 else t.2.2, ?_⟩
      simp [huA.symm, huB.symm, hAB.symm]
  · simp only
    rw [dite_eq_left hH.1, hprod]
    by_cases h : s A' = y a ∧ s B' = y b
    · rw [ite_eq_left ((hleaf s).2 h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h ((hleaf s).1 h')), ite_eq_right h]

end TwoLeaves

/-! ### Two leaves in different classes -/

section Differ

/-- A sum over the four nucleotides, term by term. -/
theorem sum_nucleotide_four {M : Type*} [AddCommMonoid M] (f : Nucleotide → M) :
    ∑ x, f x = f .A + f .G + f .C + f .T := by
  rw [show (univ : Finset Nucleotide) = {.A, .G, .C, .T} by ext x; cases x <;> simp]
  simp only [mem_insert, mem_singleton, reduceCtorEq, or_self, not_false_eq_true,
    sum_insert, sum_singleton, add_assoc]

/-- `π_Y = 1 - π_R` for frequencies summing to one. -/
theorem piY_eq_one_sub_piR {π : Nucleotide → ℝ} (h : ∑ x, π x = 1) : piY π = 1 - piR π := by
  rw [sum_nucleotide_four] at h
  unfold piR piY
  linarith

/-- **Two leaves in different classes, for a lumpable model** (eq. S37-S38): if the probability of
moving from `x` into the class `c` is that of the lumped chain of Lemma 1 for the frequencies `π'`,
and `π` gives the classes the frequencies of `π'`, the two leaves of a tree with pendant lengths
`ℓa`, `ℓb` fall in different classes with probability `2 π_R π_Y (1 - e^{-λ(ℓa + ℓb)})`. -/
theorem sum_differ_two {κ : Nucleotide → Bool} {π π' : Nucleotide → ℝ}
    {Q : Matrix Nucleotide Nucleotide ℝ} {α β : ℝ} (hπ' : IsPosDistribution π')
    (hlump : ∀ t x c, External.KemenySnell1976.toBlock (transition Q t) κ x c =
      transition (lumpedRate π' α β) t (κ x) c)
    (hfreq : ∀ c, ∑ x ∈ univ.filter (κ · = c), π x = lumpedFreq π' c) (ℓa ℓb : ℝ) :
    ∑ ya, ∑ yb, (∑ r, π r * transition Q ℓa r ya * transition Q ℓb r yb) *
        (if κ ya ≠ κ yb then 1 else 0) =
      2 * (piR π' * piY π') * (1 - Real.exp (-lm1LumpedRate π' α β * (ℓa + ℓb))) := by
  set lam := lm1LumpedRate π' α β
  set q := piR π'
  have hK : ∀ ℓ r c, ∑ y, transition Q ℓ r y * (if κ y = c then 1 else 0) =
      prop2_K q (lam * ℓ) (κ r) c := by
    intro ℓ r c
    rw [← prop2_transition_lumped hπ', ← hlump, External.KemenySnell1976.toBlock, sum_filter]
    simp only [mul_ite, mul_one, mul_zero]
  have hG : ∀ G : Bool → ℝ, ∑ r, π r * G (κ r) =
      lumpedFreq π' true * G true + lumpedFreq π' false * G false := by
    intro G
    rw [← hfreq true, ← hfreq false, sum_filter, sum_filter, sum_mul, sum_mul,
      ← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    cases κ r <;> simp
  have step : ∀ ya yb, (∑ r, π r * transition Q ℓa r ya * transition Q ℓb r yb) *
      (if κ ya ≠ κ yb then 1 else 0) =
      ∑ r, π r * ((transition Q ℓa r ya * (if κ ya = true then 1 else 0)) *
          (transition Q ℓb r yb * (if κ yb = false then 1 else 0)) +
        (transition Q ℓa r ya * (if κ ya = false then 1 else 0)) *
          (transition Q ℓb r yb * (if κ yb = true then 1 else 0))) := by
    intro ya yb
    rw [sum_mul]
    refine sum_congr rfl fun r _ => ?_
    cases κ ya <;> cases κ yb <;> simp <;> ring
  rw [sum_congr rfl fun ya _ => sum_congr rfl fun yb _ => step ya yb]
  rw [sum_congr rfl fun ya _ => sum_comm, sum_comm]
  have hr : ∀ r, ∑ ya, ∑ yb, π r * ((transition Q ℓa r ya * (if κ ya = true then 1 else 0)) *
          (transition Q ℓb r yb * (if κ yb = false then 1 else 0)) +
        (transition Q ℓa r ya * (if κ ya = false then 1 else 0)) *
          (transition Q ℓb r yb * (if κ yb = true then 1 else 0))) =
      π r * (prop2_K q (lam * ℓa) (κ r) true * prop2_K q (lam * ℓb) (κ r) false +
        prop2_K q (lam * ℓa) (κ r) false * prop2_K q (lam * ℓb) (κ r) true) := by
    intro r
    rw [← hK, ← hK, ← hK, ← hK, sum_mul_sum, sum_mul_sum, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun ya _ => ?_
    rw [← sum_add_distrib, mul_sum]
  rw [sum_congr rfl fun r _ => hr r,
    hG fun c => prop2_K q (lam * ℓa) c true * prop2_K q (lam * ℓb) c false +
      prop2_K q (lam * ℓa) c false * prop2_K q (lam * ℓb) c true]
  have hY : piY π' = 1 - q := piY_eq_one_sub_piR hπ'.2
  have hexp : Real.exp (-lam * (ℓa + ℓb)) = Real.exp (-(lam * ℓa)) * Real.exp (-(lam * ℓb)) := by
    rw [← Real.exp_add]
    ring_nf
  simp only [lumpedFreq, prop2_K, hY, hexp]
  simp only [Bool.true_eq_false, Bool.false_eq_true, ite_true, ite_false]
  ring

/-- **Two leaves of a tree in different classes, for a lumpable model**: on a tree with clusters
`H`, the leaves `a ≠ b` fall in different classes with probability
`2 π_R π_Y (1 - e^{-λ d})`, `d` the length of the path between them. The other leaves are summed
out (`treePatternProb_marginal`), leaving the tree on `a, b`, whose pendant lengths add up to `d`
(`cons_pathLength_restrict`). -/
theorem sum_treePatternProb_differ {Z : Type*} [Fintype Z] [DecidableEq Z]
    {H : Finset (Finset Z)} (hH : IsHierarchy H) (len : Finset Z → ℝ) {π : Nucleotide → ℝ}
    {Q : Matrix Nucleotide Nucleotide ℝ} (hQ : IsRateMatrix Q) (hπs : IsStationary π Q)
    {κ : Nucleotide → Bool} {π' : Nucleotide → ℝ} {α β : ℝ} (hπ' : IsPosDistribution π')
    (hlump : ∀ t x c, External.KemenySnell1976.toBlock (transition Q t) κ x c =
      transition (lumpedRate π' α β) t (κ x) c)
    (hfreq : ∀ c, ∑ x ∈ univ.filter (κ · = c), π x = lumpedFreq π' c) {a b : Z} (hab : a ≠ b) :
    ∑ x : Z → Nucleotide, treePatternProb H len π Q x * (if κ (x a) ≠ κ (x b) then 1 else 0) =
      2 * (piR π' * piY π') *
        (1 - Real.exp (-lm1LumpedRate π' α β * cons_pathLength H len {a, b})) := by
  set S : Finset Z := {a, b}
  have ha : a ∈ S := by simp [S]
  have hb : b ∈ S := by simp [S]
  have hS : S.Nonempty := ⟨a, ha⟩
  set a' : S := ⟨a, ha⟩
  set b' : S := ⟨b, hb⟩
  have hab' : a' ≠ b' := fun h => hab (congrArg Subtype.val h)
  have hW : ∀ w : S, w = a' ∨ w = b' := by
    rintro ⟨w, hw⟩
    rcases mem_insert.1 hw with rfl | hw
    · exact Or.inl rfl
    · exact Or.inr (Subtype.ext (mem_singleton.1 hw))
  have hH' := hH.restrict S hS
  have e1 := cons_sum_restrict_site hH (len := len) hQ hπs S hS
    (fun y : S → Nucleotide => if κ (y a') ≠ κ (y b') then (1 : ℝ) else 0)
  refine e1.trans ?_
  simp only [treePatternProb_two hH' hab' hW (restrictLen H len S) π Q]
  rw [Fintype.sum_bijective (fun y : S → Nucleotide => (y a', y b')) ?_ _
    (fun t : Nucleotide × Nucleotide => (∑ r, π r * transition Q (restrictLen H len S {a'}) r t.1 *
      transition Q (restrictLen H len S {b'}) r t.2) * (if κ t.1 ≠ κ t.2 then 1 else 0))
    (fun y => rfl), Fintype.sum_prod_type, sum_differ_two hπ' hlump hfreq]
  · have hpath : cons_pathLength (restrictClusters S H) (restrictLen H len S) {a', b'} =
        restrictLen H len S {a'} + restrictLen H len S {b'} := by
      have hu : ∀ w : S, ({w} : Finset S) ≠ univ := by
        intro w h
        rcases hW w with rfl | rfl
        · exact hab' (mem_singleton.1 (h ▸ mem_univ b')).symm
        · exact hab' (mem_singleton.1 (h ▸ mem_univ a'))
      have hf : ((restrictClusters S H).erase univ).filter
          (fun C => (C ∩ {a', b'}).card = 1) = {{a'}, {b'}} := by
        ext C
        simp only [mem_filter, mem_erase, mem_insert, mem_singleton]
        constructor
        · rintro ⟨⟨hCu, hC⟩, -⟩
          rcases eq_of_mem_hierarchy_two hH' hab' hW hC with h | h | h
          · exact absurd h hCu
          · exact Or.inl h
          · exact Or.inr h
        · rintro (rfl | rfl)
          · exact ⟨⟨hu a', hH'.2.1 a'⟩, by simp⟩
          · exact ⟨⟨hu b', hH'.2.1 b'⟩, by simp⟩
      unfold cons_pathLength
      rw [hf, sum_pair (fun h => hab' (singleton_inj.1 h))]
    rw [← cons_pathLength_restrict S len ha hb hab, hpath]
  · refine ⟨fun y y' h => funext fun w => ?_, fun t => ?_⟩
    · simp only [Prod.mk.injEq] at h
      rcases hW w with rfl | rfl
      · exact h.1
      · exact h.2
    · refine ⟨fun w => if w = a' then t.1 else t.2, ?_⟩
      simp [hab'.symm]

/-- **The SU distance is the path length** in a tree whose edges below the root have nonnegative
SU lengths. -/
theorem profileDist_eq_pathLength {X : Type*} [Fintype X] [DecidableEq X] (σ : SpeciesTree X)
    (ρ : MSCRateField X) (P : TreeProfile X)
    (hlen : ∀ C ∈ P.1.2, C ≠ univ → 0 ≤ profileSuLength σ ρ P C) {x y : X} (hxy : x ≠ y) :
    profileDist σ ρ P x y = cons_pathLength P.1.2 (profileSuLength σ ρ P) {x, y} := by
  have hf : P.1.2.filter (fun C => (x ∈ C ∧ y ∉ C) ∨ (y ∈ C ∧ x ∉ C)) =
      (P.1.2.erase univ).filter (fun C => (C ∩ {x, y}).card = 1) := by
    ext C
    simp only [mem_filter, mem_erase, cons_card_inter_pair C hxy]
    constructor
    · rintro ⟨hC, h⟩
      refine ⟨⟨fun hu => ?_, hC⟩, ?_⟩
      · subst hu
        simp at h
      · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
    · rintro ⟨⟨-, hC⟩, h⟩
      refine ⟨hC, ?_⟩
      by_cases h1 : x ∈ C <;> by_cases h2 : y ∈ C <;> simp [h1, h2] at h ⊢
  unfold profileDist cons_pathLength
  rw [hf]
  refine sum_congr rfl fun C hC => ?_
  obtain ⟨⟨hCu, hCP⟩, -⟩ := mem_filter.1 hC |>.imp_left mem_erase.1
  exact max_eq_right (hlen C hCP hCu)

end Differ

/-! ### The law of the pattern on a quartet -/

section Fiber

variable {X : Type*} [Fintype X] [DecidableEq X] {β : Type*} [Fintype β] [DecidableEq β]

/-- The law of the pattern at the taxa `e 0, …, e 3` for the law `P` of the pattern at all the
taxa. -/
def quartetMarginal (e : Fin 4 ↪ X) (P : (X → β) → ℝ) (y : Fin 4 → β) : ℝ :=
  ∑ x ∈ univ.filter (fun x : X → β => (fun j => x (e j)) = y), P x

/-- The expectation of a function of the pattern on the quartet `e`. -/
theorem sum_quartetMarginal (e : Fin 4 ↪ X) (P : (X → β) → ℝ) (f : (Fin 4 → β) → ℝ) :
    ∑ y, quartetMarginal e P y * f y = ∑ x, P x * f (fun j => x (e j)) := by
  rw [← Finset.sum_fiberwise univ (fun x : X → β => fun j => x (e j))]
  refine sum_congr rfl fun y _ => ?_
  rw [quartetMarginal, sum_mul]
  refine sum_congr rfl fun x hx => ?_
  rw [(mem_filter.1 hx).2]

/-- The expectation of a function of the pattern of a pair of independent sites on the quartet
`e`. -/
theorem sum_quartetMarginal_pair (e : Fin 4 ↪ X) (P₁ P₂ : (X → β) → ℝ)
    (f : (Fin 4 → β) → (Fin 4 → β) → ℝ) :
    ∑ x : X → β × β, P₁ (fun b => (x b).1) * P₂ (fun b => (x b).2) *
        f (fun j => (x (e j)).1) (fun j => (x (e j)).2) =
      ∑ y₁, ∑ y₂, quartetMarginal e P₁ y₁ * quartetMarginal e P₂ y₂ * f y₁ y₂ := by
  rw [Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow X (fun _ => β) (fun _ => β))
    (fun x => P₁ (fun b => (x b).1) * P₂ (fun b => (x b).2) *
      f (fun j => (x (e j)).1) (fun j => (x (e j)).2))
    (fun x => P₁ x.1 * P₂ x.2 * f (fun j => x.1 (e j)) (fun j => x.2 (e j))) (fun x => rfl),
    Fintype.sum_prod_type]
  have h2 : ∀ x₁ : X → β, ∑ x₂ : X → β, P₁ x₁ * P₂ x₂ * f (fun j => x₁ (e j))
      (fun j => x₂ (e j)) = P₁ x₁ * ∑ y₂, quartetMarginal e P₂ y₂ * f (fun j => x₁ (e j)) y₂ := by
    intro x₁
    rw [sum_quartetMarginal e P₂ (f (fun j => x₁ (e j))), mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp_rw [h2]
  rw [← sum_quartetMarginal e P₁ (fun y₁ => ∑ y₂, quartetMarginal e P₂ y₂ * f y₁ y₂)]
  refine sum_congr rfl fun y₁ _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

/-- The law of the pattern on a quartet is nonnegative when the law on all the taxa is. -/
theorem quartetMarginal_nonneg (e : Fin 4 ↪ X) {P : (X → β) → ℝ} (hP : ∀ x, 0 ≤ P x)
    (y : Fin 4 → β) : 0 ≤ quartetMarginal e P y :=
  sum_nonneg fun x _ => hP x

/-- The law of the pattern on a quartet has the total mass of the law on all the taxa. -/
theorem sum_quartetMarginal_eq (e : Fin 4 ↪ X) (P : (X → β) → ℝ) :
    ∑ y, quartetMarginal e P y = ∑ x, P x := by
  simpa using sum_quartetMarginal e P (fun _ => 1)

end Fiber

/-! ### Premise 3 with the hypotheses on the pattern laws almost surely -/

section AE

variable {X : Type} [Fintype X] [DecidableEq X]

open Classical in
/-- **Premise 3 for a pair unit with any rate field** (`premise3_hudson`), with the pattern laws of
the two sites satisfying its hypotheses almost surely. The pattern laws and the distances are
replaced, on a null set, by a constant pattern and the distance `0`, which satisfy them. -/
theorem premise3_hudson_ae {σ : SpeciesTree X} {ρ : MSCRateField X} (hρ0 : ∀ D h, 0 ≤ ρ D h)
    (hρm : ∀ D, Measurable (ρ D)) (hρi : ∀ D a b, IntervalIntegrable (ρ D) volume a b)
    {e : Fin 4 ↪ X} {bal : Bool} (hs : QuartetShape σ e bal) {R : ℝ} (hR : 0 ≤ R)
    {κ : Nucleotide → Bool} {p lam : ℝ} (hlam : 0 ≤ lam)
    (P₁ P₂ : (Finset X → ℕ → ℝ × ℝ) → (Fin 4 → Nucleotide) → ℝ)
    (h₁ : ∀ᵐ η ∂hudsonLaw X, ∑ x, P₁ η x = 1) (h₂ : ∀ᵐ η ∂hudsonLaw X, ∑ y, P₂ η y = 1)
    (hD₁ : ∀ᵐ η ∂hudsonLaw X, ∀ u v, u ≠ v →
      ∑ x, P₁ η x * (if κ (x u) ≠ κ (x v) then 1 else 0) = 2 * p * (1 - Real.exp (-lam *
        profileDist σ ρ (genealogy σ (fun _ => R) η (0 : Fin 2)).profile (e u) (e v))))
    (hD₂ : ∀ᵐ η ∂hudsonLaw X, ∀ u v, u ≠ v →
      ∑ y, P₂ η y * (if κ (y u) ≠ κ (y v) then 1 else 0) = 2 * p * (1 - Real.exp (-lam *
        profileDist σ ρ (genealogy σ (fun _ => R) η (1 : Fin 2)).profile (e u) (e v))))
    {t : QTopo} (ht : t ≠ .ab_cd) :
    ∫ η, pairWeightTwo (P₁ η) (P₂ η) (lmWeight κ p) t ∂hudsonLaw X +
        8 * p ^ 2 * genBound (quartetRates σ ρ e bal) lam ≤
      ∫ η, pairWeightTwo (P₁ η) (P₂ η) (lmWeight κ p) .ab_cd ∂hudsonLaw X := by
  obtain ⟨N, hsub, hNm, hN0⟩ :=
    exists_measurable_superset_of_null (ae_iff.1 (h₁.and (h₂.and (hD₁.and hD₂))))
  have hgood : ∀ η, η ∉ N → (∑ x, P₁ η x = 1) ∧ (∑ y, P₂ η y = 1) ∧ _ ∧ _ :=
    fun η hη => by_contra fun h => hη (hsub h)
  have haeN : ∀ᵐ η ∂hudsonLaw X, η ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
  set Pc : (Fin 4 → Nucleotide) → ℝ := fun x => if x = fun _ => .A then 1 else 0
  have hPc1 : ∑ x, Pc x = 1 := by simp [Pc]
  have hPcD : ∀ u v, ∑ x, Pc x * (if κ (x u) ≠ κ (x v) then 1 else 0) = 0 := by
    intro u v
    simp only [Pc, ite_mul, one_mul, zero_mul]
    rw [sum_ite_eq' univ (fun _ => Nucleotide.A)]
    simp
  have hRv := quartetRates_valid hρ0 hρm hρi hs
  have hm0 := fun n => stepField_nonneg hρ0 hρm hρi hs (σ := σ) (e := e) (bal := bal) n
  have hmm := fun n => measurable_stepField hρm (σ := σ) (e := e) (bal := bal) n
  have hmi := fun n => intervalIntegrable_stepField hρm hρi (σ := σ) (e := e) (bal := bal) n
  have hgen : ∀ i : Fin 2, Measurable fun η : Finset X → ℕ → ℝ × ℝ =>
      (genealogy σ (fun _ => R) η i).profile :=
    fun i => (measurable_pi_apply i).comp (measurable_genealogy (σ := σ) (r := fun _ => R))
  set Q₁ := fun η => if η ∈ N then Pc else P₁ η
  set Q₂ := fun η => if η ∈ N then Pc else P₂ η
  have h := premise3_limit (μ := hudsonLaw X) (κ := κ) (p := p)
    (T := fun n => stepTree (quartetRates σ ρ e bal) n) (fun n => stepTree_valid hRv n)
    (ρ := ⟨R, R, R⟩) ⟨hR, hR, hR⟩
    (dn₁ := fun n η u v => if η ∈ N then 0 else profileDist σ (stepField σ ρ e bal n)
      (genealogy σ (fun _ => R) η (0 : Fin 2)).profile (e u) (e v))
    (dn₂ := fun n η u v => if η ∈ N then 0 else profileDist σ (stepField σ ρ e bal n)
      (genealogy σ (fun _ => R) η (1 : Fin 2)).profile (e u) (e v))
    (d₁ := fun η u v => if η ∈ N then 0 else profileDist σ ρ
      (genealogy σ (fun _ => R) η (0 : Fin 2)).profile (e u) (e v))
    (d₂ := fun η u v => if η ∈ N then 0 else profileDist σ ρ
      (genealogy σ (fun _ => R) η (1 : Fin 2)).profile (e u) (e v))
    (fun n u v => Measurable.ite hNm measurable_const
      ((measurable_profileDist σ (hmm n) _ _).comp (hgen 0)))
    (fun n u v => Measurable.ite hNm measurable_const
      ((measurable_profileDist σ (hmm n) _ _).comp (hgen 1)))
    (fun n η u v => by split_ifs; exacts [le_rfl, profileDist_nonneg _ _ _ _ _])
    (fun n η u v => by split_ifs; exacts [le_rfl, profileDist_nonneg _ _ _ _ _])
    (fun n lam hlam x y z w harr => by
      rw [← hudson_laplace σ (hm0 n) (hmm n) (hmi n)
        (quartetFit_stepField hρ0 hρm hρi hs n) hR hlam harr]
      exact integral_congr_ae (haeN.mono fun η hη => by simp [hη]))
    (fun n lam _ u v => by
      have h := integral_profileDist_genealogy σ (hmm n) (fun _ => hR) (0 : Fin 2) 1
        (Real.measurable_exp.comp (measurable_const.mul measurable_id)) (e u) (e v)
        (g := fun d => Real.exp (-lam * d))
      have e1 : ∀ i : Fin 2, ∫ η, Real.exp (-lam * (if η ∈ N then 0 else
          profileDist σ (stepField σ ρ e bal n) (genealogy σ (fun _ => R) η i).profile (e u)
            (e v))) ∂hudsonLaw X = ∫ η, Real.exp (-lam * profileDist σ (stepField σ ρ e bal n)
              (genealogy σ (fun _ => R) η i).profile (e u) (e v)) ∂hudsonLaw X := fun i =>
        integral_congr_ae (haeN.mono fun η hη => by simp [hη])
      exact (e1 0).trans (h.trans (e1 1).symm))
    (fun η u v => by
      by_cases hη : η ∈ N
      · simp only [hη, ite_true]
        exact tendsto_const_nhds
      · simp only [hη, ite_false]
        exact tendsto_profileDist_stepField hρ0 hρm hρi hs _ _ _)
    (fun η u v => by
      by_cases hη : η ∈ N
      · simp only [hη, ite_true]
        exact tendsto_const_nhds
      · simp only [hη, ite_false]
        exact tendsto_profileDist_stepField hρ0 hρm hρi hs _ _ _)
    (fun u v => Measurable.ite hNm measurable_const
      ((measurable_profileDist σ hρm _ _).comp (hgen 0)))
    (fun u v => Measurable.ite hNm measurable_const
      ((measurable_profileDist σ hρm _ _).comp (hgen 1)))
    hlam (tendsto_pairBound_stepTree hRv hlam) Q₁ Q₂
    (fun η => by
      by_cases hη : η ∈ N
      · simp only [Q₁, hη, ite_true, hPc1]
      · simp only [Q₁, hη, ite_false]
        exact (hgood η hη).1)
    (fun η => by
      by_cases hη : η ∈ N
      · simp only [Q₂, hη, ite_true, hPc1]
      · simp only [Q₂, hη, ite_false]
        exact (hgood η hη).2.1)
    (fun η u v huv => by
      by_cases hη : η ∈ N
      · simp only [Q₁, hη, ite_true, hPcD]
        simp
      · simp only [Q₁, hη, ite_false]
        exact (hgood η hη).2.2.1 u v huv)
    (fun η u v huv => by
      by_cases hη : η ∈ N
      · simp only [Q₂, hη, ite_true, hPcD]
        simp
      · simp only [Q₂, hη, ite_false]
        exact (hgood η hη).2.2.2 u v huv) ht
  have e : ∀ t' : QTopo, ∫ η, pairWeightTwo (Q₁ η) (Q₂ η) (lmWeight κ p) t' ∂hudsonLaw X =
      ∫ η, pairWeightTwo (P₁ η) (P₂ η) (lmWeight κ p) t' ∂hudsonLaw X := fun t' =>
    integral_congr_ae (haeN.mono fun η hη => by simp [Q₁, Q₂, hη])
  rwa [e, e] at h

end AE

/-! ### The pattern laws on the genealogies -/

section Genealogy

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The SU length of an edge of a timed tree, read from its profile. -/
theorem profileSuLength_profile (σ : SpeciesTree X) (ρ : MSCRateField X) (T : TimedTree X)
    {C : Finset X} (hC : C ∈ T.tree.clusters) :
    profileSuLength σ ρ T.profile C = mscSuLength σ ρ T C := by
  unfold mscSuLength profileSuLength
  rw [parentHeightOf_profile]
  congr 1
  simp only [TimedTree.profile, hC, ↓reduceIte]

/-- **The profile of the gene tree of the multispecies coalescent is almost surely valid**: its
clusters form a hierarchy, and its edges below the root have nonnegative SU lengths for every
nonnegative rate field. -/
theorem ae_valid_profile (σ : SpeciesTree X) :
    ∀ᵐ ω ∂mscSourcesLaw X, IsHierarchy (mscGeneTree σ ω).profile.1.2 ∧
      ∀ ρ : MSCRateField X, (∀ D h, 0 ≤ ρ D h) → ∀ C ∈ (mscGeneTree σ ω).profile.1.2,
        C ≠ univ → 0 ≤ profileSuLength σ ρ (mscGeneTree σ ω).profile C := by
  filter_upwards [cons_ae_mscGeneTree σ] with ω hω
  refine ⟨hω.1.1, fun ρ hρ C hC hCu => ?_⟩
  rw [profileSuLength_profile σ ρ _ hC]
  exact hω.2 ρ hρ C hC hCu

/-- The pattern law on a tree is a measurable function of its profile. -/
theorem measurable_treePatternProb_profile (σ : SpeciesTree X) {ρ : MSCRateField X}
    (hρm : ∀ D, Measurable (ρ D)) (π : Nucleotide → ℝ) (Q : Matrix Nucleotide Nucleotide ℝ)
    (x : X → Nucleotide) :
    Measurable fun P : TreeProfile X => treePatternProb P.1.2 (profileSuLength σ ρ P) π Q x := by
  have h := measurable_profilePatternProb σ (Ω' := Unit) (ρ := fun _ => ρ)
    (fun D => (hρm D).comp measurable_snd) (π := fun _ => π) (fun _ => measurable_const)
    (Q := fun _ => Q) (fun _ _ => measurable_const) x
  have h2 : Measurable fun P : TreeProfile X => ((P, ()) : TreeProfile X × Unit) :=
    measurable_id.prodMk measurable_const
  have h3 := h.comp h2
  unfold Function.comp profilePatternProb at h3
  exact h3

/-- **The pattern law on the genealogy of a site is almost surely that of the model**: a
probability law whose two leaves of the quartet `e` fall in different classes of a lumpable model
with the probability of eq. S37-S38, for the SU distance between them. -/
theorem ae_genealogy_patternProb (σ : SpeciesTree X) {ρ : MSCRateField X}
    (hρ0 : ∀ D h, 0 ≤ ρ D h) (hρm : ∀ D, Measurable (ρ D)) {R : ℝ} (hR : 0 ≤ R)
    {π : Nucleotide → ℝ} {Q : Matrix Nucleotide Nucleotide ℝ} (hQ : IsRateMatrix Q)
    (hπs : IsStationary π Q) (hπ0 : ∀ x, 0 ≤ π x) (hπ1 : ∑ x, π x = 1)
    {κ : Nucleotide → Bool} {π' : Nucleotide → ℝ} {α β : ℝ} (hπ' : IsPosDistribution π')
    (hlump : ∀ t x c, External.KemenySnell1976.toBlock (transition Q t) κ x c =
      transition (lumpedRate π' α β) t (κ x) c)
    (hfreq : ∀ c, ∑ x ∈ univ.filter (κ · = c), π x = lumpedFreq π' c) (e : Fin 4 ↪ X)
    (i : Fin 2) :
    ∀ᵐ η ∂hudsonLaw X,
      (∀ x, 0 ≤ treePatternProb (genealogy σ (fun _ => R) η i).profile.1.2
        (profileSuLength σ ρ (genealogy σ (fun _ => R) η i).profile) π Q x) ∧
      (∑ x, treePatternProb (genealogy σ (fun _ => R) η i).profile.1.2
        (profileSuLength σ ρ (genealogy σ (fun _ => R) η i).profile) π Q x = 1) ∧
      ∀ u v, u ≠ v → ∑ y, quartetMarginal e (treePatternProb
          (genealogy σ (fun _ => R) η i).profile.1.2
          (profileSuLength σ ρ (genealogy σ (fun _ => R) η i).profile) π Q) y *
          (if κ (y u) ≠ κ (y v) then 1 else 0) =
        2 * (piR π' * piY π') * (1 - Real.exp (-lm1LumpedRate π' α β *
          profileDist σ ρ (genealogy σ (fun _ => R) η i).profile (e u) (e v))) := by
  have := cons_nonempty_of_speciesTree σ
  set G : TreeProfile X → Prop := fun P =>
    (∀ x, 0 ≤ treePatternProb P.1.2 (profileSuLength σ ρ P) π Q x) ∧
      (∑ x, treePatternProb P.1.2 (profileSuLength σ ρ P) π Q x = 1) ∧
      ∀ u v, u ≠ v → ∑ y, quartetMarginal e (treePatternProb P.1.2 (profileSuLength σ ρ P) π Q) y *
          (if κ (y u) ≠ κ (y v) then 1 else 0) =
        2 * (piR π' * piY π') * (1 - Real.exp (-lm1LumpedRate π' α β *
          profileDist σ ρ P (e u) (e v)))
  have hv := measurable_treePatternProb_profile σ hρm π Q
  have hq : ∀ y, Measurable fun P : TreeProfile X =>
      quartetMarginal e (treePatternProb P.1.2 (profileSuLength σ ρ P) π Q) y :=
    fun y => Finset.measurable_sum _ fun x _ => hv x
  have hGm : MeasurableSet {P | G P} := by
    refine measurableSet_setOfPred.2 ((Measurable.forall fun x =>
      measurableSet_setOfPred.1 (measurableSet_le measurable_const (hv x))).and
        ((measurableSet_setOfPred.1 (measurableSet_eq_fun
          (Finset.measurable_sum _ fun x _ => hv x) measurable_const)).and
        (Measurable.forall fun u => Measurable.forall fun v => measurable_const.imp
          (measurableSet_setOfPred.1 (measurableSet_eq_fun
            (Finset.measurable_sum _ fun y _ => (hq y).mul_const _)
            (measurable_const.mul (measurable_const.sub (Real.measurable_exp.comp
              (measurable_const.mul (measurable_profileDist σ hρm _ _))))))))))
  have hG : ∀ P : TreeProfile X, IsHierarchy P.1.2 →
      (∀ C ∈ P.1.2, C ≠ univ → 0 ≤ profileSuLength σ ρ P C) → G P := by
    intro P hH hlen
    refine ⟨fun x => cons_treePatternProb_nonneg hlen hπ0 hQ x,
      cons_treePatternProb_sum hH hQ hπs hπ1, fun u v huv => ?_⟩
    have hne : e u ≠ e v := e.injective.ne huv
    rw [sum_quartetMarginal e _ (fun y => if κ (y u) ≠ κ (y v) then (1 : ℝ) else 0),
      sum_treePatternProb_differ hH _ hQ hπs hπ' hlump hfreq hne,
      profileDist_eq_pathLength σ ρ P hlen hne]
  exact (hudson_marginal σ (fun _ => hR) i).symm.ae_snd (p := G) hGm
    (by filter_upwards [ae_valid_profile σ] with ω hω using hG _ hω.1 (hω.2 ρ hρ0))

end Genealogy

/-! ### The excess of the true quartet tree for one draw of the parameters -/

section Gap

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The expected weight of a pair of independent sites is bounded by the bound of the weights. -/
theorem abs_pairWeightTwo_le {P₁ P₂ : (Fin 4 → Nucleotide) → ℝ} (h₁0 : ∀ x, 0 ≤ P₁ x)
    (h₁ : ∑ x, P₁ x = 1) (h₂0 : ∀ y, 0 ≤ P₂ y) (h₂ : ∑ y, P₂ y = 1)
    {w : Nucleotide × Nucleotide → Nucleotide × Nucleotide → Nucleotide × Nucleotide →
      Nucleotide × Nucleotide → ℝ} {B : ℝ} (hB : ∀ a b c d, |w a b c d| ≤ B) (t : QTopo) :
    |pairWeightTwo P₁ P₂ w t| ≤ B := by
  unfold pairWeightTwo
  calc _ ≤ ∑ X, ∑ Y, P₁ X * P₂ Y * B := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun X _ =>
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun Y _ => ?_))
        rw [abs_mul, abs_of_nonneg (mul_nonneg (h₁0 X) (h₂0 Y))]
        exact mul_le_mul_of_nonneg_left (hB _ _ _ _) (mul_nonneg (h₁0 X) (h₂0 Y))
    _ = (∑ X, P₁ X) * (∑ Y, P₂ Y) * B := by
        rw [sum_mul_sum, sum_mul]
        simp_rw [sum_mul]
    _ = B := by rw [h₁, h₂, one_mul, one_mul]

/-- **The excess of the true quartet tree for one draw of the parameters**, under a lumpable
model with the LM weights: over the genealogies of a pair of sites with recombination rate `R`
between them, the expected weight of `ab|cd` exceeds that of the alternative `t` by at least the
margin `8 (π_R π_Y)² genBound (quartetRates σ ρ e bal) λ` of `premise3_hudson`. -/
theorem gap_ge {σ : SpeciesTree X} {ρ : MSCRateField X} (hρ0 : ∀ D h, 0 ≤ ρ D h)
    (hρm : ∀ D, Measurable (ρ D)) (hρi : ∀ D a b, IntervalIntegrable (ρ D) volume a b)
    {e : Fin 4 ↪ X} {bal : Bool} (hs : QuartetShape σ e bal) {R : ℝ} (hR : 0 ≤ R)
    {π : Nucleotide → ℝ} {Q : Matrix Nucleotide Nucleotide ℝ} (hQ : IsRateMatrix Q)
    (hπs : IsStationary π Q) (hπ0 : ∀ x, 0 ≤ π x) (hπ1 : ∑ x, π x = 1)
    {κ : Nucleotide → Bool} {π' : Nucleotide → ℝ} {α β : ℝ} (hπ' : IsPosDistribution π')
    (hlump : ∀ t x c, External.KemenySnell1976.toBlock (transition Q t) κ x c =
      transition (lumpedRate π' α β) t (κ x) c)
    (hfreq : ∀ c, ∑ x ∈ univ.filter (κ · = c), π x = lumpedFreq π' c)
    (hlam : 0 ≤ lm1LumpedRate π' α β)
    {w w' : Nucleotide × Nucleotide → Nucleotide × Nucleotide → Nucleotide × Nucleotide →
      Nucleotide × Nucleotide → ℝ} (hw : w = lmWeight κ (piR π' * piY π')) {B : ℝ}
    (hB : ∀ a b c d, |w a b c d| ≤ B) {t : QTopo} (ht : t ≠ .ab_cd)
    (hw' : ∀ X Y : Fin 4 → Nucleotide, w' (X 0, Y 0) (X 1, Y 1) (X 2, Y 2) (X 3, Y 3) =
      w (X t.leaves.1, Y t.leaves.1) (X t.leaves.2.1, Y t.leaves.2.1)
        (X t.leaves.2.2.1, Y t.leaves.2.2.1) (X t.leaves.2.2.2, Y t.leaves.2.2.2)) :
    8 * (piR π' * piY π') ^ 2 * genBound (quartetRates σ ρ e bal) (lm1LumpedRate π' α β) ≤
      ∫ a, ∑ x : X → Nucleotide × Nucleotide,
        treePatternProb a.1.1.2 (profileSuLength σ ρ a.1) π Q (fun b => (x b).1) *
          treePatternProb a.2.1.2 (profileSuLength σ ρ a.2) π Q (fun b => (x b).2) *
          (w (x (e 0)) (x (e 1)) (x (e 2)) (x (e 3)) - w' (x (e 0)) (x (e 1)) (x (e 2)) (x (e 3)))
        ∂pairLaw σ R := by
  have hv := measurable_treePatternProb_profile σ hρm π Q
  have hgen : ∀ i : Fin 2, Measurable fun η : Finset X → ℕ → ℝ × ℝ =>
      (genealogy σ (fun _ => R) η i).profile :=
    fun i => (measurable_pi_apply i).comp (measurable_genealogy (σ := σ) (r := fun _ => R))
  have hGm : Measurable fun a : TreeProfile X × TreeProfile X => ∑ x : X → Nucleotide × Nucleotide,
      treePatternProb a.1.1.2 (profileSuLength σ ρ a.1) π Q (fun b => (x b).1) *
        treePatternProb a.2.1.2 (profileSuLength σ ρ a.2) π Q (fun b => (x b).2) *
        (w (x (e 0)) (x (e 1)) (x (e 2)) (x (e 3)) -
          w' (x (e 0)) (x (e 1)) (x (e 2)) (x (e 3))) :=
    Finset.measurable_sum _ fun x _ =>
      (((hv _).comp measurable_fst).mul ((hv _).comp measurable_snd)).mul_const _
  rw [pairLaw, integral_map ((hgen 0).prodMk (hgen 1)).aemeasurable hGm.aestronglyMeasurable]
  set P₁ : (Finset X → ℕ → ℝ × ℝ) → (Fin 4 → Nucleotide) → ℝ := fun η =>
    quartetMarginal e (treePatternProb (genealogy σ (fun _ => R) η (0 : Fin 2)).profile.1.2
      (profileSuLength σ ρ (genealogy σ (fun _ => R) η (0 : Fin 2)).profile) π Q)
  set P₂ : (Finset X → ℕ → ℝ × ℝ) → (Fin 4 → Nucleotide) → ℝ := fun η =>
    quartetMarginal e (treePatternProb (genealogy σ (fun _ => R) η (1 : Fin 2)).profile.1.2
      (profileSuLength σ ρ (genealogy σ (fun _ => R) η (1 : Fin 2)).profile) π Q)
  have hpt : ∀ η, (∑ x : X → Nucleotide × Nucleotide,
      treePatternProb (genealogy σ (fun _ => R) η (0 : Fin 2)).profile.1.2
          (profileSuLength σ ρ (genealogy σ (fun _ => R) η (0 : Fin 2)).profile) π Q
          (fun b => (x b).1) *
        treePatternProb (genealogy σ (fun _ => R) η (1 : Fin 2)).profile.1.2
          (profileSuLength σ ρ (genealogy σ (fun _ => R) η (1 : Fin 2)).profile) π Q
          (fun b => (x b).2) *
        (w (x (e 0)) (x (e 1)) (x (e 2)) (x (e 3)) -
          w' (x (e 0)) (x (e 1)) (x (e 2)) (x (e 3)))) =
      pairWeightTwo (P₁ η) (P₂ η) w .ab_cd - pairWeightTwo (P₁ η) (P₂ η) w t := by
    intro η
    refine (sum_quartetMarginal_pair e _ _ (fun y₁ y₂ =>
      w (y₁ 0, y₂ 0) (y₁ 1, y₂ 1) (y₁ 2, y₂ 2) (y₁ 3, y₂ 3) -
        w' (y₁ 0, y₂ 0) (y₁ 1, y₂ 1) (y₁ 2, y₂ 2) (y₁ 3, y₂ 3))).trans ?_
    unfold pairWeightTwo
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun y₁ _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun y₂ _ => ?_
    rw [hw']
    simp only [QTopo.leaves, P₁, P₂]
    ring
  rw [integral_congr_ae (ae_of_all _ hpt)]
  have g₁ := ae_genealogy_patternProb σ hρ0 hρm hR hQ hπs hπ0 hπ1 hπ' hlump hfreq e 0
  have g₂ := ae_genealogy_patternProb σ hρ0 hρm hR hQ hπs hπ0 hπ1 hπ' hlump hfreq e 1
  have hPm : ∀ i : Fin 2, ∀ y, Measurable fun η : Finset X → ℕ → ℝ × ℝ =>
      quartetMarginal e (treePatternProb (genealogy σ (fun _ => R) η i).profile.1.2
        (profileSuLength σ ρ (genealogy σ (fun _ => R) η i).profile) π Q) y :=
    fun i y => Finset.measurable_sum _ fun x _ => (hv x).comp (hgen i)
  have hi : ∀ t', Integrable (fun η => pairWeightTwo (P₁ η) (P₂ η) w t') (hudsonLaw X) := by
    intro t'
    refine Integrable.of_bound ?_ B ?_
    · unfold pairWeightTwo
      exact (Finset.measurable_sum _ fun X _ => Finset.measurable_sum _ fun Y _ =>
        ((hPm 0 X).mul (hPm 1 Y)).mul_const _).aestronglyMeasurable
    · filter_upwards [g₁, g₂] with η h1 h2
      rw [Real.norm_eq_abs]
      exact abs_pairWeightTwo_le (quartetMarginal_nonneg e h1.1)
        ((sum_quartetMarginal_eq e _).trans h1.2.1) (quartetMarginal_nonneg e h2.1)
        ((sum_quartetMarginal_eq e _).trans h2.2.1) hB t'
  rw [integral_sub (hi _) (hi _)]
  subst hw
  have h := premise3_hudson_ae hρ0 hρm hρi hs hR hlam P₁ P₂
    (g₁.mono fun η h1 => (sum_quartetMarginal_eq e _).trans h1.2.1)
    (g₂.mono fun η h2 => (sum_quartetMarginal_eq e _).trans h2.2.1)
    (g₁.mono fun η h1 => h1.2.2) (g₂.mono fun η h2 => h2.2.2) ht
  linarith

end Gap

/-! ### The schemes of CASTER-pair -/

section Schemes

/-- The total rate of the two-state chain of LM1 (`R = {A, G}`, `Y = {C, T}`), read off the rate
matrix: the rate from `A` into `Y` plus the rate from `C` into `R`. -/
def lumpRate1 (Q : Matrix Nucleotide Nucleotide ℝ) : ℝ := Q .A .C + Q .A .T + (Q .C .A + Q .C .G)

/-- The total rate of the two-state chain of LM2 (`W = {A, T}`, `S = {C, G}`). -/
def lumpRate2 (Q : Matrix Nucleotide Nucleotide ℝ) : ℝ := Q .A .C + Q .A .G + (Q .C .A + Q .C .T)

/-- The total rate of the two-state chain of LM3 (`M = {A, C}`, `K = {G, T}`). -/
def lumpRate3 (Q : Matrix Nucleotide Nucleotide ℝ) : ℝ := Q .A .G + Q .A .T + (Q .G .A + Q .G .C)

/-- **The total rate of the lumped chain of LM1 is read off the rate matrix** (Lemma 1): the rates
`R → Y` and `Y → R` of `Q*` are the rates from `A` into `Y` and from `C` into `R`, and they sum to
`λ`. -/
theorem lumpRate1_lm1Rate {π : Nucleotide → ℝ} {α β γ δ : ℝ} (hp : IsLM1Param π α β γ δ) :
    lumpRate1 (lm1Rate π α β γ δ) = lm1LumpedRate π α β := by
  obtain ⟨-, h1, h2, -⟩ := lemma1 (α := α) (β := β) (γ := γ) (δ := δ) hp.1
  have hRT := congrFun (congrFun (prop2_lumpedRate_eq hp.1 α β) true) false
  have hTR := congrFun (congrFun (prop2_lumpedRate_eq hp.1 α β) false) true
  rw [rateToClass, sum_filter, sum_nucleotide_four] at h1 h2
  simp only [classRY, Nucleotide.IsPurine, Bool.false_eq_true, Bool.true_eq_false, ite_false,
    ite_true, add_zero, zero_add] at h1 h2
  simp only [Matrix.smul_apply, prop2_two, smul_eq_mul, Bool.false_eq_true, Bool.true_eq_false,
    ite_false, ite_true] at hRT hTR
  unfold lumpRate1
  rw [h1, h2, hRT, hTR]
  ring

/-- The total rate of the lumped chain of LM2 is read off the rate matrix: LM2 is LM1 at the
frequencies `π ∘ swapGT` with `G` and `T` exchanged. -/
theorem lumpRate2_lm2Rate {π : Nucleotide → ℝ} {α β γ δ : ℝ}
    (hp : IsLM1Param (π ∘ swapGT) α β γ δ) :
    lumpRate2 (lm2Rate π α β γ δ) = lm1LumpedRate (π ∘ swapGT) α β :=
  lumpRate1_lm1Rate hp

/-- The total rate of the lumped chain of LM3 is read off the rate matrix: LM3 is LM1 at the
frequencies `π ∘ swapGC` with `G` and `C` exchanged. -/
theorem lumpRate3_lm3Rate {π : Nucleotide → ℝ} {α β γ δ : ℝ}
    (hp : IsLM1Param (π ∘ swapGC) α β γ δ) :
    lumpRate3 (lm3Rate π α β γ δ) = lm1LumpedRate (π ∘ swapGC) α β :=
  lumpRate1_lm1Rate hp

/-- The classes of LM1 have the frequencies `Π*` of eq. S3. -/
theorem sum_classRY (π : Nucleotide → ℝ) (c : Bool) :
    ∑ x ∈ univ.filter (classRY · = c), π x = lumpedFreq π c := by
  rw [sum_filter, sum_nucleotide_four]
  cases c <;> simp [classRY, Nucleotide.IsPurine, lumpedFreq, piR, piY]

/-- The classes of LM2 have the frequencies `Π*` of LM1 at the frequencies `π ∘ swapGT`. -/
theorem sum_classWS (π : Nucleotide → ℝ) (c : Bool) :
    ∑ x ∈ univ.filter (classWS · = c), π x = lumpedFreq (π ∘ swapGT) c := by
  rw [sum_filter, sum_nucleotide_four]
  cases c <;> simp [classWS, swapGT, Nucleotide.IsPurine, lumpedFreq, piR, piY]
  ring

/-- The classes of LM3 have the frequencies `Π*` of LM1 at the frequencies `π ∘ swapGC`. -/
theorem sum_classMK (π : Nucleotide → ℝ) (c : Bool) :
    ∑ x ∈ univ.filter (classMK · = c), π x = lumpedFreq (π ∘ swapGC) c := by
  rw [sum_filter, sum_nucleotide_four]
  cases c <;> simp [classMK, swapGC, Nucleotide.IsPurine, lumpedFreq, piR, piY]

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The margin of premise 3 for a lumping with `p = π_κ (1 - π_κ)` and total rate `λ`, or `1` when
`λ ≤ 0`. -/
def lumpMargin (σ : SpeciesTree X) (ρ : MSCRateField X) (e : Fin 4 ↪ X) (bal : Bool)
    (p lam : ℝ) : ℝ :=
  if 0 < lam then 8 * p ^ 2 * genBound (quartetRates σ ρ e bal) lam else 1

/-- **The margin of premise 3 for a scheme of CASTER-pair**: the least of the margins of the
lumpings of LM1, LM2 and LM3, with the frequencies and the total rates read off the scheme. -/
def schemeMargin (σ : SpeciesTree X) (ρ : MSCRateField X) (e : Fin 4 ↪ X) (bal : Bool)
    (sc : PairScheme) : ℝ :=
  min (lumpMargin σ ρ e bal (piR sc.π * piY sc.π) (lumpRate1 sc.Q))
    (min (lumpMargin σ ρ e bal ((sc.π .A + sc.π .T) * (sc.π .C + sc.π .G)) (lumpRate2 sc.Q))
      (lumpMargin σ ρ e bal ((sc.π .A + sc.π .C) * (sc.π .G + sc.π .T)) (lumpRate3 sc.Q)))

/-- The margin of a lumping is positive when the rates are and `p > 0`
(`genBound_quartetRates_pos`). -/
theorem lumpMargin_pos {σ : SpeciesTree X} {ρ : MSCRateField X} (hρ : ∀ D h, 0 < ρ D h)
    (hρm : ∀ D, Measurable (ρ D)) (hρi : ∀ D a b, IntervalIntegrable (ρ D) volume a b)
    {e : Fin 4 ↪ X} {bal : Bool} (hs : QuartetShape σ e bal) {p : ℝ} (hp : 0 < p) (lam : ℝ) :
    0 < lumpMargin σ ρ e bal p lam := by
  unfold lumpMargin
  split_ifs with hlam
  · exact mul_pos (by positivity) (genBound_quartetRates_pos (fun D h => (hρ D h).le) hρm hρi
      hs hlam fun h _ _ => hρ _ _)
  · exact one_pos

/-- The margin of a scheme of CASTER-pair is positive when the rates are. -/
theorem schemeMargin_pos {σ : SpeciesTree X} {ρ : MSCRateField X} (hρ : ∀ D h, 0 < ρ D h)
    (hρm : ∀ D, Measurable (ρ D)) (hρi : ∀ D a b, IntervalIntegrable (ρ D) volume a b)
    {e : Fin 4 ↪ X} {bal : Bool} (hs : QuartetShape σ e bal) {sc : PairScheme}
    (hsc : sc.IsCaster) : 0 < schemeMargin σ ρ e bal sc := by
  have hπ := (cons_isRateMatrix_of_isGTR (cons_isGTR_of_pairCaster hsc)).2.2.2.1
  have h := fun x y => add_pos (hπ x) (hπ y)
  exact lt_min (lumpMargin_pos hρ hρm hρi hs (mul_pos (h _ _) (h _ _)) _)
    (lt_min (lumpMargin_pos hρ hρm hρi hs (mul_pos (h _ _) (h _ _)) _)
      (lumpMargin_pos hρ hρm hρi hs (mul_pos (h _ _) (h _ _)) _))

/-- The margin of a random scheme and a random rate field depends measurably on the draw. -/
theorem measurable_schemeMargin {Ω' : Type*} [MeasurableSpace Ω'] {σ : SpeciesTree X}
    {ρ : Ω' → MSCRateField X} (hρm : ∀ D, Measurable fun p : Ω' × ℝ => ρ p.1 D p.2)
    {s : Ω' → PairScheme} (hπ : ∀ a, Measurable fun ω => (s ω).π a)
    (hQ : ∀ a b, Measurable fun ω => (s ω).Q a b) (e : Fin 4 ↪ X) (bal : Bool) :
    Measurable fun ω => schemeMargin σ (ρ ω) e bal (s ω) := by
  have hm : ∀ {p lam : Ω' → ℝ}, Measurable p → Measurable lam →
      Measurable fun ω => lumpMargin σ (ρ ω) e bal (p ω) (lam ω) := fun hp hlam =>
    Measurable.ite (measurableSet_lt measurable_const hlam)
      ((measurable_const.mul (hp.pow_const 2)).mul
        (measurable_genBound_quartetRates hρm e bal hlam)) measurable_const
  have h2 := fun x y => (hπ x).add (hπ y)
  have hq := fun x y z w => ((hQ .A x).add (hQ .A y)).add ((hQ z .A).add (hQ z w))
  exact (hm ((h2 _ _).mul (h2 _ _)) (hq _ _ _ _)).min
    ((hm ((h2 _ _).mul (h2 _ _)) (hq _ _ _ _)).min (hm ((h2 _ _).mul (h2 _ _)) (hq _ _ _ _)))

/-- **The excess of the true quartet tree for one draw of a scheme of CASTER-pair**: at least the
margin of the scheme (`schemeMargin`), by `gap_ge` with the lumping of its LM model. -/
theorem gap_scheme {σ : SpeciesTree X} {ρ : MSCRateField X} (hρ : ∀ D h, 0 < ρ D h)
    (hρm : ∀ D, Measurable (ρ D)) (hρi : ∀ D a b, IntervalIntegrable (ρ D) volume a b)
    {e : Fin 4 ↪ X} {bal : Bool} (hs : QuartetShape σ e bal) {R : ℝ} (hR : 0 ≤ R)
    {sc : PairScheme} (hsc : sc.IsCaster) {t : QTopo} (ht : t ≠ .ab_cd)
    {v : (Nucleotide × Nucleotide → Nucleotide × Nucleotide → Nucleotide × Nucleotide →
      Nucleotide × Nucleotide → ℝ) → Nucleotide × Nucleotide → Nucleotide × Nucleotide →
        Nucleotide × Nucleotide → Nucleotide × Nucleotide → ℝ}
    (hv : ∀ w (X Y : Fin 4 → Nucleotide), v w (X 0, Y 0) (X 1, Y 1) (X 2, Y 2) (X 3, Y 3) =
      w (X t.leaves.1, Y t.leaves.1) (X t.leaves.2.1, Y t.leaves.2.1)
        (X t.leaves.2.2.1, Y t.leaves.2.2.1) (X t.leaves.2.2.2, Y t.leaves.2.2.2)) :
    schemeMargin σ ρ e bal sc ≤
      ∫ a, ∑ x : X → Nucleotide × Nucleotide,
        treePatternProb a.1.1.2 (profileSuLength σ ρ a.1) sc.π sc.Q (fun b => (x b).1) *
          treePatternProb a.2.1.2 (profileSuLength σ ρ a.2) sc.π sc.Q (fun b => (x b).2) *
          (sc.w (x (e 0)) (x (e 1)) (x (e 2)) (x (e 3)) -
            v sc.w (x (e 0)) (x (e 1)) (x (e 2)) (x (e 3)))
        ∂pairLaw σ R := by
  obtain ⟨hQ, hπs, -, hπ⟩ := cons_isRateMatrix_of_isGTR (cons_isGTR_of_pairCaster hsc)
  have hB := abs_pairWeight_le hsc
  have hρ0 : ∀ D h, 0 ≤ ρ D h := fun D h => (hρ D h).le
  have hπ0 : ∀ x, 0 ≤ sc.π x := fun x => (hπ.1 x).le
  obtain ⟨α, β, γ, δ, ⟨hp, hQe, hwe⟩ | ⟨hp, hQe, hwe⟩ | ⟨hp, hQe, hwe⟩⟩ := hsc
  · have hlam := prop2_lm1LumpedRate_pos hp
    refine (min_le_left _ _).trans (le_of_eq_of_le ?_ (gap_ge hρ0 hρm hρi hs hR hQ hπs hπ0 hπ.2
      hp.1 (κ := classRY) (by rw [hQe]; exact (lemma1 (γ := γ) (δ := δ) hp.1).2.2.2.2.1)
      (sum_classRY sc.π) hlam.le (by rw [hwe]; rfl) hB ht (hv sc.w)))
    rw [lumpMargin, hQe, lumpRate1_lm1Rate hp, ite_eq_left hlam]
  · have hlam := prop2_lm1LumpedRate_pos hp
    refine ((min_le_right _ _).trans (min_le_left _ _)).trans (le_of_eq_of_le ?_
      (gap_ge hρ0 hρm hρi hs hR hQ hπs hπ0 hπ.2 hp.1 (κ := classWS)
        (by rw [hQe]; exact fun t => (lm23_lumpable (γ := γ) (δ := δ) hπ t).2.2.1)
        (sum_classWS sc.π) hlam.le (by rw [hwe]; rfl) hB ht (hv sc.w)))
    rw [lumpMargin, hQe, lumpRate2_lm2Rate hp, ite_eq_left hlam]
    rfl
  · have hlam := prop2_lm1LumpedRate_pos hp
    refine ((min_le_right _ _).trans (min_le_right _ _)).trans (le_of_eq_of_le ?_
      (gap_ge hρ0 hρm hρi hs hR hQ hπs hπ0 hπ.2 hp.1 (κ := classMK)
        (by rw [hQe]; exact fun t => (lm23_lumpable (γ := γ) (δ := δ) hπ t).2.2.2)
        (sum_classMK sc.π) hlam.le (by rw [hwe]; rfl) hB ht (hv sc.w)))
    rw [lumpMargin, hQe, lumpRate3_lm3Rate hp, ite_eq_left hlam]
    rfl

end Schemes

/-! ### Premise 3 for a pair of sites, uniform in the recombination rate -/

section Main

variable {X : Type} [Fintype X] [DecidableEq X] {Ω' : Type*} [MeasurableSpace Ω']

/-- **The rooted shape of a quartet of a binary species tree**: the quartet `e` on which `σ`
induces a quartet species tree is a caterpillar or a balanced tree with the cherry `e 0, e 1`. -/
theorem exists_quartetShape {σ : SpeciesTree X} {e : Fin 4 ↪ X} {S : QuartetSpeciesTree}
    (hS : S.IsInducedBy σ e) : ∃ bal, QuartetShape σ e bal := by
  have key : ∀ D : Finset (Fin 4), D ∈ S.clusters → ∃ A ∈ σ.clusters, ∀ i, e i ∈ A ↔ i ∈ D := by
    intro D hD
    obtain ⟨-, A, hA, hAD⟩ := (hS.mem_clusters D).1 hD
    refine ⟨A, hA, fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
    · have h : e i ∈ A ∩ univ.map e := mem_inter.2 ⟨hi, mem_map_of_mem e (mem_univ i)⟩
      rw [hAD] at h
      exact (mem_map' e).1 h
    · have h : e i ∈ D.map e := mem_map_of_mem e hi
      rw [← hAD] at h
      exact (mem_inter.1 h).1
  cases S with
  | caterpillar f y₀ la lb lc ld =>
    obtain ⟨A, hA, hAi⟩ := key {0, 1} (by simp [QuartetSpeciesTree.clusters])
    obtain ⟨B, hB, hBi⟩ := key {0, 1, 2} (by simp [QuartetSpeciesTree.clusters])
    refine ⟨false, ⟨A, hA, (hAi 0).2 (by decide), (hAi 1).2 (by decide),
      fun h => absurd ((hAi 2).1 h) (by decide), fun h => absurd ((hAi 3).1 h) (by decide)⟩, ?_⟩
    simp only [Bool.false_eq_true, ite_false]
    exact ⟨B, hB, (hBi 0).2 (by decide), (hBi 1).2 (by decide), (hBi 2).2 (by decide),
      fun h => absurd ((hBi 3).1 h) (by decide)⟩
  | balanced x₀ y₀ la lb lc ld =>
    obtain ⟨A, hA, hAi⟩ := key {0, 1} (by simp [QuartetSpeciesTree.clusters])
    obtain ⟨B, hB, hBi⟩ := key {2, 3} (by simp [QuartetSpeciesTree.clusters])
    refine ⟨true, ⟨A, hA, (hAi 0).2 (by decide), (hAi 1).2 (by decide),
      fun h => absurd ((hAi 2).1 h) (by decide), fun h => absurd ((hAi 3).1 h) (by decide)⟩, ?_⟩
    simp only [ite_true]
    exact ⟨B, hB, (hBi 2).2 (by decide), (hBi 3).2 (by decide),
      fun h => absurd ((hBi 0).1 h) (by decide), fun h => absurd ((hBi 1).1 h) (by decide)⟩

/-- The pattern law of a pair of sites, each on its own genealogy with the profile `p.1.1` or
`p.1.2`, with the parameters `p.2`. -/
def pairProfileProb (σ : SpeciesTree X) (ρ : Ω' → MSCRateField X) (s : Ω' → PairScheme)
    (p : (TreeProfile X × TreeProfile X) × Ω') (x : X → Nucleotide × Nucleotide) : ℝ :=
  treePatternProb p.1.1.1.2 (profileSuLength σ (ρ p.2) p.1.1) (s p.2).π (s p.2).Q
      (fun b => (x b).1) *
    treePatternProb p.1.2.1.2 (profileSuLength σ (ρ p.2) p.1.2) (s p.2).π (s p.2).Q
      (fun b => (x b).2)

/-- The pattern law of a pair of sites is a measurable function of the profiles of their
genealogies and of the parameters. -/
theorem measurable_pairProfileProb (σ : SpeciesTree X) {ν : Measure Ω'}
    {ρ : Ω' → MSCRateField X} {s : Ω' → PairScheme} (hρ : IsRateLaw ν ρ)
    (hπ : ∀ a, Measurable fun ω => (s ω).π a) (hQ : ∀ a b, Measurable fun ω => (s ω).Q a b)
    (x : X → Nucleotide × Nucleotide) :
    Measurable fun p => pairProfileProb σ ρ s p x := by
  have hv := fun y => measurable_profilePatternProb σ hρ.measurable (π := fun ω => (s ω).π)
    (Q := fun ω => (s ω).Q) hπ hQ y
  have h1 := (hv fun b => (x b).1).comp
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd :
      Measurable fun p : (TreeProfile X × TreeProfile X) × Ω' => (p.1.1, p.2))
  have h2 := (hv fun b => (x b).2).comp
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd :
      Measurable fun p : (TreeProfile X × TreeProfile X) × Ω' => (p.1.2, p.2))
  unfold Function.comp profilePatternProb at h1 h2
  exact h1.mul h2

/-- **The law of the data of a pair through the profiles, the parameters and the pattern**: an
integral against `pairUnitLaw` is one against the law of `((profiles, parameters), pattern)`. -/
theorem integral_pairUnitLaw (σ : SpeciesTree X) {ν : Measure Ω'} {ρ : Ω' → MSCRateField X}
    {s : Ω' → PairScheme} (hρ : IsRateLaw ν ρ) (hπ : ∀ a, Measurable fun ω => (s ω).π a)
    (hQ : ∀ a b, Measurable fun ω => (s ω).Q a b) (L : Measure (TreeProfile X × TreeProfile X))
    {F : Ω' × (X → Nucleotide × Nucleotide) → ℝ} (hF : Measurable F) :
    ∫ g, F g ∂(pairUnitLaw σ ν ρ s L) =
      ∫ g, F (g.1.2, g.2) ∂((L.prod ν).bind fun p =>
        (Measure.dirac p).prod (patternMeasure (pairProfileProb σ ρ s p))) := by
  have hK : Measurable fun p : (TreeProfile X × TreeProfile X) × Ω' =>
      (Measure.dirac p).prod (patternMeasure (pairProfileProb σ ρ s p)) :=
    measurable_dirac_prod_sum_dirac (measurable_pairProfileProb σ hρ hπ hQ)
  have hφ : Measurable fun g : ((TreeProfile X × TreeProfile X) × Ω') ×
      (X → Nucleotide × Nucleotide) => (g.1.2, g.2) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have hU : pairUnitLaw σ ν ρ s L = ((L.prod ν).bind fun p =>
      (Measure.dirac p).prod (patternMeasure (pairProfileProb σ ρ s p))).map
        fun g => (g.1.2, g.2) := by
    rw [Measure.map_bind hK.aemeasurable hφ.aemeasurable]
    unfold pairUnitLaw
    congr 1
    funext p
    rw [profilePairLaw, Measure.dirac_prod, Measure.dirac_prod,
      Measure.map_map hφ measurable_prodMk_left]
    rfl
  rw [hU, integral_map hφ.aemeasurable hF.aestronglyMeasurable]

/-- The genealogies of the first site of a pair have the law of the gene tree of the multispecies
coalescent. -/
theorem pairLaw_map_fst (σ : SpeciesTree X) {R : ℝ} (hR : 0 ≤ R) :
    (pairLaw σ R).map Prod.fst = (mscSourcesLaw X).map fun ω => (mscGeneTree σ ω).profile := by
  have := cons_nonempty_of_speciesTree σ
  have hgen : ∀ i : Fin 2, Measurable fun η : Finset X → ℕ → ℝ × ℝ =>
      (genealogy σ (fun _ => R) η i).profile :=
    fun i => (measurable_pi_apply i).comp (measurable_genealogy (σ := σ) (r := fun _ => R))
  rw [pairLaw, Measure.map_map measurable_fst ((hgen 0).prodMk (hgen 1))]
  exact (hudson_marginal σ (fun _ => hR) (0 : Fin 2)).map_eq

/-- The genealogies of the second site of a pair have the law of the gene tree of the multispecies
coalescent. -/
theorem pairLaw_map_snd (σ : SpeciesTree X) {R : ℝ} (hR : 0 ≤ R) :
    (pairLaw σ R).map Prod.snd = (mscSourcesLaw X).map fun ω => (mscGeneTree σ ω).profile := by
  have := cons_nonempty_of_speciesTree σ
  have hgen : ∀ i : Fin 2, Measurable fun η : Finset X → ℕ → ℝ × ℝ =>
      (genealogy σ (fun _ => R) η i).profile :=
    fun i => (measurable_pi_apply i).comp (measurable_genealogy (σ := σ) (r := fun _ => R))
  rw [pairLaw, Measure.map_map measurable_snd ((hgen 0).prodMk (hgen 1))]
  exact (hudson_marginal σ (fun _ => hR) (1 : Fin 2)).map_eq

/-- **Premise 3 against an alternative `r`**, uniform in the recombination rate: the expected
weight of the true quartet tree exceeds that of `r` by the mean over the parameters of the margin
of the scheme, capped at `1`. Through the profiles, the parameters and the pattern
(`integral_pairUnitLaw`), the excess is the integral of the excess on the genealogies
(`cons_integral_quartetWeight_sub`), and for each draw of the parameters it is at least the margin
of the scheme (`gap_scheme`). -/
theorem gap_main {σ : SpeciesTree X} {ν : Measure Ω'} {ρ : Ω' → MSCRateField X}
    {s : Ω' → PairScheme} (hρ : IsRateLaw ν ρ) (hs : IsPairSchemeLaw s) {e : Fin 4 ↪ X}
    {bal : Bool} (hsh : QuartetShape σ e bal) {R : ℝ} (hR : 0 ≤ R) {r : QuartetTree (Fin 4)}
    {t : QTopo} (ht : t ≠ .ab_cd)
    {v : (Nucleotide × Nucleotide → Nucleotide × Nucleotide → Nucleotide × Nucleotide →
      Nucleotide × Nucleotide → ℝ) → Nucleotide × Nucleotide → Nucleotide × Nucleotide →
        Nucleotide × Nucleotide → Nucleotide × Nucleotide → ℝ}
    (hrv : ∀ ω (m : X → Nucleotide × Nucleotide), quartetWeight (s ω).w (r.map e.injective) m =
      v (s ω).w (m (e 0)) (m (e 1)) (m (e 2)) (m (e 3)))
    (hv : ∀ w (X Y : Fin 4 → Nucleotide), v w (X 0, Y 0) (X 1, Y 1) (X 2, Y 2) (X 3, Y 3) =
      w (X t.leaves.1, Y t.leaves.1) (X t.leaves.2.1, Y t.leaves.2.1)
        (X t.leaves.2.2.1, Y t.leaves.2.2.1) (X t.leaves.2.2.2, Y t.leaves.2.2.2))
    (hvm : ∀ a b c d, Measurable fun ω => v (s ω).w a b c d)
    (hvb : ∀ ω a b c d, |v (s ω).w a b c d| ≤ 2) :
    ∫ g, quartetWeight (s g.1).w (r.map e.injective) g.2 ∂(pairUnitLaw σ ν ρ s (pairLaw σ R)) +
        ∫ ω, min (schemeMargin σ (ρ ω) e bal (s ω)) 1 ∂ν ≤
      ∫ g, quartetWeight (s g.1).w (quartetABCD.map e.injective) g.2
        ∂(pairUnitLaw σ ν ρ s (pairLaw σ R)) := by
  have := hρ.probability
  have := cons_nonempty_of_speciesTree σ
  have hgen : ∀ i : Fin 2, Measurable fun η : Finset X → ℕ → ℝ × ℝ =>
      (genealogy σ (fun _ => R) η i).profile :=
    fun i => (measurable_pi_apply i).comp (measurable_genealogy (σ := σ) (r := fun _ => R))
  have : IsProbabilityMeasure (pairLaw σ R) := by
    unfold pairLaw
    infer_instance
  have hρm : ∀ ω D, Measurable (ρ ω D) := fun ω D =>
    (hρ.measurable D).comp measurable_prodMk_left
  have hP := measurable_pairProfileProb σ hρ hs.measurable_π hs.measurable_Q
  -- the pattern law is almost surely a probability law
  have hPP := ae_profilePatternProb σ hρ (fun ω => cons_isGTR_of_pairCaster (hs.caster ω))
    hs.measurable_π hs.measurable_Q
  have hp₁ : MeasurePreserving
      (fun a : (TreeProfile X × TreeProfile X) × Ω' => (a.1.1, a.2)) ((pairLaw σ R).prod ν)
      (((mscSourcesLaw X).map fun ω => (mscGeneTree σ ω).profile).prod ν) :=
    MeasurePreserving.prod ⟨measurable_fst, pairLaw_map_fst σ hR⟩ (MeasurePreserving.id ν)
  have hp₂ : MeasurePreserving
      (fun a : (TreeProfile X × TreeProfile X) × Ω' => (a.1.2, a.2)) ((pairLaw σ R).prod ν)
      (((mscSourcesLaw X).map fun ω => (mscGeneTree σ ω).profile).prod ν) :=
    MeasurePreserving.prod ⟨measurable_snd, pairLaw_map_snd σ hR⟩ (MeasurePreserving.id ν)
  have hP01 : ∀ᵐ p ∂(pairLaw σ R).prod ν,
      (∀ x, 0 ≤ pairProfileProb σ ρ s p x) ∧ ∑ x, pairProfileProb σ ρ s p x = 1 := by
    filter_upwards [hp₁.quasiMeasurePreserving.ae hPP, hp₂.quasiMeasurePreserving.ae hPP]
      with p h₁ h₂
    simp only [profilePatternProb] at h₁ h₂
    refine ⟨fun x => mul_nonneg (h₁.1 _) (h₂.1 _), ?_⟩
    unfold pairProfileProb
    rw [Fintype.sum_equiv
      (Equiv.arrowProdEquivProdArrow X (fun _ => Nucleotide) (fun _ => Nucleotide))
      (fun x => treePatternProb p.1.1.1.2 (profileSuLength σ (ρ p.2) p.1.1) (s p.2).π (s p.2).Q
          (fun b => (x b).1) *
        treePatternProb p.1.2.1.2 (profileSuLength σ (ρ p.2) p.1.2) (s p.2).π (s p.2).Q
          (fun b => (x b).2))
      (fun y => treePatternProb p.1.1.1.2 (profileSuLength σ (ρ p.2) p.1.1) (s p.2).π (s p.2).Q
          y.1 *
        treePatternProb p.1.2.1.2 (profileSuLength σ (ρ p.2) p.1.2) (s p.2).π (s p.2).Q y.2)
      (fun x => rfl), Fintype.sum_prod_type, ← sum_mul_sum, h₁.2, h₂.2, one_mul]
  -- the excess as an integral over the profiles and the parameters
  have hF : ∀ q' : QuartetTree X, Measurable fun g : Ω' × (X → Nucleotide × Nucleotide) =>
      quartetWeight (s g.1).w q' g.2 := fun q' =>
    measurable_from_prod_countable_left fun m => measurable_quartetWeight_param hs.measurable_w q' m
  rw [integral_pairUnitLaw σ hρ hs.measurable_π hs.measurable_Q _ (hF _),
    integral_pairUnitLaw σ hρ hs.measurable_π hs.measurable_Q _ (hF _)]
  have key := cons_integral_quartetWeight_sub (μ := (pairLaw σ R).prod ν)
    (P := pairProfileProb σ ρ s) hP (hP01.mono fun p h => h.1) (hP01.mono fun p h => h.2)
    (fun ω => isQuartetSymmetric_pairWeight (hs.caster ω)) hs.measurable_w (B := 2)
    (by norm_num) (fun ω => abs_pairWeight_le (hs.caster ω)) e hrv
  set G : (TreeProfile X × TreeProfile X) × Ω' → ℝ := fun p => ∑ x, pairProfileProb σ ρ s p x *
    ((s p.2).w (x (e 0)) (x (e 1)) (x (e 2)) (x (e 3)) -
      v (s p.2).w (x (e 0)) (x (e 1)) (x (e 2)) (x (e 3)))
  have hGm : Measurable G := Finset.measurable_sum _ fun x _ => (hP x).mul
    (((hs.measurable_w _ _ _ _).comp measurable_snd).sub ((hvm _ _ _ _).comp measurable_snd))
  have hGi : Integrable G ((pairLaw σ R).prod ν) := by
    refine Integrable.of_bound hGm.aestronglyMeasurable 4 ?_
    filter_upwards [hP01] with p hp
    rw [Real.norm_eq_abs]
    calc _ ≤ ∑ x, |pairProfileProb σ ρ s p x * ((s p.2).w (x (e 0)) (x (e 1)) (x (e 2)) (x (e 3)) -
          v (s p.2).w (x (e 0)) (x (e 1)) (x (e 2)) (x (e 3)))| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ x, pairProfileProb σ ρ s p x * 4 := by
          refine sum_le_sum fun x _ => ?_
          rw [abs_mul, abs_of_nonneg (hp.1 x)]
          refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (hp.1 x)
          linarith [abs_pairWeight_le (hs.caster p.2) (x (e 0)) (x (e 1)) (x (e 2)) (x (e 3)),
            hvb p.2 (x (e 0)) (x (e 1)) (x (e 2)) (x (e 3))]
      _ = 4 := by rw [← sum_mul, hp.2, one_mul]
  rw [integral_prod_symm _ hGi] at key
  have hmin : Integrable (fun ω => min (schemeMargin σ (ρ ω) e bal (s ω)) 1) ν := by
    refine Integrable.of_bound (((measurable_schemeMargin hρ.measurable hs.measurable_π
      hs.measurable_Q e bal).min measurable_const).aestronglyMeasurable) 1
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (lt_min (schemeMargin_pos (hρ.pos ω) (hρm ω)
      (hρ.intervalIntegrable ω) hsh (hs.caster ω)) one_pos)]
    exact min_le_right _ _
  have hmono := integral_mono hmin hGi.integral_prod_right fun ω =>
    (min_le_left _ _).trans (gap_scheme (hρ.pos ω) (hρm ω) (hρ.intervalIntegrable ω) hsh hR
      (hs.caster ω) ht (hv := hv))
  linarith

/-- **Premise 3 for a pair of sites under the Hudson coalescent, uniform in the recombination
rate** (`supp:hudson`): for a quartet tree `q` of the binary species tree `σ` and an alternative
`t`, the expected weight of `q` for a pair of sites with recombination rate `R` between them,
sharing their parameters drawn from `ν`, exceeds that of `t` by a margin `η > 0` that does not
depend on `R ≥ 0`. -/
theorem premise3_pairLaw {σ : SpeciesTree X} (hσ : σ.IsBinary) {ν : Measure Ω'}
    {ρ : Ω' → MSCRateField X} {s : Ω' → PairScheme} (hρ : IsRateLaw ν ρ) (hs : IsPairSchemeLaw s)
    (q t : QuartetTree X) (hq : Displays (unroot σ.clusters) q) (ht : t ∈ q.alternatives) :
    ∃ η > 0, ∀ R : ℝ, 0 ≤ R →
      ∫ g, quartetWeight (s g.1).w t g.2 ∂(pairUnitLaw σ ν ρ s (pairLaw σ R)) + η ≤
        ∫ g, quartetWeight (s g.1).w q g.2 ∂(pairUnitLaw σ ν ρ s (pairLaw σ R)) := by
  have := hρ.probability
  obtain ⟨e, S, rfl, hS⟩ := exists_isInducedBy σ hσ hq
  obtain ⟨bal, hsh⟩ := exists_quartetShape hS
  have hρm : ∀ ω D, Measurable (ρ ω D) := fun ω D =>
    (hρ.measurable D).comp measurable_prodMk_left
  refine ⟨∫ ω, min (schemeMargin σ (ρ ω) e bal (s ω)) 1 ∂ν,
    integral_min_one_pos (measurable_schemeMargin hρ.measurable hs.measurable_π hs.measurable_Q
      e bal) (fun ω => schemeMargin_pos (hρ.pos ω) (hρm ω) (hρ.intervalIntegrable ω) hsh
        (hs.caster ω)), fun R hR => ?_⟩
  rw [alternatives_map_quartetABCD, mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl
  · exact gap_main hρ hs hsh hR (t := .ac_bd) (by decide) (v := toACBD)
      (fun ω m => cons_quartetWeight_map (isQuartetSymmetric_pairWeight (hs.caster ω)) e
        quartetACBD_val (by decide) m) (fun w X Y => rfl)
      (fun a b c d => hs.measurable_w a c b d)
      (fun ω a b c d => abs_pairWeight_le (hs.caster ω) a c b d)
  · exact gap_main hρ hs hsh hR (t := .ad_bc) (by decide) (v := toADBC)
      (fun ω m => cons_quartetWeight_map (isQuartetSymmetric_pairWeight (hs.caster ω)) e
        quartetADBC_val (by decide) m) (fun w X Y => rfl)
      (fun a b c d => hs.measurable_w a d b c)
      (fun ω a b c d => abs_pairWeight_le (hs.caster ω) a d b c)

end Main

/-! ### Consistency -/

variable {X : Type} [Fintype X] [DecidableEq X] {Ω' : Type*} [MeasurableSpace Ω']

/-- **CASTER-pair is consistent under the coalescent with recombination** (`supp:hudson`). On a
binary species tree `σ`, take a genome of `k` pairs of adjacent sites, with genealogies from the
multispecies coalescent with recombination: any rates `r (2 j) ≥ 0` inside the pairs, so that the
two sites of a pair may recombine at any rate, and rates between consecutive pairs bounded below,
`r (2 j + 1) ≥ r₀ > 0`. The two sites of a pair share one substitution process: each pair draws
one parameter, its rate field and its scheme, shared by its two sites, the parameters of the pairs
independent and identically distributed with law `ν`; given its genealogies and its parameter, the
two sites of a pair evolve independently, each on its own genealogy. The rate fields are those that
Theorem 1 allows (`IsRateLaw`: positive, locally integrable along each branch, measurable in the
draw), and the schemes are CASTER-pair's LM models with their weights (`IsPairSchemeLaw`). Then the
probability that the unrooted species tree is the only binary tree that maximizes CASTER-pair's
score over the `k` pairs tends to one as `k` grows. -/
theorem caster_pair_consistent_hudson_full {σ : SpeciesTree X} (hσ : σ.IsBinary)
    {r : ℕ → ℝ} (hr : ∀ b, 0 ≤ r b) {r₀ : ℝ} (hr₀ : 0 < r₀) (hrb : ∀ j, r₀ ≤ r (2 * j + 1))
    {ν : Measure Ω'} {ρ : Ω' → MSCRateField X} {s : Ω' → PairScheme} (hρ : IsRateLaw ν ρ)
    (hs : IsPairSchemeLaw s) :
    Tendsto (fun k => hudsonPairGenomeLaw σ r ν ρ s k {g | IsUniqueMax (fun T => ∑ i : Fin k,
        quartetSupport (fun q => quartetWeight (s (g i).1).w q (g i).2) T) (unroot σ.clusters)})
      atTop (𝓝 1) :=
  caster_pair_consistent_hudson_pairLaw hσ hr hr₀ hrb hρ
    (fun ω => cons_isGTR_of_pairCaster (hs.caster ω)) hs.measurable_π hs.measurable_Q
    hs.measurable_w (fun ω => abs_pairWeight_le (hs.caster ω)) (premise3_pairLaw hσ hρ hs)

end Caster.Hudson
