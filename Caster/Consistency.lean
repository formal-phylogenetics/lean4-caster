module

public import Caster.Prop2
public import Caster.ConsistencyAux
public import Caster.Measurability
public import Wastral.Length.MSCTimes.VariableLaw
public import Mathlib.Probability.ProductMeasure
public import Caster.External.Astral.Quartet

/-!
# Proposition 1 and Theorem 1: statistical consistency

Zhang, Nielsen, Mirarab (2025), supplementary "Proof of Theorem 1": Proposition 1 (eq. S16),
Theorem 1 and its proof (premises 1-3, eq. S14-S15), and Remark 2.

**The model** ("Models and notations", supplementary p. S2-S3). The species tree is a binary
`Phylogenetics.SpeciesTree X`, with its branch lengths in coalescent units (CU). The gene tree of a
gene is drawn from the multispecies coalescent with coalescence times of `Phylogenetics`
(`Phylogenetics.mscGeneTree`, its sources drawn from `Phylogenetics.mscSourcesLaw`). The
substitution rates of the gene, which may vary across genes, across the branches of the species
tree and along each branch, form a rate field `ρ` of lean4-wastral (`Wastral.MSCRateField`:
substitutions per CU on the branch above each species node, at each height); the length of each
edge of the gene tree in substitution units (SU) is the integral of the rate along its lineage
(`Wastral.mscSuGeneTree`). A site then evolves on the
gene tree from the equilibrium frequencies `π` of the gene with its rate matrix `Q`
(`sitePatternProb`); under CASTER-pair, two sites evolve independently on the same gene tree.
The paper's population sizes `N_e(t)` and rates `μ_e(t)` in absolute time enter only through the CU
lengths `∫ 1/N_e` and the SU lengths `∫ μ_e`, which is how they enter here.

**The data.** Gene `i` carries its parameters (the scheme: `π`, `Q` and the weights, which depend
on `π`; and the rate field) and its pattern; the genes are independent and identically
distributed, their parameters drawn from a law `ν` (Remark 2). CASTER's score of a candidate tree is
the sum, over the genes and over its quartet trees, of the weights (Eq. 1).

* `sitePatternProb`, `pairPatternProb`: the pattern law on a gene tree with SU lengths.
* `SiteScheme`, `PairScheme`, `SiteScheme.IsCaster`, `PairScheme.IsCaster`.
* `IsRateLaw`, `IsSiteSchemeLaw`, `IsPairSchemeLaw`: the conditions of Remark 2 on the law of the
  parameters of a gene.
* `prop1_site`, `prop1_pair` (`prop1`): on a four-taxon species tree with topology `ab|cd` (the
  caterpillar or the balanced tree of `Wastral.QuartetSpeciesTree`, the two cases of the proof),
  for every gene, the expected weight of `ab|cd` is larger than those of `ac|bd` and `ad|bc`, which
  are equal.
* `theorem1_site`, `theorem1_pair` (`thm1`): with independent, identically distributed genes,
  the probability that the unrooted species tree is the only binary tree of largest score tends
  to one as the number of genes grows.

**Proofs.**

* On one gene tree, by the pulley principle (`Phylogenetics.treePatternProb_quartet`) and
  Proposition 2, the excess of the expected weight of `ab|cd` over that of `ac|bd`, and of `ac|bd`
  over that of `ad|bc`, are functions of the cherry lengths `S₁, S₂, S₃` of `ab|cd`, `ac|bd`,
  `ad|bc` (`cons_givenTree_gaps`): on the topology `ab|cd`, `S₁` is the total length of the four
  pendant edges and `S₂ = S₃` exceed it by twice the length of the internal edge.
* Proposition 1 (supplementary p. S27-S34, `cons_prop1_four`). On deep coalescence, exchanging `b`
  and `c` in the choices of the coalescing pairs (lean4-wastral's `catSwapBC`, `balSwapBC`), a
  measure-preserving involution of the sources, exchanges `S₁` and `S₂`
  (`cons_cherries_catSwapBC`, `cons_cherries_balSwapBC`): the first excess has integral zero
  there. Exchanging `a` and `b` (`catSwapAB`, `balSwapAB`) exchanges `S₂` and `S₃` on all the
  histories: the second excess has integral zero. Without deep coalescence, an event of positive
  probability, the gene tree has the topology `ab|cd` with a positive internal branch
  (`cons_cherries_cat_shallow`, `cons_cherries_bal_shallow`), and the first excess is positive.
* Premise 3 on `n` taxa (`premise3_site`, `premise3_pair`, from `cons_premise3_core`), which the
  paper says "is formally stated in Proposition 1". Summing the pattern law over the other taxa
  (`Phylogenetics.treePatternProb_marginal`) gives the law on the induced tree, whose cherry
  lengths are those of the induced timed tree with the induced rate field
  (`cons_cherryLength_restrictQuartet`); by lean4-wastral's `marginal_quartet` the excess has the
  law of the excess on the induced quartet species tree, whose expectation is positive by
  Proposition 1 (`prop1_site`, `prop1_pair`) for each draw of the parameters.
* Theorem 1: `consistent_of_quartetGaps` (eq. S14-S15) with premise 2 (`weights_bounded`) and
  premise 3, the genes independent and identically distributed under `Measure.infinitePi`; the law
  of the data of one gene is a probability law since the pattern law on a tree sums to one
  (`cons_treePatternProb_sum`).
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory Filter Topology Phylogenetics
  Phylogenetics.Nucleotide Wastral
open scoped Classical ENNReal

namespace Phylogenetics.Nucleotide

instance : MeasurableSpace Nucleotide := ⊤

instance : MeasurableSingletonClass Nucleotide := ⟨fun _ => trivial⟩

end Phylogenetics.Nucleotide

namespace Caster

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### Patterns on a gene tree -/

/-- The law of the site pattern on a gene tree with its SU lengths: the site starts at the root
from `π` and evolves with the rate matrix `Q` along each edge (supplementary p. S3). -/
def sitePatternProb (G : GeneTreeData X) (π : Nucleotide → ℝ) (Q : Matrix Nucleotide Nucleotide ℝ)
    (x : X → Nucleotide) : ℝ :=
  treePatternProb G.tree.clusters G.len π Q x

/-- The law of a pair of sites evolving independently on the gene tree (CASTER-pair). -/
def pairPatternProb (G : GeneTreeData X) (π : Nucleotide → ℝ) (Q : Matrix Nucleotide Nucleotide ℝ)
    (x : X → Nucleotide × Nucleotide) : ℝ :=
  treePairProb G.tree.clusters G.len π Q x

/-! ### Schemes -/

/-- The model of one gene for single sites, with its weights. -/
structure SiteScheme where
  /-- The equilibrium frequencies. -/
  π : Nucleotide → ℝ
  /-- The rate matrix. -/
  Q : Matrix Nucleotide Nucleotide ℝ
  /-- The weights for the topology `ab|cd`. -/
  w : Nucleotide → Nucleotide → Nucleotide → Nucleotide → ℝ

/-- The model of one gene for pairs of sites, with its weights. -/
structure PairScheme where
  /-- The equilibrium frequencies. -/
  π : Nucleotide → ℝ
  /-- The rate matrix. -/
  Q : Matrix Nucleotide Nucleotide ℝ
  /-- The weights for the topology `ab|cd`. -/
  w : Nucleotide × Nucleotide → Nucleotide × Nucleotide → Nucleotide × Nucleotide →
    Nucleotide × Nucleotide → ℝ

/-- **CASTER-site's schemes**: JC69 with the weights of Fig. 1C, or F84 with positive
frequencies, `κ ≥ 0`, and the weights of eq. S31. -/
def SiteScheme.IsCaster (s : SiteScheme) : Prop :=
  (s.π = uniformFreq ∧ s.Q = jc69Rate ∧ s.w = jcWeight) ∨
    ∃ κ, 0 ≤ κ ∧ IsPosDist s.π ∧ s.Q = f84Rate s.π κ ∧ s.w = f84Weight s.π

/-- **CASTER-pair's schemes**: LM1, LM2 or LM3 with admissible parameters and the weights of
fig. S2. -/
def PairScheme.IsCaster (s : PairScheme) : Prop :=
  ∃ α β γ δ,
    (IsLM1Param s.π α β γ δ ∧ s.Q = lm1Rate s.π α β γ δ ∧ s.w = lm1Weight s.π) ∨
    (IsLM1Param (s.π ∘ swapGT) α β γ δ ∧ s.Q = lm2Rate s.π α β γ δ ∧ s.w = lm2Weight s.π) ∨
    (IsLM1Param (s.π ∘ swapGC) α β γ δ ∧ s.Q = lm3Rate s.π α β γ δ ∧ s.w = lm3Weight s.π)

/-- A rate field of a gene on a four-taxon species tree that the theory allows (Remark 2): positive
rates, locally integrable along each branch. -/
structure IsQuartetRate (ρ : RateField) : Prop where
  pos : ∀ D h, 0 < ρ D h
  intervalIntegrable : ∀ D a b, IntervalIntegrable (ρ D) volume a b

/-! ### Expected weights on one gene tree with four taxa -/

section Four

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- The length of the path between the taxa of `P` in the rooted tree with clusters `H` and
lengths `len`: the sum of the lengths of the edges above the clusters separating them. -/
def cons_pathLength (H : Finset (Finset Y)) (len : Finset Y → ℝ) (P : Finset Y) : ℝ :=
  ∑ C ∈ (H.erase univ).filter (fun C => (C ∩ P).card = 1), len C

omit [Fintype Y] in
theorem cons_card_inter_pair (C : Finset Y) {x y : Y} (hxy : x ≠ y) :
    (C ∩ {x, y}).card = (if x ∈ C then 1 else 0) + (if y ∈ C then 1 else 0) := by
  have : C ∩ {x, y} = ({x, y} : Finset Y).filter (· ∈ C) := by
    ext z; simp only [mem_inter, mem_filter]; tauto
  rw [this, card_filter, sum_pair hxy]

variable {a b c d : Y}

theorem cons_forall_four (hX : (univ : Finset Y) = {a, b, c, d}) {P : Y → Prop} :
    (∀ z, P z) ↔ P a ∧ P b ∧ P c ∧ P d := by
  constructor
  · intro h; exact ⟨h a, h b, h c, h d⟩
  · rintro ⟨ha, hb, hc, hd⟩ z
    have hz : z ∈ (univ : Finset Y) := mem_univ z
    rw [hX] at hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption

omit [Fintype Y] [DecidableEq Y] in
theorem cons_nodup_four (hd : [a, b, c, d].Nodup) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
  obtain ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd, -⟩ := hd
  exact ⟨hab, hac, had, hbc, hbd, hcd⟩

theorem cons_eq_iff_four (hX : (univ : Finset Y) = {a, b, c, d}) (C D : Finset Y) :
    C = D ↔ ((a ∈ C ↔ a ∈ D) ∧ (b ∈ C ↔ b ∈ D) ∧ (c ∈ C ↔ c ∈ D) ∧ (d ∈ C ↔ d ∈ D)) := by
  rw [Finset.ext_iff]; exact cons_forall_four hX

theorem cons_subset_iff_four (hX : (univ : Finset Y) = {a, b, c, d}) (C D : Finset Y) :
    C ⊆ D ↔ ((a ∈ C → a ∈ D) ∧ (b ∈ C → b ∈ D) ∧ (c ∈ C → c ∈ D) ∧ (d ∈ C → d ∈ D)) := by
  rw [Finset.subset_iff]; exact cons_forall_four hX (P := fun z => z ∈ C → z ∈ D)

set_option maxHeartbeats 1000000 in
/-- The coefficient of the edge above `C` in the cherry lengths and in the unrooted lengths of a
tree on four taxa with unrooted topology `ab|cd`. -/
theorem cons_coeff_quartet (hX : (univ : Finset Y) = {a, b, c, d}) (hd : [a, b, c, d].Nodup)
    (C : Finset Y) (hne : C.Nonempty) (hnu : C ≠ univ)
    (hcomp : C ⊆ {a, b} ∨ C ⊆ {c, d} ∨ {a, b} ⊆ C ∨ {c, d} ⊆ C) (l : ℝ) :
    (if (C ∩ {a, b}).card = 1 then l else 0) + (if (C ∩ {c, d}).card = 1 then l else 0) =
      (if C = {a} ∨ C = {a}ᶜ then l else 0) + (if C = {b} ∨ C = {b}ᶜ then l else 0) +
        (if C = {c} ∨ C = {c}ᶜ then l else 0) + (if C = {d} ∨ C = {d}ᶜ then l else 0) ∧
    (if (C ∩ {a, c}).card = 1 then l else 0) + (if (C ∩ {b, d}).card = 1 then l else 0) =
      (if C = {a} ∨ C = {a}ᶜ then l else 0) + (if C = {b} ∨ C = {b}ᶜ then l else 0) +
        (if C = {c} ∨ C = {c}ᶜ then l else 0) + (if C = {d} ∨ C = {d}ᶜ then l else 0) +
        2 * (if C = {a, b} ∨ C = ({a, b} : Finset Y)ᶜ then l else 0) ∧
    (if (C ∩ {a, d}).card = 1 then l else 0) + (if (C ∩ {b, c}).card = 1 then l else 0) =
      (if C = {a} ∨ C = {a}ᶜ then l else 0) + (if C = {b} ∨ C = {b}ᶜ then l else 0) +
        (if C = {c} ∨ C = {c}ᶜ then l else 0) + (if C = {d} ∨ C = {d}ᶜ then l else 0) +
        2 * (if C = {a, b} ∨ C = ({a, b} : Finset Y)ᶜ then l else 0) := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := cons_nodup_four hd
  have hne' : a ∈ C ∨ b ∈ C ∨ c ∈ C ∨ d ∈ C := by
    obtain ⟨z, hz⟩ := hne
    have : z ∈ (univ : Finset Y) := mem_univ z
    rw [hX] at this
    simp only [mem_insert, mem_singleton] at this
    rcases this with rfl | rfl | rfl | rfl <;> tauto
  have hnu' : ¬ (a ∈ C ∧ b ∈ C ∧ c ∈ C ∧ d ∈ C) := by
    intro h
    apply hnu
    rw [Finset.eq_univ_iff_forall, cons_forall_four hX]
    exact h
  rw [cons_subset_iff_four hX C, cons_subset_iff_four hX C, cons_subset_iff_four hX _ C,
    cons_subset_iff_four hX _ C] at hcomp
  rw [cons_card_inter_pair C hab, cons_card_inter_pair C hcd, cons_card_inter_pair C hac,
    cons_card_inter_pair C hbd, cons_card_inter_pair C had, cons_card_inter_pair C hbc]
  simp only [cons_eq_iff_four hX C]
  simp only [mem_insert, mem_singleton, mem_compl, hab, hac, had, hbc, hbd, hcd, hab.symm,
    hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm, or_false, not_false_eq_true,
    or_true, not_true_eq_false, iff_true, iff_false, true_implies, false_implies,
    and_true, true_and] at hcomp ⊢
  by_cases ha : a ∈ C <;> by_cases hb : b ∈ C <;> by_cases hc : c ∈ C <;> by_cases hd' : d ∈ C <;>
    simp only [ha, hb, hc, hd', and_true, and_false, or_true,
      or_false, not_true_eq_false, not_false_eq_true, ite_true, ite_false,
      implies_true, imp_false, and_self]
      at hcomp hne' hnu' ⊢ <;>
    norm_num <;> ring

theorem cons_pathLength_eq_sum (H : Finset (Finset Y)) (len : Finset Y → ℝ) (P : Finset Y) :
    cons_pathLength H len P = ∑ C ∈ H.erase univ, if (C ∩ P).card = 1 then len C else 0 := by
  rw [cons_pathLength, sum_filter]

theorem cons_unrootedLen_eq_sum (H : Finset (Finset Y)) (len : Finset Y → ℝ) (A : Finset Y) :
    unrootedLen H len A = ∑ C ∈ H.erase univ, if C = A ∨ C = Aᶜ then len C else 0 := by
  rw [unrootedLen, ← sum_filter]
  congr 1
  ext C
  simp only [mem_filter, mem_erase]
  tauto

/-- **The cherry lengths of a rooted binary tree on four taxa** with unrooted topology `ab|cd`:
`l(a, b) + l(c, d)` is the total length of the four pendant edges of the unrooted tree, and
`l(a, c) + l(b, d) = l(a, d) + l(b, c)` exceeds it by twice the length of its internal edge. -/
theorem cons_pathLength_quartet (hX : (univ : Finset Y) = {a, b, c, d}) (hd : [a, b, c, d].Nodup)
    {H : Finset (Finset Y)} (hH : IsHierarchy H) (hab : ({a, b} : Finset Y) ∈ unroot H)
    (len : Finset Y → ℝ) :
    cons_pathLength H len {a, b} + cons_pathLength H len {c, d} =
      unrootedLen H len {a} + unrootedLen H len {b} + unrootedLen H len {c} +
        unrootedLen H len {d} ∧
    cons_pathLength H len {a, c} + cons_pathLength H len {b, d} =
      unrootedLen H len {a} + unrootedLen H len {b} + unrootedLen H len {c} +
        unrootedLen H len {d} + 2 * unrootedLen H len {a, b} ∧
    cons_pathLength H len {a, d} + cons_pathLength H len {b, c} =
      unrootedLen H len {a} + unrootedLen H len {b} + unrootedLen H len {c} +
        unrootedLen H len {d} + 2 * unrootedLen H len {a, b} := by
  obtain ⟨hab', hac, had, hbc, hbd, hcd⟩ := cons_nodup_four hd
  have hcd' : ({a, b} : Finset Y)ᶜ = {c, d} := by
    rw [cons_eq_iff_four hX]
    simp [hab', hac, had, hbc, hbd, hcd, hab'.symm, hac.symm, had.symm, hbc.symm, hbd.symm,
      hcd.symm]
  have hcompat : ∀ C ∈ H, C ⊆ {a, b} ∨ C ⊆ {c, d} ∨ {a, b} ⊆ C ∨ {c, d} ⊆ C := by
    intro C hC
    rcases mem_unroot.1 hab with ⟨h1, -⟩ | ⟨h1, -⟩
    · rcases hH.2.2.2 C hC _ h1 with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl (hcd' ▸ subset_compl_iff_disjoint_right.2 h))
    · rw [hcd'] at h1
      rcases hH.2.2.2 C hC _ h1 with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr h))
      · have : C ⊆ ({c, d} : Finset Y)ᶜ := subset_compl_iff_disjoint_right.2 h
        rw [← hcd', compl_compl] at this
        exact Or.inl this
  have hcoef := fun C (hC : C ∈ H.erase univ) =>
    cons_coeff_quartet hX hd C (hH.2.2.1 C (mem_of_mem_erase hC)) (ne_of_mem_erase hC)
      (hcompat C (mem_of_mem_erase hC)) (len C)
  simp only [cons_pathLength_eq_sum, cons_unrootedLen_eq_sum, ← sum_add_distrib, mul_sum]
  refine ⟨sum_congr rfl fun C hC => (hcoef C hC).1, sum_congr rfl fun C hC => (hcoef C hC).2.1,
    sum_congr rfl fun C hC => (hcoef C hC).2.2⟩

/-- A sum over the patterns on four taxa is a sum over the states of the four. -/
theorem cons_sum_four {β : Type*} [Fintype β] (hX : (univ : Finset Y) = {a, b, c, d})
    (hd : [a, b, c, d].Nodup) (f : β → β → β → β → ℝ) :
    ∑ x : Y → β, f (x a) (x b) (x c) (x d) = ∑ p, ∑ q, ∑ r, ∑ t, f p q r t := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := cons_nodup_four hd
  let e : (Y → β) ≃ β × β × β × β :=
    { toFun := fun x => (x a, x b, x c, x d)
      invFun := fun p y => if y = a then p.1 else if y = b then p.2.1 else if y = c then p.2.2.1
        else p.2.2.2
      left_inv := by
        intro x
        funext y
        have hy : y ∈ (univ : Finset Y) := mem_univ y
        rw [hX] at hy
        simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl <;>
          simp [hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm,
            hcd.symm]
      right_inv := by
        intro p
        simp [hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm,
          hcd.symm] }
  refine (Fintype.sum_equiv e (fun x => f (x a) (x b) (x c) (x d))
    (fun p => f p.1 p.2.1 p.2.2.1 p.2.2.2) (fun x => rfl)).trans ?_
  simp only [Fintype.sum_prod_type]

/-- The excess of the expected weight of `ab|cd` over that of `ac|bd` on a tree on four taxa with
cherry lengths `S = (S₁, S₂, S₃)` (of `ab|cd`, `ac|bd`, `ad|bc`), when Proposition 2 holds with
the excess `F`: `F(S₁, (S₂ - S₁)/2)` on the topology `ab|cd` (then `S₂ = S₃`),
`-F(S₂, (S₁ - S₂)/2)` on `ac|bd` (then `S₁ = S₃`), `0` on `ad|bc`. -/
def cons_gapAB (F : ℝ → ℝ → ℝ) (S : ℝ × ℝ × ℝ) : ℝ :=
  (if S.2.1 = S.2.2 then F S.1 ((S.2.1 - S.1) / 2) else 0) -
    (if S.1 = S.2.2 then F S.2.1 ((S.1 - S.2.1) / 2) else 0)

/-- The excess of the expected weight of `ac|bd` over that of `ad|bc`. -/
def cons_gapAC (F : ℝ → ℝ → ℝ) (S : ℝ × ℝ × ℝ) : ℝ :=
  (if S.1 = S.2.2 then F S.2.1 ((S.1 - S.2.1) / 2) else 0) -
    (if S.1 = S.2.1 then F S.2.2 ((S.1 - S.2.2) / 2) else 0)

theorem cons_gapAB_swap (F : ℝ → ℝ → ℝ) (S₁ S₂ S₃ : ℝ) :
    cons_gapAB F (S₂, S₁, S₃) = -cons_gapAB F (S₁, S₂, S₃) := by
  simp only [cons_gapAB]; ring

theorem cons_gapAC_swap (F : ℝ → ℝ → ℝ) (S₁ S₂ S₃ : ℝ) :
    cons_gapAC F (S₁, S₃, S₂) = -cons_gapAC F (S₁, S₂, S₃) := by
  simp only [cons_gapAC]; ring

theorem cons_gapAB_pos {F : ℝ → ℝ → ℝ} (hF : ∀ L x, 0 < x → 0 < F L x) {S₁ S₂ S₃ : ℝ}
    (h12 : S₁ < S₂) (h23 : S₂ = S₃) : 0 < cons_gapAB F (S₁, S₂, S₃) := by
  simp only [cons_gapAB, h23, ite_true, (h12.trans_eq h23).ne, ite_false, sub_zero]
  exact hF _ _ (by linarith)

/-- The expected weight of a quartet tree with weights `v` (for `ab|cd`, read at `a, b, c, d`)
under the pattern law `law` on the tree `H` with lengths `len`. -/
def cons_givenTree {β : Type*} [Fintype β] (law : Finset (Finset Y) → (Finset Y → ℝ) → (Y → β) → ℝ)
    (H : Finset (Finset Y)) (len : Finset Y → ℝ) (a b c d : Y) (v : β → β → β → β → ℝ) : ℝ :=
  ∑ x : Y → β, law H len x * v (x a) (x b) (x c) (x d)

/-- The expected weight of a quartet tree with weights `v` under the quartet law `qlaw` on
`ab|cd` with lengths `ℓa, ℓb, ℓc, ℓd, ℓx`. -/
def cons_quartetMean {β : Type*} [Fintype β] (qlaw : ℝ → ℝ → ℝ → ℝ → ℝ → β → β → β → β → ℝ)
    (ℓa ℓb ℓc ℓd ℓx : ℝ) (v : β → β → β → β → ℝ) : ℝ :=
  ∑ xa, ∑ xb, ∑ xc, ∑ xd, qlaw ℓa ℓb ℓc ℓd ℓx xa xb xc xd * v xa xb xc xd

/-- **The pulley principle** for a pattern law `law` on the trees on `Y` and a law `qlaw` on the
quartet tree `ab|cd`: on a rooted binary tree with unrooted topology `ab|cd`, the pattern law is
`qlaw` with the unrooted lengths. -/
def cons_IsPulley {β : Type*} (Y : Type*) [Fintype Y] [DecidableEq Y]
    (law : Finset (Finset Y) → (Finset Y → ℝ) → (Y → β) → ℝ)
    (qlaw : ℝ → ℝ → ℝ → ℝ → ℝ → β → β → β → β → ℝ) : Prop :=
  ∀ (H : Finset (Finset Y)) (len : Finset Y → ℝ), IsBinaryHierarchy H → ∀ a b c d : Y,
    (univ : Finset Y) = {a, b, c, d} → [a, b, c, d].Nodup → ({a, b} : Finset Y) ∈ unroot H →
    ∀ x, law H len x = qlaw (unrootedLen H len {a}) (unrootedLen H len {b})
      (unrootedLen H len {c}) (unrootedLen H len {d}) (unrootedLen H len {a, b}) (x a) (x b)
      (x c) (x d)

/-- **Proposition 2 with the excess `F`** for the quartet law `qlaw` and the weights `w`. -/
def cons_HasGap {β : Type*} [Fintype β] (qlaw : ℝ → ℝ → ℝ → ℝ → ℝ → β → β → β → β → ℝ)
    (w : β → β → β → β → ℝ) (F : ℝ → ℝ → ℝ) : Prop :=
  ∀ ℓa ℓb ℓc ℓd ℓx : ℝ,
    cons_quartetMean qlaw ℓa ℓb ℓc ℓd ℓx w - F (ℓa + ℓb + ℓc + ℓd) ℓx =
      cons_quartetMean qlaw ℓa ℓb ℓc ℓd ℓx (toACBD w) ∧
    cons_quartetMean qlaw ℓa ℓb ℓc ℓd ℓx (toACBD w) =
      cons_quartetMean qlaw ℓa ℓb ℓc ℓd ℓx (toADBC w)

/-- A rooted binary tree on four taxa has one of the three unrooted topologies. -/
theorem cons_topology (hX : (univ : Finset Y) = {a, b, c, d}) (hd : [a, b, c, d].Nodup)
    {H : Finset (Finset Y)} (hH : IsBinaryHierarchy H) :
    ({a, b} : Finset Y) ∈ unroot H ∨ ({a, c} : Finset Y) ∈ unroot H ∨
      ({a, d} : Finset Y) ∈ unroot H := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := cons_nodup_four hd
  have hH' := isBinaryHierarchy_iff_card_childClusters.1 hH
  have hT : IsBinaryClusterTree (univ : Finset (Finset Y)) univ H :=
    isBinaryClusterTree_univ_iff.2 ⟨hH'.1, hH'.2, fun _ _ _ => mem_univ _⟩
  have h4 : (univ : Finset Y).card = 4 := by
    rw [hX]; simp [hab, hac, had, hbc, hbd, hcd]
  obtain ⟨D, hD, hD2⟩ := cons_exists_card_inter_eq_two hT univ subset_rfl (by omega)
  rw [inter_univ] at hD2
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 hD2
  have hne : ∀ A : Finset Y, A.card = 2 → A ≠ univ := fun A hA h => by
    rw [h, h4] at hA; omega
  have hcompl : ∀ P Q : Finset Y, Pᶜ = Q → Q ∈ H → Q.card = 2 → P ∈ unroot H := by
    intro P Q hPQ hQ hQ2
    exact mem_unroot.2 (Or.inr ⟨hPQ ▸ hQ, hPQ ▸ hne Q hQ2⟩)
  have hdir : ∀ P : Finset Y, P ∈ H → P.card = 2 → P ∈ unroot H := fun P hP hP2 =>
    mem_unroot.2 (Or.inl ⟨hP, hne P hP2⟩)
  have hc : ∀ P Q : Finset Y, (∀ z, z ∈ P ↔ z ∉ Q) → Pᶜ = Q := fun P Q h => by
    ext z; simp [h z]
  have hx : x = a ∨ x = b ∨ x = c ∨ x = d := by
    have : x ∈ (univ : Finset Y) := mem_univ x
    rw [hX] at this; simpa using this
  have hy : y = a ∨ y = b ∨ y = c ∨ y = d := by
    have : y ∈ (univ : Finset Y) := mem_univ y
    rw [hX] at this; simpa using this
  have h2 : ({x, y} : Finset Y).card = 2 := hD2
  have key : ∀ P Q : Finset Y, Pᶜ = Q → ({x, y} : Finset Y) = P ∨ ({x, y} : Finset Y) = Q →
      P ∈ unroot H := by
    rintro P Q hPQ (h | h)
    · exact hdir P (h ▸ hD) (h ▸ h2)
    · exact hcompl P Q hPQ (h ▸ hD) (h ▸ h2)
  have cab : ({a, b} : Finset Y)ᶜ = {c, d} := hc _ _ fun z => by
    have := (cons_forall_four hX (P := fun z => (z = a ∨ z = b) ↔ ¬ (z = c ∨ z = d))).2
      (by simp [hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm,
        hcd.symm]) z
    simpa using this
  have cac : ({a, c} : Finset Y)ᶜ = {b, d} := hc _ _ fun z => by
    have := (cons_forall_four hX (P := fun z => (z = a ∨ z = c) ↔ ¬ (z = b ∨ z = d))).2
      (by simp [hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm,
        hcd.symm]) z
    simpa using this
  have cad : ({a, d} : Finset Y)ᶜ = {b, c} := hc _ _ fun z => by
    have := (cons_forall_four hX (P := fun z => (z = a ∨ z = d) ↔ ¬ (z = b ∨ z = c))).2
      (by simp [hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm,
        hcd.symm]) z
    simpa using this
  have hm : ∀ P Q : Finset Y, ({x, y} : Finset Y) = P ∨ ({x, y} : Finset Y) = Q ∨
      ({y, x} : Finset Y) = P ∨ ({y, x} : Finset Y) = Q →
      ({x, y} : Finset Y) = P ∨ ({x, y} : Finset Y) = Q := by
    rintro P Q (h | h | h | h)
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inl ((pair_comm x y).trans h)
    · exact Or.inr ((pair_comm x y).trans h)
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hxy
    | exact Or.inl (key _ _ cab (hm _ _ (by simp only [true_or, or_true])))
    | exact Or.inr (Or.inl (key _ _ cac (hm _ _ (by simp only [true_or, or_true]))))
    | exact Or.inr (Or.inr (key _ _ cad (hm _ _ (by simp only [true_or, or_true]))))

theorem cons_gaps_ab {F : ℝ → ℝ → ℝ} (hF0 : ∀ L, F L 0 = 0) {LT ℓ Em Ea Eb : ℝ}
    (h1 : Em - F LT ℓ = Ea) (h2 : Ea = Eb) :
    Em - Ea = cons_gapAB F (LT, LT + 2 * ℓ, LT + 2 * ℓ) ∧
      Ea - Eb = cons_gapAC F (LT, LT + 2 * ℓ, LT + 2 * ℓ) := by
  simp only [cons_gapAB, cons_gapAC]
  by_cases hℓ : ℓ = 0
  · subst hℓ
    rw [hF0] at h1
    simp only [mul_zero, add_zero, sub_self, zero_div, ite_true, hF0]
    constructor <;> linarith
  · have hne : LT ≠ LT + 2 * ℓ := fun h => hℓ (by linarith)
    simp only [ite_true, hne, ite_false, sub_zero, show (LT + 2 * ℓ - LT) / 2 = ℓ by ring]
    constructor <;> linarith

theorem cons_gaps_ac {F : ℝ → ℝ → ℝ} (hF0 : ∀ L, F L 0 = 0) {LT ℓ Em Ea Eb : ℝ}
    (h1 : Em - F LT ℓ = Ea) (h2 : Ea = Eb) :
    Ea - Em = cons_gapAB F (LT + 2 * ℓ, LT, LT + 2 * ℓ) ∧
      Em - Eb = cons_gapAC F (LT + 2 * ℓ, LT, LT + 2 * ℓ) := by
  simp only [cons_gapAB, cons_gapAC]
  by_cases hℓ : ℓ = 0
  · subst hℓ
    rw [hF0] at h1
    simp only [mul_zero, add_zero, sub_self, zero_div, ite_true, hF0]
    constructor <;> linarith
  · have hne : LT ≠ LT + 2 * ℓ := fun h => hℓ (by linarith)
    simp only [ite_true, hne, Ne.symm hne, ite_false, sub_zero, zero_sub,
      show (LT + 2 * ℓ - LT) / 2 = ℓ by ring]
    constructor <;> linarith

theorem cons_gaps_ad {F : ℝ → ℝ → ℝ} (hF0 : ∀ L, F L 0 = 0) {LT ℓ Em Ea Eb : ℝ}
    (h1 : Em - F LT ℓ = Ea) (h2 : Ea = Eb) :
    Ea - Eb = cons_gapAB F (LT + 2 * ℓ, LT + 2 * ℓ, LT) ∧
      Eb - Em = cons_gapAC F (LT + 2 * ℓ, LT + 2 * ℓ, LT) := by
  simp only [cons_gapAB, cons_gapAC]
  by_cases hℓ : ℓ = 0
  · subst hℓ
    rw [hF0] at h1
    simp only [mul_zero, add_zero, sub_self, zero_div, ite_true, hF0]
    constructor <;> linarith
  · have hne : LT ≠ LT + 2 * ℓ := fun h => hℓ (by linarith)
    simp only [ite_true, Ne.symm hne, ite_false, sub_self, zero_sub,
      show (LT + 2 * ℓ - LT) / 2 = ℓ by ring]
    constructor <;> linarith

/-- **The expected weights on one gene tree from its cherry lengths** (Proposition 2 on a rooted
binary tree on four taxa). With the pulley principle and Proposition 2 with the excess `F`, the
excess of the expected weight of `ab|cd` over that of `ac|bd`, and that of `ac|bd` over `ad|bc`,
are functions of the cherry lengths `S₁, S₂, S₃` of `ab|cd`, `ac|bd`, `ad|bc`
(`cons_gapAB`, `cons_gapAC`). -/
theorem cons_givenTree_gaps {β : Type*} [Fintype β]
    {law : Finset (Finset Y) → (Finset Y → ℝ) → (Y → β) → ℝ}
    {qlaw : ℝ → ℝ → ℝ → ℝ → ℝ → β → β → β → β → ℝ} (hpul : cons_IsPulley Y law qlaw)
    {w : β → β → β → β → ℝ} (hw : IsQuartetSymmetric w) {F : ℝ → ℝ → ℝ}
    (hF0 : ∀ L, F L 0 = 0) (hgap : cons_HasGap qlaw w F)
    (hX : (univ : Finset Y) = {a, b, c, d}) (hd : [a, b, c, d].Nodup)
    {H : Finset (Finset Y)} (hH : IsBinaryHierarchy H) (len : Finset Y → ℝ) :
    cons_givenTree law H len a b c d w - cons_givenTree law H len a b c d (toACBD w) =
      cons_gapAB F (cons_pathLength H len {a, b} + cons_pathLength H len {c, d},
        cons_pathLength H len {a, c} + cons_pathLength H len {b, d},
        cons_pathLength H len {a, d} + cons_pathLength H len {b, c}) ∧
    cons_givenTree law H len a b c d (toACBD w) - cons_givenTree law H len a b c d (toADBC w) =
      cons_gapAC F (cons_pathLength H len {a, b} + cons_pathLength H len {c, d},
        cons_pathLength H len {a, c} + cons_pathLength H len {b, d},
        cons_pathLength H len {a, d} + cons_pathLength H len {b, c}) := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := cons_nodup_four hd
  have hHier : IsHierarchy H := hH.1
  rcases cons_topology hX hd hH with h | h | h
  · have hgT : ∀ v, cons_givenTree law H len a b c d v = cons_quartetMean qlaw
        (unrootedLen H len {a}) (unrootedLen H len {b}) (unrootedLen H len {c})
        (unrootedLen H len {d}) (unrootedLen H len {a, b}) v := by
      intro v
      unfold cons_givenTree cons_quartetMean
      simp_rw [hpul H len hH a b c d hX hd h]
      exact cons_sum_four hX hd (fun p q r t => qlaw _ _ _ _ _ p q r t * v p q r t)
    obtain ⟨S1, S2, S3⟩ := cons_pathLength_quartet hX hd hHier h len
    obtain ⟨g1, g2⟩ := hgap (unrootedLen H len {a}) (unrootedLen H len {b})
      (unrootedLen H len {c}) (unrootedLen H len {d}) (unrootedLen H len {a, b})
    rw [hgT, hgT, hgT, S1, S2, S3]
    exact cons_gaps_ab hF0 g1 g2
  · have hX' : (univ : Finset Y) = {a, c, b, d} := by rw [hX, insert_comm b c]
    have hd' : [a, c, b, d].Nodup := by
      simp [hab, hac, had, hbd, hcd, hbc.symm]
    have hsymm : toACBD (toADBC w) = toADBC w := by
      funext p q r t; exact (hw.2.1 _ _ _ _).symm
    have hgT : ∀ v, cons_givenTree law H len a b c d v = cons_quartetMean qlaw
        (unrootedLen H len {a}) (unrootedLen H len {c}) (unrootedLen H len {b})
        (unrootedLen H len {d}) (unrootedLen H len {a, c}) (toACBD v) := by
      intro v
      unfold cons_givenTree cons_quartetMean
      simp_rw [hpul H len hH a c b d hX' hd' h]
      exact cons_sum_four hX' hd' (fun p q r t => qlaw _ _ _ _ _ p q r t * v p r q t)
    obtain ⟨S1, S2, S3⟩ := cons_pathLength_quartet hX' hd' hHier h len
    rw [pair_comm c b] at S3
    obtain ⟨g1, g2⟩ := hgap (unrootedLen H len {a}) (unrootedLen H len {c})
      (unrootedLen H len {b}) (unrootedLen H len {d}) (unrootedLen H len {a, c})
    rw [hgT, hgT, hgT, S1, S2, S3, hsymm]
    exact cons_gaps_ac hF0 g1 g2
  · have hX' : (univ : Finset Y) = {a, d, b, c} := by
      rw [hX]; ext z; simp only [mem_insert, mem_singleton]; tauto
    have hd' : [a, d, b, c].Nodup := by
      simp [hab, hac, had, hbc, hbd.symm, hcd.symm]
    have hs1 : (fun p q r t => w p r t q) = toACBD w := by
      funext p q r t; exact hw.2.1 _ _ _ _
    have hs2 : (fun p q r t => toACBD w p r t q) = toADBC w := by
      funext p q r t; exact hw.2.1 _ _ _ _
    have hgT : ∀ v, cons_givenTree law H len a b c d v = cons_quartetMean qlaw
        (unrootedLen H len {a}) (unrootedLen H len {d}) (unrootedLen H len {b})
        (unrootedLen H len {c}) (unrootedLen H len {a, d}) (fun p q r t => v p r t q) := by
      intro v
      unfold cons_givenTree cons_quartetMean
      simp_rw [hpul H len hH a d b c hX' hd' h]
      exact cons_sum_four hX' hd' (fun p q r t => qlaw _ _ _ _ _ p q r t * v p r t q)
    obtain ⟨S1, S2, S3⟩ := cons_pathLength_quartet hX' hd' hHier h len
    rw [pair_comm d c] at S2
    rw [pair_comm d b] at S3
    obtain ⟨g1, g2⟩ := hgap (unrootedLen H len {a}) (unrootedLen H len {d})
      (unrootedLen H len {b}) (unrootedLen H len {c}) (unrootedLen H len {a, d})
    rw [hgT, hgT, hgT, S1, S2, S3, hs1, hs2]
    exact cons_gaps_ad hF0 g1 g2

end Four

/-! ### Proposition 1 -/

/-- The expected weight of the topology with weights `w` (for `ab|cd`, read at the leaves
`0, 1, 2, 3`) for a site on the gene tree `G`. -/
def siteGivenTree (G : GeneTreeData (Fin 4)) (s : SiteScheme)
    (w : Nucleotide → Nucleotide → Nucleotide → Nucleotide → ℝ) : ℝ :=
  ∑ x : Fin 4 → Nucleotide, sitePatternProb G s.π s.Q x * w (x 0) (x 1) (x 2) (x 3)

/-- The expected weight of the topology with weights `w` for a pair of sites on the gene tree
`G`. -/
def pairGivenTree (G : GeneTreeData (Fin 4)) (s : PairScheme)
    (w : Nucleotide × Nucleotide → Nucleotide × Nucleotide → Nucleotide × Nucleotide →
      Nucleotide × Nucleotide → ℝ) : ℝ :=
  ∑ x : Fin 4 → Nucleotide × Nucleotide, pairPatternProb G s.π s.Q x * w (x 0) (x 1) (x 2) (x 3)

/-- **Deep coalescence** on the four-taxon species tree `S`: no coalescence happens before the
lineages of a cherry of `S` leave its internal branch. For the caterpillar `(((a, b), c), d)`, `a`
and `b` do not coalesce in the branch above their parent (below the height `f`); for the balanced
tree, neither `a, b` nor `c, d` coalesce below the root. -/
def IsDeep (S : QuartetSpeciesTree) (T : TimedTree (Fin 4)) : Prop :=
  match S with
  | .caterpillar f .. => ¬ ({0, 1} ∈ T.tree.clusters ∧ T.height {0, 1} < f)
  | .balanced x₀ .. => ∀ C ∈ T.tree.clusters, 2 ≤ C.card → x₀ ≤ T.height C

/-! ### The expected weights on the gene trees of a four-taxon species tree -/

section FourTaxa

open Wastral.QuartetSpeciesTree

/-- A rate field whose rates are locally integrable on each branch is locally integrable along
every lineage of a four-taxon species tree. -/
theorem cons_rateIntegrable {S : QuartetSpeciesTree} {ρ : RateField} (hρ : IsQuartetRate ρ) :
    S.RateIntegrable ρ := by
  intro C a b
  have heq : (fun h => ρ (S.branchAt C h) h) =
      ∑ D : Finset (Fin 4), {h | S.branchAt C h = D}.indicator (ρ D) := by
    funext h
    rw [Finset.sum_apply, Finset.sum_eq_single (S.branchAt C h)]
    · rw [Set.indicator_of_mem (by rfl)]
    · intro D _ hD
      exact Set.indicator_of_notMem (fun (h' : S.branchAt C h = D) => hD h'.symm) _
    · intro h'; exact absurd (mem_univ _) h'
  rw [heq]
  refine IntervalIntegrable.sum _ fun D _ => ?_
  have h := hρ.intervalIntegrable D a b
  rw [intervalIntegrable_iff] at h ⊢
  exact h.indicator (S.measurableSet_branchAt_eq C D)

/-- The cherry length of `ab|cd` (in terms of the path lengths) in a gene tree on all four
taxa. -/
theorem cons_cherryLength_eq (G : GeneTreeData (Fin 4)) (hl : G.tree.leafSet = univ)
    {P P' : Finset (Fin 4)} {q : QuartetTree (Fin 4)} (hq : q.val = {P, P'}) (hPP : P ≠ P') :
    G.cherryLength q = cons_pathLength G.tree.clusters G.len P +
      cons_pathLength G.tree.clusters G.len P' := by
  rw [GeneTreeData.cherryLength, hq, sum_pair hPP]
  simp only [GeneTreeData.pairLength, GeneTreeData.edges, hl, cons_pathLength]

variable {β : Type*} [Fintype β]

/-- The expected weight `v` (for `ab|cd`, read at `a, b, c, d = 0, 1, 2, 3`) under the pattern law
`law` on the input gene tree of the sources `ω`, with the SU lengths of the rate field `ρ`. -/
def cons_geneMean (law : Finset (Finset (Fin 4)) → (Finset (Fin 4) → ℝ) → (Fin 4 → β) → ℝ)
    (S : QuartetSpeciesTree) (ρ : RateField) (v : β → β → β → β → ℝ) (ω : Sources) : ℝ :=
  cons_givenTree law (S.geneTree ω).tree.clusters (S.suLength ρ (S.geneTree ω)) 0 1 2 3 v

/-- The cherry lengths `S₁, S₂, S₃` of `ab|cd`, `ac|bd`, `ad|bc` in the input gene tree of the
sources `ω`. -/
def cons_cherryTriple (S : QuartetSpeciesTree) (ρ : RateField) (ω : Sources) : ℝ × ℝ × ℝ :=
  ((S.suGeneTree ρ (S.geneTree ω)).cherryLength quartetABCD,
    (S.suGeneTree ρ (S.geneTree ω)).cherryLength quartetACBD,
    (S.suGeneTree ρ (S.geneTree ω)).cherryLength quartetADBC)

/-- The expected weights on the input gene trees are measurable in the sources. -/
theorem cons_measurable_geneMean
    {law : Finset (Finset (Fin 4)) → (Finset (Fin 4) → ℝ) → (Fin 4 → β) → ℝ}
    (hmeas : ∀ H x, Measurable fun len => law H len x) (S : QuartetSpeciesTree) {ρ : RateField}
    (hr : S.RateIntegrable ρ) (v : β → β → β → β → ℝ) :
    Measurable (cons_geneMean law S ρ v) := by
  have := S.goodTree_geneTree.measurable_comp (fun s hv => cons_givenTree law s.2
    (fun C => ∫ h in hv C..TimedTree.parentHeightOf s hv C, ρ (S.branchAt C h) h) 0 1 2 3 v)
    fun s => ?_
  · exact this
  · unfold cons_givenTree
    refine Finset.measurable_sum _ fun x _ => Measurable.mul_const ?_ _
    refine (hmeas s.2 x).comp (measurable_pi_iff.2 fun C => ?_)
    have hc : Continuous fun t => ∫ h in (0 : ℝ)..t, ρ (S.branchAt C h) h :=
      intervalIntegral.continuous_primitive (fun a b => hr C a b) 0
    have e : (fun hv : Finset (Fin 4) → ℝ =>
        ∫ h in hv C..TimedTree.parentHeightOf s hv C, ρ (S.branchAt C h) h) =
        fun hv => (∫ h in (0 : ℝ)..TimedTree.parentHeightOf s hv C, ρ (S.branchAt C h) h) -
          ∫ h in (0 : ℝ)..hv C, ρ (S.branchAt C h) h := by
      funext hv
      rw [intervalIntegral.integral_interval_sub_left (hr C _ _) (hr C _ _)]
    rw [e]
    exact (hc.measurable.comp (TimedTree.measurable_parentHeightOf s C)).sub
      (hc.measurable.comp (measurable_pi_apply C))

/-- On the gene trees of a four-taxon species tree (almost surely, when the waiting times are
positive), the excess of the expected weight of `ab|cd` over that of `ac|bd`, and of `ac|bd` over
`ad|bc`, are functions of the cherry lengths (`cons_givenTree_gaps`). -/
theorem cons_geneMean_gaps {law : Finset (Finset (Fin 4)) → (Finset (Fin 4) → ℝ) → (Fin 4 → β) → ℝ}
    {qlaw : ℝ → ℝ → ℝ → ℝ → ℝ → β → β → β → β → ℝ} (hpul : cons_IsPulley (Fin 4) law qlaw)
    {w : β → β → β → β → ℝ} (hw : IsQuartetSymmetric w) {F : ℝ → ℝ → ℝ}
    (hF0 : ∀ L, F L 0 = 0) (hgap : cons_HasGap qlaw w F) {S : QuartetSpeciesTree}
    (hS : S.IsValid) (ρ : RateField) {ω : Sources} (hω : PosClocks ω) :
    cons_geneMean law S ρ w ω - cons_geneMean law S ρ (toACBD w) ω =
      cons_gapAB F (cons_cherryTriple S ρ ω) ∧
    cons_geneMean law S ρ (toACBD w) ω - cons_geneMean law S ρ (toADBC w) ω =
      cons_gapAC F (cons_cherryTriple S ρ ω) := by
  have hl := ((S.geneTree_isValid hS).1 ω).1
  have hH := cons_isBinaryHierarchy_geneTree hS hω
  have hX : (univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  have hd : [(0 : Fin 4), 1, 2, 3].Nodup := by decide
  obtain ⟨h1, h2⟩ := cons_givenTree_gaps hpul hw hF0 hgap hX hd hH (S.suLength ρ (S.geneTree ω))
  have e1 := cons_cherryLength_eq (S.suGeneTree ρ (S.geneTree ω)) hl quartetABCD_val (by decide)
  have e2 := cons_cherryLength_eq (S.suGeneTree ρ (S.geneTree ω)) hl quartetACBD_val (by decide)
  have e3 := cons_cherryLength_eq (S.suGeneTree ρ (S.geneTree ω)) hl quartetADBC_val (by decide)
  unfold cons_cherryTriple cons_geneMean
  rw [e1, e2, e3]
  exact ⟨h1, h2⟩

/-- On the gene trees of a four-taxon species tree, with nonnegative rates, the expected weight is
bounded by a bound of the weights, almost surely, when the pattern law is a probability law on the
binary trees with nonnegative lengths. -/
theorem cons_abs_geneMean_le
    {law : Finset (Finset (Fin 4)) → (Finset (Fin 4) → ℝ) → (Fin 4 → β) → ℝ}
    (hprob : ∀ H len, IsBinaryHierarchy H → (∀ C ∈ H, C ≠ univ → 0 ≤ len C) →
      (∀ x, 0 ≤ law H len x) ∧ ∑ x, law H len x = 1)
    {v : β → β → β → β → ℝ} {B : ℝ} (hB : ∀ xa xb xc xd, |v xa xb xc xd| ≤ B)
    {S : QuartetSpeciesTree} (hS : S.IsValid) {ρ : RateField} (hρ : ∀ D h, 0 ≤ ρ D h) :
    ∀ᵐ ω ∂sourcesLaw, |cons_geneMean law S ρ v ω| ≤ B := by
  filter_upwards [ae_posClocks, (S.geneTree_isValid hS).2] with ω hω hv
  have hl := ((S.geneTree_isValid hS).1 ω).1
  have hH := cons_isBinaryHierarchy_geneTree hS hω
  have hlen : ∀ C ∈ (S.geneTree ω).tree.clusters, C ≠ univ →
      0 ≤ S.suLength ρ (S.geneTree ω) C := by
    intro C hC hCu
    have hCe : C ∈ (Wastral.TimedTree.toGeneTreeData (S.geneTree ω)).edges :=
      mem_erase.2 ⟨fun h => hCu (h.trans hl), hC⟩
    have := hv.len_nonneg C hCe
    simp only [TimedTree.toGeneTreeData, sub_nonneg] at this
    exact intervalIntegral.integral_nonneg this fun u _ => hρ _ _
  obtain ⟨hpos, hsum⟩ := hprob _ _ hH hlen
  unfold cons_geneMean cons_givenTree
  calc |∑ x : Fin 4 → β, law (S.geneTree ω).tree.clusters (S.suLength ρ (S.geneTree ω)) x *
        v (x 0) (x 1) (x 2) (x 3)|
      ≤ ∑ x : Fin 4 → β, |law (S.geneTree ω).tree.clusters (S.suLength ρ (S.geneTree ω)) x *
        v (x 0) (x 1) (x 2) (x 3)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : Fin 4 → β, law (S.geneTree ω).tree.clusters (S.suLength ρ (S.geneTree ω)) x * B :=
        sum_le_sum fun x _ => by
          rw [abs_mul, abs_of_nonneg (hpos x)]
          exact mul_le_mul_of_nonneg_left (hB _ _ _ _) (hpos x)
    _ = B := by rw [← sum_mul, hsum, one_mul]

/-- **The integral over a symmetric event of a function odd under a measure-preserving
involution is zero.** -/
theorem cons_setIntegral_eq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ι : Ω → Ω}
    (hm : Measurable ι) (hp : MeasurePreserving ι μ μ) (hi : Function.Involutive ι)
    {D : Set Ω} (hD : MeasurableSet D) (hDι : ι ⁻¹' D = D) {g : Ω → ℝ}
    (hanti : ∀ᵐ ω ∂μ, ω ∈ D → g (ι ω) = -g ω) : ∫ ω in D, g ω ∂μ = 0 := by
  let e : Ω ≃ᵐ Ω :=
    { toEquiv := hi.toPerm ι
      measurable_toFun := hm
      measurable_invFun := hm }
  have h1 : ∫ ω, D.indicator g (ι ω) ∂μ = ∫ ω, D.indicator g ω ∂μ :=
    MeasurePreserving.integral_comp' (f := e) hp (D.indicator g)
  have h2 : (fun ω => D.indicator g (ι ω)) =ᵐ[μ] fun ω => -(D.indicator g ω) := by
    filter_upwards [hanti] with ω hω
    by_cases hωD : ω ∈ D
    · have : ι ω ∈ D := by rw [← Set.mem_preimage, hDι]; exact hωD
      rw [Set.indicator_of_mem this, Set.indicator_of_mem hωD, hω hωD]
    · have : ι ω ∉ D := by rw [← Set.mem_preimage, hDι]; exact hωD
      rw [Set.indicator_of_notMem this, Set.indicator_of_notMem hωD, neg_zero]
  rw [integral_congr_ae h2, integral_neg] at h1
  rw [← integral_indicator hD]
  linarith

/-- **The pairing argument of Proposition 1** (supplementary p. S27-S34), abstractly. Let `g` be
the excess of the expected weight of `ab|cd` over `ac|bd` and `h` that of `ac|bd` over `ad|bc`,
`D` the event of deep coalescence. The involution `ι₁` pairs the histories of `D` with the same
times and exchanges the topologies `ab|cd` and `ac|bd`, so that `g` is odd on `D`; the involution
`ι₂` exchanges `ac|bd` and `ad|bc` on all histories, so that `h` is odd; off `D`, `g > 0`. Then the
integrals of `g` and `h` over `D` vanish, the integral of `g` is positive and that of `h` is
zero. -/
theorem cons_symmetric_integrals {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {g h : Ω → ℝ} (hg : Integrable g μ) {D : Set Ω}
    (hD : MeasurableSet D) {ι₁ ι₂ : Ω → Ω} (hm₁ : Measurable ι₁) (hp₁ : MeasurePreserving ι₁ μ μ)
    (hi₁ : Function.Involutive ι₁) (hD₁ : ι₁ ⁻¹' D = D) (hm₂ : Measurable ι₂)
    (hp₂ : MeasurePreserving ι₂ μ μ) (hi₂ : Function.Involutive ι₂) (hD₂ : ι₂ ⁻¹' D = D)
    (hg₁ : ∀ᵐ ω ∂μ, ω ∈ D → g (ι₁ ω) = -g ω) (hh₂ : ∀ᵐ ω ∂μ, h (ι₂ ω) = -h ω)
    (hpos : ∀ᵐ ω ∂μ, ω ∉ D → 0 < g ω) (hDc : 0 < μ Dᶜ) :
    ∫ ω in D, g ω ∂μ = 0 ∧ ∫ ω in D, h ω ∂μ = 0 ∧ 0 < ∫ ω, g ω ∂μ ∧ ∫ ω, h ω ∂μ = 0 := by
  have hgD := cons_setIntegral_eq_zero hm₁ hp₁ hi₁ hD hD₁ hg₁
  refine ⟨hgD, cons_setIntegral_eq_zero hm₂ hp₂ hi₂ hD hD₂ (hh₂.mono fun ω h _ => h), ?_, ?_⟩
  · rw [← integral_add_compl hD hg, hgD, zero_add]
    have hnn : 0 ≤ᵐ[μ.restrict Dᶜ] g := by
      rw [EventuallyLE, ae_restrict_iff' hD.compl]
      filter_upwards [hpos] with ω hω hωD
      exact (hω hωD).le
    rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hg.integrableOn]
    have hnull : μ {ω | ¬ (ω ∉ D → 0 < g ω)} = 0 := ae_iff.1 hpos
    refine hDc.trans_le ?_
    calc μ Dᶜ ≤ μ ((Function.support g ∩ Dᶜ) ∪ {ω | ¬ (ω ∉ D → 0 < g ω)}) := by
          refine measure_mono fun ω hω => ?_
          by_cases h0 : 0 < g ω
          · exact Or.inl ⟨h0.ne', hω⟩
          · exact Or.inr fun h' => h0 (h' hω)
      _ ≤ μ (Function.support g ∩ Dᶜ) + μ {ω | ¬ (ω ∉ D → 0 < g ω)} := measure_union_le _ _
      _ = μ (Function.support g ∩ Dᶜ) := by rw [hnull, add_zero]
  · have := cons_setIntegral_eq_zero hm₂ hp₂ hi₂ MeasurableSet.univ (by simp)
      (hh₂.mono fun ω h _ => h)
    rwa [setIntegral_univ] at this

/-- The waiting time of two lineages in a population is shorter than any positive length with
positive probability. -/
theorem cons_prob_clock_lt (P : Fin 3) {x : ℝ} (hx : 0 < x) :
    0 < sourcesLaw {ω | ω.clock P 0 < x} := by
  have e : sourcesLaw {ω | ω.clock P 0 < x} = expMeasure 1 (Set.Iio x) := by
    have h := sourcesLaw_clock P 0
    simp only [Fin.val_zero, zero_add, coalescenceRate_two] at h
    rw [← h, Measure.map_apply (measurable_clock P 0) measurableSet_Iio]
    rfl
  rw [e]
  have h := expMeasure_real_Iio (r := 1) one_pos hx.le
  have hpos : 0 < (expMeasure 1).real (Set.Iio x) := by
    rw [h]
    have := Real.exp_lt_one_iff.2 (by linarith : -(1 * x) < 0)
    linarith
  exact (ENNReal.toReal_pos_iff.1 hpos).1

/-- **Proposition 1 on four taxa, for any scheme satisfying the pulley principle and
Proposition 2** (supplementary p. S27-S34). On the four-taxon species tree `S` with a positive
internal branch and a rate field with positive, locally integrable rates: without deep coalescence
the gene tree has the topology `ab|cd`; on deep coalescence the expected weights of `ab|cd` and
`ac|bd`, and of `ac|bd` and `ad|bc`, have the same integrals; the expected weight of `ab|cd` is
larger than that of `ac|bd`, which equals that of `ad|bc`. -/
theorem cons_prop1_four
    {law : Finset (Finset (Fin 4)) → (Finset (Fin 4) → ℝ) → (Fin 4 → β) → ℝ}
    {qlaw : ℝ → ℝ → ℝ → ℝ → ℝ → β → β → β → β → ℝ} (hpul : cons_IsPulley (Fin 4) law qlaw)
    {w : β → β → β → β → ℝ} (hw : IsQuartetSymmetric w) {F : ℝ → ℝ → ℝ}
    (hF0 : ∀ L, F L 0 = 0) (hFpos : ∀ L x, 0 < x → 0 < F L x) (hgap : cons_HasGap qlaw w F)
    {B : ℝ} (hB : ∀ xa xb xc xd, |w xa xb xc xd| ≤ B)
    (hprob : ∀ H len, IsBinaryHierarchy H → (∀ C ∈ H, C ≠ univ → 0 ≤ len C) →
      (∀ x, 0 ≤ law H len x) ∧ ∑ x, law H len x = 1)
    (hmeas : ∀ H x, Measurable fun len => law H len x)
    {S : QuartetSpeciesTree} (hS : S.IsValid) (hf : 0 < S.f) {ρ : RateField}
    (hρ : IsQuartetRate ρ) :
    (∀ᵐ ω ∂sourcesLaw, ¬ IsDeep S (S.geneTree ω) →
      ({0, 1} : Finset (Fin 4)) ∈ unroot (S.geneTree ω).tree.clusters) ∧
    (∫ ω in {ω | IsDeep S (S.geneTree ω)}, cons_geneMean law S ρ w ω ∂sourcesLaw =
      ∫ ω in {ω | IsDeep S (S.geneTree ω)}, cons_geneMean law S ρ (toACBD w) ω ∂sourcesLaw) ∧
    (∫ ω in {ω | IsDeep S (S.geneTree ω)}, cons_geneMean law S ρ (toACBD w) ω ∂sourcesLaw =
      ∫ ω in {ω | IsDeep S (S.geneTree ω)}, cons_geneMean law S ρ (toADBC w) ω ∂sourcesLaw) ∧
    (∫ ω, cons_geneMean law S ρ (toACBD w) ω ∂sourcesLaw <
      ∫ ω, cons_geneMean law S ρ w ω ∂sourcesLaw) ∧
    (∫ ω, cons_geneMean law S ρ (toACBD w) ω ∂sourcesLaw =
      ∫ ω, cons_geneMean law S ρ (toADBC w) ω ∂sourcesLaw) := by
  have hr := cons_rateIntegrable (S := S) hρ
  have hρ0 : ∀ D h, 0 ≤ ρ D h := fun D h => (hρ.pos D h).le
  have hint : ∀ v : β → β → β → β → ℝ, (∀ xa xb xc xd, |v xa xb xc xd| ≤ B) →
      Integrable (cons_geneMean law S ρ v) sourcesLaw := fun v hv =>
    Integrable.of_bound (cons_measurable_geneMean hmeas S hr v).aestronglyMeasurable B
      ((cons_abs_geneMean_le hprob hv hS hρ0).mono fun ω h => by rwa [Real.norm_eq_abs])
  have i0 := hint w hB
  have i1 := hint (toACBD w) fun _ _ _ _ => hB _ _ _ _
  have i2 := hint (toADBC w) fun _ _ _ _ => hB _ _ _ _
  have hgaps := fun {ω} (hω : PosClocks ω) => cons_geneMean_gaps hpul hw hF0 hgap hS ρ hω
  -- the conclusions from the pairing argument on an event `D` equal to deep coalescence
  have conclude : ∀ {D : Set Sources}, {ω | IsDeep S (S.geneTree ω)} =ᵐ[sourcesLaw] D →
      ∫ ω in D, (cons_geneMean law S ρ w ω - cons_geneMean law S ρ (toACBD w) ω) ∂sourcesLaw =
        0 ∧
      ∫ ω in D, (cons_geneMean law S ρ (toACBD w) ω - cons_geneMean law S ρ (toADBC w) ω)
        ∂sourcesLaw = 0 ∧
      0 < ∫ ω, (cons_geneMean law S ρ w ω - cons_geneMean law S ρ (toACBD w) ω) ∂sourcesLaw ∧
      ∫ ω, (cons_geneMean law S ρ (toACBD w) ω - cons_geneMean law S ρ (toADBC w) ω)
        ∂sourcesLaw = 0 →
      (∫ ω in {ω | IsDeep S (S.geneTree ω)}, cons_geneMean law S ρ w ω ∂sourcesLaw =
        ∫ ω in {ω | IsDeep S (S.geneTree ω)}, cons_geneMean law S ρ (toACBD w) ω ∂sourcesLaw) ∧
      (∫ ω in {ω | IsDeep S (S.geneTree ω)}, cons_geneMean law S ρ (toACBD w) ω ∂sourcesLaw =
        ∫ ω in {ω | IsDeep S (S.geneTree ω)}, cons_geneMean law S ρ (toADBC w) ω ∂sourcesLaw) ∧
      (∫ ω, cons_geneMean law S ρ (toACBD w) ω ∂sourcesLaw <
        ∫ ω, cons_geneMean law S ρ w ω ∂sourcesLaw) ∧
      (∫ ω, cons_geneMean law S ρ (toACBD w) ω ∂sourcesLaw =
        ∫ ω, cons_geneMean law S ρ (toADBC w) ω ∂sourcesLaw) := by
    intro D hD ⟨h1, h2, h3, h4⟩
    rw [integral_sub i0.integrableOn i1.integrableOn] at h1
    rw [integral_sub i1.integrableOn i2.integrableOn] at h2
    rw [integral_sub i0 i1] at h3
    rw [integral_sub i1 i2] at h4
    rw [setIntegral_congr_set hD, setIntegral_congr_set hD, setIntegral_congr_set hD]
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  cases S with
  | caterpillar f y₀ la lb lc ld =>
    set D : Set Sources := {ω | ¬ ω.clock 0 0 < f} with hDdef
    have hDm : MeasurableSet D := (measurableSet_lt (measurable_clock 0 0) measurable_const).compl
    have hDeep : {ω | IsDeep (caterpillar f y₀ la lb lc ld)
        ((caterpillar f y₀ la lb lc ld).geneTree ω)} =ᵐ[sourcesLaw] D := by
      rw [Filter.eventuallyEqSet_iff]
      filter_upwards [ae_posClocks] with ω hω
      exact not_congr (cons_cat_shallow_iff_geneTree hS hω)
    refine ⟨Filter.Eventually.of_forall fun ω hω => ?_, conclude hDeep ?_⟩
    · have h01 : ({0, 1} : Finset (Fin 4)) ∈
          ((caterpillar f y₀ la lb lc ld).geneTree ω).tree.clusters :=
        (not_not.1 hω).1
      exact mem_unroot.2 (Or.inl ⟨h01, by decide⟩)
    refine cons_symmetric_integrals (i0.sub i1) hDm (measurable_catSwapBC f y₀)
      (measurePreserving_of_pickInvolution (measurable_catSwapBC f y₀) (fun _ => rfl)
        (catSwapBC_involutive f y₀)) (catSwapBC_involutive f y₀) (by ext ω; rfl)
      (measurable_catSwapAB f y₀)
      (measurePreserving_of_pickInvolution (measurable_catSwapAB f y₀) (fun _ => rfl)
        (catSwapAB_involutive f y₀)) (catSwapAB_involutive f y₀) (by ext ω; rfl) ?_ ?_ ?_ ?_
    · filter_upwards [ae_posClocks, ae_clock_nonneg] with ω hω hc hD
      have hω' : PosClocks (catSwapBC f y₀ ω) := hω
      obtain ⟨e1, e2, e3⟩ := cons_cherries_catSwapBC hS hr ω hc hD
      simp only [Pi.sub_apply]
      rw [(hgaps hω').1, (hgaps hω).1]
      unfold cons_cherryTriple
      rw [e1, e2, e3]
      exact cons_gapAB_swap F _ _ _
    · filter_upwards [ae_posClocks, ae_clock_nonneg] with ω hω hc
      have hω' : PosClocks (catSwapAB f y₀ ω) := hω
      obtain ⟨e1, e2, e3⟩ := cons_cherries_catSwapAB hS hr ω hc
      rw [(hgaps hω').2, (hgaps hω).2]
      unfold cons_cherryTriple
      rw [e1, e2, e3]
      exact cons_gapAC_swap F _ _ _
    · filter_upwards [ae_posClocks, ae_clock_nonneg] with ω hω hc hD
      have h0 : ω.clock 0 0 < f := not_not.1 hD
      simp only [Pi.sub_apply]
      rw [(hgaps hω).1]
      obtain ⟨h12, h23⟩ := cons_cherries_cat_shallow hS hr ω hc h0
        (cons_catK_gt hS.2.1 hr hρ.pos h0) (cons_catK_mono hr hρ0)
      exact cons_gapAB_pos hFpos h12 h23
    · have : Dᶜ = {ω | ω.clock 0 0 < f} := by ext ω; simp [hDdef]
      rw [this]
      exact cons_prob_clock_lt 0 hf
  | balanced x₀ y₀ la lb lc ld =>
    set D : Set Sources := {ω | ¬ ω.clock 0 0 < x₀ ∧ ¬ ω.clock 1 0 < y₀} with hDdef
    have hDm : MeasurableSet D :=
      (measurableSet_lt (measurable_clock 0 0) measurable_const).compl.inter
        (measurableSet_lt (measurable_clock 1 0) measurable_const).compl
    have hDeep : {ω | IsDeep (balanced x₀ y₀ la lb lc ld)
        ((balanced x₀ y₀ la lb lc ld).geneTree ω)} =ᵐ[sourcesLaw] D := by
      rw [Filter.eventuallyEqSet_iff]
      filter_upwards [ae_posClocks] with ω hω
      exact cons_bal_deep_iff_geneTree hS hω
    refine ⟨?_, conclude hDeep ?_⟩
    · filter_upwards [ae_posClocks] with ω hω hnd
      have hsh : ω.clock 0 0 < x₀ ∨ ω.clock 1 0 < y₀ := by
        by_contra hc
        push Not at hc
        exact hnd ((cons_bal_deep_iff_geneTree hS hω).2 ⟨not_lt.2 hc.1, not_lt.2 hc.2⟩)
      rcases cons_bal_shallow_geneTree (la := la) (lb := lb) (lc := lc) (ld := ld) ω hsh
        with h | h
      · exact mem_unroot.2 (Or.inl ⟨h, by decide⟩)
      · have hc : ({0, 1} : Finset (Fin 4))ᶜ = {2, 3} := by decide
        exact mem_unroot.2 (Or.inr ⟨by rw [hc]; exact h, by decide⟩)
    refine cons_symmetric_integrals (i0.sub i1) hDm (measurable_balSwapBC x₀ y₀)
      (measurePreserving_of_pickInvolution (measurable_balSwapBC x₀ y₀) (fun _ => rfl)
        (balSwapBC_involutive x₀ y₀)) (balSwapBC_involutive x₀ y₀) (by ext ω; rfl)
      (measurable_balSwapAB x₀ y₀)
      (measurePreserving_of_pickInvolution (measurable_balSwapAB x₀ y₀) (fun _ => rfl)
        (balSwapAB_involutive x₀ y₀)) (balSwapAB_involutive x₀ y₀) (by ext ω; rfl) ?_ ?_ ?_ ?_
    · filter_upwards [ae_posClocks, ae_clock_nonneg] with ω hω hc hD
      have hω' : PosClocks (balSwapBC x₀ y₀ ω) := hω
      obtain ⟨e1, e2, e3⟩ := cons_cherries_balSwapBC hS hr ω hc hD.1 hD.2
      simp only [Pi.sub_apply]
      rw [(hgaps hω').1, (hgaps hω).1]
      unfold cons_cherryTriple
      rw [e1, e2, e3]
      exact cons_gapAB_swap F _ _ _
    · filter_upwards [ae_posClocks, ae_clock_nonneg] with ω hω hc
      have hω' : PosClocks (balSwapAB x₀ y₀ ω) := hω
      obtain ⟨e1, e2, e3⟩ := cons_cherries_balSwapAB hS hr ω hc
      rw [(hgaps hω').2, (hgaps hω).2]
      unfold cons_cherryTriple
      rw [e1, e2, e3]
      exact cons_gapAC_swap F _ _ _
    · filter_upwards [ae_posClocks, ae_clock_nonneg] with ω hω hc hD
      have hsh : ω.clock 0 0 < x₀ ∨ ω.clock 1 0 < y₀ := by
        by_contra hc'
        push Not at hc'
        exact hD ⟨not_lt.2 hc'.1, not_lt.2 hc'.2⟩
      simp only [Pi.sub_apply]
      rw [(hgaps hω).1]
      obtain ⟨h12, h23⟩ := cons_cherries_bal_shallow hS hr ω hc hsh
        (fun h0 => cons_balK_gt hr hρ.pos _ h0) (fun h1 => cons_balK_gt hr hρ.pos _ (by linarith))
        (cons_balK_mono hr hρ0)
      exact cons_gapAB_pos hFpos h12 h23
    · have hf' : 0 < x₀ + y₀ := hf
      rcases lt_or_ge 0 x₀ with hx | hx
      · refine (cons_prob_clock_lt 0 hx).trans_le (measure_mono fun ω hω => ?_)
        simp only [hDdef, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and, not_not]
        exact fun h => absurd hω h
      · have hy : 0 < y₀ := by linarith [hS.1]
        refine (cons_prob_clock_lt 1 hy).trans_le (measure_mono fun ω hω => ?_)
        simp only [hDdef, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and, not_not]
        exact fun _ => hω

end FourTaxa

/-! ### The substitution models of CASTER -/

section Models

/-- A GTR rate matrix is a rate matrix, reversible with respect to its frequencies, which are
stationary. -/
theorem cons_isRateMatrix_of_isGTR {π : Nucleotide → ℝ} {Q : Matrix Nucleotide Nucleotide ℝ}
    (h : IsGTR π Q) :
    IsRateMatrix Q ∧ IsStationary π Q ∧ IsReversible π Q ∧ IsPosDist π := by
  obtain ⟨hπ, s, hs, hpos, rfl⟩ := h
  have hrev : IsReversible π (gtrRate π s) := by
    intro x y
    by_cases hxy : x = y
    · rw [hxy]
    · simp only [gtrRate, withDiagonal, hxy, Ne.symm hxy, ite_false, hs x y]
      ring
  have hrow : ∀ x, ∑ y, gtrRate π s x y = 0 := by
    intro x
    rw [← Finset.add_sum_erase _ _ (mem_univ x)]
    simp only [gtrRate, withDiagonal, ite_true]
    rw [neg_add_eq_zero]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [ite_eq_right (Ne.symm (ne_of_mem_erase hy))]
  refine ⟨⟨fun x y hxy => ?_, hrow⟩, fun y => ?_, hrev, hπ⟩
  · simp only [gtrRate, withDiagonal, hxy, ite_false]
    exact mul_nonneg (hπ.1 y).le (hpos x y hxy).le
  · calc ∑ x, π x * gtrRate π s x y = ∑ x, π y * gtrRate π s y x :=
          Finset.sum_congr rfl fun x _ => hrev x y
      _ = 0 := by rw [← Finset.mul_sum, hrow, mul_zero]

/-- The models of CASTER-site are GTR models. -/
theorem cons_isGTR_of_siteCaster {s : SiteScheme} (hs : s.IsCaster) : IsGTR s.π s.Q := by
  rcases hs with ⟨hπ, hQ, -⟩ | ⟨κ, hκ, hπ, hQ, -⟩
  · rw [hπ, hQ]
    exact isGTR_of_isLM1 (isLM1_of_isTN93 (isTN93_of_isF84
      (isF84_of_isJC69 ⟨1, one_pos, (one_smul ℝ _).symm⟩)))
  · rw [hQ]
    exact isGTR_of_isLM1 (isLM1_of_isTN93 (isTN93_of_isF84
      ⟨hπ, κ, 1, hκ, one_pos, (one_smul ℝ _).symm⟩))

/-- The models of CASTER-pair are GTR models. -/
theorem cons_isGTR_of_pairCaster {s : PairScheme} (hs : s.IsCaster) : IsGTR s.π s.Q := by
  obtain ⟨α, β, γ, δ, h⟩ := hs
  rcases h with ⟨hp, hQ, -⟩ | ⟨hp, hQ, -⟩ | ⟨hp, hQ, -⟩
  · exact isGTR_of_isLM1 ⟨α, β, γ, δ, hp, hQ⟩
  · exact isGTR_of_isLM2 ⟨α, β, γ, δ, hp, hQ⟩
  · exact isGTR_of_isLM3 ⟨α, β, γ, δ, hp, hQ⟩

end Models

/-! ### The pattern laws of the substitution models -/

section Laws

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem cons_transition_row {Q : Matrix α α ℝ} (hQ : IsRateMatrix Q) (ℓ : ℝ) (u : α) :
    ∑ v, transition Q ℓ u v = 1 := by
  have h : Matrix.mulVec Q (fun _ => 1) = 0 := by
    funext x; simp [Matrix.mulVec, dotProduct, hQ.row_sum x]
  have := congrFun (Matrix.exp_smul_mulVec_one h ℓ) u
  simpa [Matrix.mulVec, dotProduct, transition] using this

omit [DecidableEq α] in
theorem cons_sum_comm3 (g : α → α → α → ℝ) :
    ∑ x, ∑ u, ∑ v, g x u v = ∑ u, ∑ v, ∑ x, g x u v := by
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun u _ => Finset.sum_comm

theorem cons_quartetPatternProb_sum {π : α → ℝ} (hπ : ∑ x, π x = 1) {Q : Matrix α α ℝ}
    (hQ : IsRateMatrix Q) (ℓa ℓb ℓc ℓd ℓx : ℝ) :
    ∑ xa, ∑ xb, ∑ xc, ∑ xd, quartetPatternProb π Q ℓa ℓb ℓc ℓd ℓx xa xb xc xd = 1 := by
  have row := cons_transition_row hQ
  have h4 : ∀ xa xb xc, ∑ xd, quartetPatternProb π Q ℓa ℓb ℓc ℓd ℓx xa xb xc xd =
      ∑ u, ∑ v, π u * transition Q ℓa u xa * transition Q ℓb u xb * transition Q ℓx u v *
        transition Q ℓc v xc := by
    intro xa xb xc
    simp only [quartetPatternProb]
    rw [cons_sum_comm3]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    rw [← Finset.mul_sum, row, mul_one]
  simp_rw [h4]
  have h3 : ∀ xa xb, ∑ xc, ∑ u, ∑ v, π u * transition Q ℓa u xa * transition Q ℓb u xb *
      transition Q ℓx u v * transition Q ℓc v xc =
      ∑ u, ∑ v, π u * transition Q ℓa u xa * transition Q ℓb u xb * transition Q ℓx u v := by
    intro xa xb
    rw [cons_sum_comm3]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    rw [← Finset.mul_sum, row, mul_one]
  simp_rw [h3]
  have h2 : ∀ xa, ∑ xb, ∑ u, ∑ v, π u * transition Q ℓa u xa * transition Q ℓb u xb *
      transition Q ℓx u v = ∑ u, ∑ v, π u * transition Q ℓa u xa * transition Q ℓx u v := by
    intro xa
    rw [cons_sum_comm3]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, row, mul_one]
  simp_rw [h2]
  rw [cons_sum_comm3]
  rw [← hπ]
  refine sum_congr rfl fun u _ => ?_
  have : ∀ v, ∑ x, π u * transition Q ℓa u x * transition Q ℓx u v = π u * transition Q ℓx u v :=
    fun v => by rw [← Finset.sum_mul, ← Finset.mul_sum, row, mul_one]
  simp_rw [this]
  rw [← Finset.mul_sum, row, mul_one]

theorem cons_quartetPatternProb_nonneg {π : α → ℝ} (hπ : ∀ x, 0 ≤ π x) {Q : Matrix α α ℝ}
    (hQ : IsRateMatrix Q) {ℓa ℓb ℓc ℓd ℓx : ℝ} (ha : 0 ≤ ℓa) (hb : 0 ≤ ℓb) (hc : 0 ≤ ℓc)
    (hd : 0 ≤ ℓd) (hx : 0 ≤ ℓx) (xa xb xc xd : α) :
    0 ≤ quartetPatternProb π Q ℓa ℓb ℓc ℓd ℓx xa xb xc xd := by
  have T := fun {ℓ : ℝ} (h : 0 ≤ ℓ) (u v : α) => Matrix.exp_smul_nonneg hQ.nonneg h u v
  unfold quartetPatternProb
  refine sum_nonneg fun u _ => sum_nonneg fun v _ => ?_
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hπ u) (T ha u xa))
    (T hb u xb)) (T hx u v)) (T hc v xc)) (T hd v xd)

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- **The pulley principle for one site** (`Phylogenetics.treePatternProb_quartet`). -/
theorem cons_isPulley_site {π : α → ℝ} {Q : Matrix α α ℝ}
    (hrev : IsReversible π Q) :
    cons_IsPulley Y (fun H len x => treePatternProb H len π Q x) (quartetPatternProb π Q) :=
  fun _ _ hH _ _ _ _ hX hd hab x => treePatternProb_quartet hH hrev hX hd hab x

/-- **The pulley principle for a pair of sites.** -/
theorem cons_isPulley_pair {π : α → ℝ} {Q : Matrix α α ℝ}
    (hrev : IsReversible π Q) :
    cons_IsPulley Y (fun H len x => treePairProb H len π Q x) (quartetPairProb π Q) := by
  intro H len hH a b c d hX hd hab x
  simp only [treePairProb, quartetPairProb]
  rw [treePatternProb_quartet hH hrev hX hd hab, treePatternProb_quartet hH hrev hX hd hab]

/-- The unrooted lengths of a tree with nonnegative lengths are nonnegative. -/
theorem cons_unrootedLen_nonneg {H : Finset (Finset Y)} {len : Finset Y → ℝ}
    (hlen : ∀ C ∈ H, C ≠ univ → 0 ≤ len C) (A : Finset Y) : 0 ≤ unrootedLen H len A :=
  sum_nonneg fun C hC => hlen C (mem_filter.1 hC).1 (mem_filter.1 hC).2.1

/-- **The site law is a probability law** on the rooted binary trees on four taxa with
nonnegative lengths. -/
theorem cons_siteLaw_prob {a b c d : Y} (hX : (univ : Finset Y) = {a, b, c, d})
    (hd : [a, b, c, d].Nodup) {π : α → ℝ} {Q : Matrix α α ℝ} (hQ : IsRateMatrix Q)
    (hrev : IsReversible π Q) (hπ0 : ∀ x, 0 ≤ π x)
    (hπ1 : ∑ x, π x = 1) {H : Finset (Finset Y)} (hH : IsBinaryHierarchy H)
    {len : Finset Y → ℝ} (hlen : ∀ C ∈ H, C ≠ univ → 0 ≤ len C) :
    (∀ x, 0 ≤ treePatternProb H len π Q x) ∧ ∑ x, treePatternProb H len π Q x = 1 := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := cons_nodup_four hd
  have hu := cons_unrootedLen_nonneg hlen
  have key : ∀ a' b' c' d' : Y, (univ : Finset Y) = {a', b', c', d'} → [a', b', c', d'].Nodup →
      ({a', b'} : Finset Y) ∈ unroot H →
      (∀ x, 0 ≤ treePatternProb H len π Q x) ∧ ∑ x, treePatternProb H len π Q x = 1 := by
    intro a' b' c' d' hX' hd' h
    have e := fun x => treePatternProb_quartet (len := len) hH hrev hX' hd' h x
    refine ⟨fun x => ?_, ?_⟩
    · rw [e]
      exact cons_quartetPatternProb_nonneg hπ0 hQ (hu _) (hu _) (hu _) (hu _) (hu _) _ _ _ _
    · simp_rw [e]
      rw [cons_sum_four hX' hd' (fun p q r t => quartetPatternProb π Q _ _ _ _ _ p q r t)]
      exact cons_quartetPatternProb_sum hπ1 hQ _ _ _ _ _
  rcases cons_topology hX hd hH with h | h | h
  · exact key a b c d hX hd h
  · refine key a c b d (by rw [hX]; ext z; simp only [mem_insert, mem_singleton]; tauto)
      (by simp [hab, hac, had, hbd, hcd, hbc.symm]) h
  · refine key a d b c (by rw [hX]; ext z; simp only [mem_insert, mem_singleton]; tauto)
      (by simp [hab, hac, had, hbc, hbd.symm, hcd.symm]) h

/-- **The law of a pair of sites is a probability law** on the rooted binary trees on four taxa
with nonnegative lengths. -/
theorem cons_pairLaw_prob {a b c d : Y} (hX : (univ : Finset Y) = {a, b, c, d})
    (hd : [a, b, c, d].Nodup) {π : α → ℝ} {Q : Matrix α α ℝ} (hQ : IsRateMatrix Q)
    (hrev : IsReversible π Q) (hπ0 : ∀ x, 0 ≤ π x)
    (hπ1 : ∑ x, π x = 1) {H : Finset (Finset Y)} (hH : IsBinaryHierarchy H)
    {len : Finset Y → ℝ} (hlen : ∀ C ∈ H, C ≠ univ → 0 ≤ len C) :
    (∀ x, 0 ≤ treePairProb H len π Q x) ∧ ∑ x, treePairProb H len π Q x = 1 := by
  obtain ⟨h0, h1⟩ := cons_siteLaw_prob hX hd hQ hrev hπ0 hπ1 hH hlen
  refine ⟨fun x => mul_nonneg (h0 _) (h0 _), ?_⟩
  unfold treePairProb
  refine (Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow Y (fun _ => α) (fun _ => α))
    (fun x => (treePatternProb H len π Q fun a => (x a).1) *
      treePatternProb H len π Q fun a => (x a).2)
    (fun p => treePatternProb H len π Q p.1 * treePatternProb H len π Q p.2)
    (fun x => rfl)).trans ?_
  rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum, h1, one_mul]

/-- The site law is measurable in the lengths. -/
theorem cons_measurable_siteLaw (π : α → ℝ) (Q : Matrix α α ℝ) (H : Finset (Finset Y))
    (x : Y → α) : Measurable fun len : Finset Y → ℝ => treePatternProb H len π Q x :=
  measurable_treePatternProb (β := Finset Y → ℝ) H (len := fun z => z) (π := fun _ => π)
    (Q := fun _ => Q) (fun C => measurable_pi_apply C) (fun _ => measurable_const)
    (fun _ _ => measurable_const) x

/-- The law of a pair of sites is measurable in the lengths. -/
theorem cons_measurable_pairLaw (π : α → ℝ) (Q : Matrix α α ℝ) (H : Finset (Finset Y))
    (x : Y → α × α) : Measurable fun len : Finset Y → ℝ => treePairProb H len π Q x :=
  (cons_measurable_siteLaw π Q H _).mul (cons_measurable_siteLaw π Q H _)

end Laws

/-! ### The pattern law on a tree is a probability law -/

section TotalMass

variable {α : Type*} [Fintype α] [DecidableEq α] {Z : Type*} [Fintype Z] [DecidableEq Z]

/-- The pattern law on a tree with nonnegative lengths is nonnegative. -/
theorem cons_treePatternProb_nonneg {H : Finset (Finset Z)} {len : Finset Z → ℝ}
    (hlen : ∀ A ∈ H, A ≠ univ → 0 ≤ len A) {π : α → ℝ} (hπ0 : ∀ i, 0 ≤ π i)
    {Q : Matrix α α ℝ} (hQ : IsRateMatrix Q) (x : Z → α) : 0 ≤ treePatternProb H len π Q x := by
  unfold treePatternProb
  refine sum_nonneg fun s _ => ?_
  by_cases h : ∀ (a : Z) (h : {a} ∈ H), s ⟨{a}, h⟩ = x a
  · rw [ite_eq_left h]
    refine mul_nonneg ?_ (prod_nonneg fun A _ => ?_)
    · by_cases hu : (univ : Finset Z) ∈ H
      · rw [dite_eq_left hu]; exact hπ0 _
      · rw [dite_eq_right hu]
    · by_cases hA : A.1 ≠ univ ∧ parentCluster H A.1 ∈ H
      · rw [dite_eq_left hA]; exact Matrix.exp_smul_nonneg hQ.nonneg (hlen A.1 A.2 hA.1) _ _
      · rw [dite_eq_right hA]; exact zero_le_one
  · rw [ite_eq_right h]

/-- The pattern law does not depend on the length above the root. -/
theorem cons_treePatternProb_congr {H : Finset (Finset Z)} {len len' : Finset Z → ℝ}
    (h : ∀ A ∈ H, A ≠ univ → len A = len' A) (π : α → ℝ) (Q : Matrix α α ℝ) (x : Z → α) :
    treePatternProb H len π Q x = treePatternProb H len' π Q x := by
  unfold treePatternProb
  refine sum_congr rfl fun s _ => ?_
  by_cases hc : ∀ (a : Z) (h : {a} ∈ H), s ⟨{a}, h⟩ = x a
  · rw [ite_eq_left hc, ite_eq_left hc]
    congr 1
    refine prod_congr rfl fun A _ => ?_
    by_cases hA : A.1 ≠ univ ∧ parentCluster H A.1 ∈ H
    · rw [dite_eq_left hA, dite_eq_left hA, h A.1 A.2 hA.1]
    · rw [dite_eq_right hA, dite_eq_right hA]
  · rw [ite_eq_right hc, ite_eq_right hc]

/-- The pattern law on a tree with one leaf is the law `π` of the state at the root. -/
theorem cons_treePatternProb_unique [Unique Z] {H : Finset (Finset Z)} (hH : IsHierarchy H)
    (len : Finset Z → ℝ) (π : α → ℝ) (Q : Matrix α α ℝ) (y : Z → α) :
    treePatternProb H len π Q y = π (y default) := by
  have hall : ∀ A ∈ H, A = univ := fun A hA => by
    obtain ⟨a, ha⟩ := hH.2.2.1 A hA
    ext z
    simp only [mem_univ, iff_true]
    rwa [Unique.eq_default z, ← Unique.eq_default a]
  let u : H := ⟨univ, hH.1⟩
  have hu : ∀ A : H, A = u := fun A => Subtype.ext (hall A.1 A.2)
  let _ : Unique H := ⟨⟨u⟩, hu⟩
  unfold treePatternProb
  refine (Fintype.sum_equiv (Equiv.funUnique H α) _ (fun c => if c = y default then π c else 0)
    fun s => ?_).trans ?_
  · have hprod : (∏ A : H, if hA : A.1 ≠ univ ∧ parentCluster H A.1 ∈ H then
        transition Q (len A.1) (s ⟨parentCluster H A.1, hA.2⟩) (s A) else 1) = 1 :=
      prod_eq_one fun A _ => dite_eq_right fun hA => hA.1 (hall A.1 A.2)
    have hleaf : (∀ (a : Z) (h : {a} ∈ H), s ⟨{a}, h⟩ = y a) ↔ s default = y default := by
      constructor
      · intro h
        have := h default (hH.2.1 default)
        rwa [show (⟨{default}, hH.2.1 default⟩ : H) = default from Subsingleton.elim _ _] at this
      · intro h a ha
        rw [show (⟨{a}, ha⟩ : H) = default from Subsingleton.elim _ _, Unique.eq_default a]
        exact h
    rw [dite_eq_left hH.1, hprod, mul_one, show (⟨univ, hH.1⟩ : H) = default from rfl]
    simp only [Equiv.funUnique_apply]
    by_cases h : s default = y default
    · rw [ite_eq_left (hleaf.2 h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (hleaf.1 h')), ite_eq_right h]
  · rw [Finset.sum_ite_eq' univ (y default) π, ite_eq_left (mem_univ _)]

/-- **The pattern law on a tree is a probability law** for a stationary distribution `π` of a rate
matrix `Q` and nonnegative lengths. -/
theorem cons_treePatternProb_sum [Nonempty Z] {H : Finset (Finset Z)} (hH : IsHierarchy H)
    {len : Finset Z → ℝ} {π : α → ℝ}
    {Q : Matrix α α ℝ} (hQ : IsRateMatrix Q) (hπs : IsStationary π Q) (hπ1 : ∑ i, π i = 1) :
    ∑ x, treePatternProb H len π Q x = 1 := by
  obtain ⟨z0⟩ := ‹Nonempty Z›
  set S : Finset Z := {z0}
  have hS : S.Nonempty := singleton_nonempty z0
  let _ : Unique S := ⟨⟨⟨z0, mem_singleton_self z0⟩⟩, fun z => Subtype.ext (mem_singleton.1 z.2)⟩
  have hfib : ∑ x, treePatternProb H len π Q x =
      ∑ y : S → α, ∑ x : Z → α with ∀ a : S, x a = y a, treePatternProb H len π Q x := by
    rw [← Finset.sum_fiberwise univ (fun x : Z → α => fun a : S => x a)]
    refine sum_congr rfl fun y _ => ?_
    congr 1
  rw [hfib]
  simp_rw [treePatternProb_marginal hH hQ hπs S hS,
    cons_treePatternProb_unique (hH.restrict S hS)]
  exact (Fintype.sum_equiv (Equiv.funUnique S α) _ π (fun y => rfl)).trans hπ1

/-- **The path lengths of the induced tree** with the summed lengths are those of the tree. -/
theorem cons_pathLength_restrict {H : Finset (Finset Z)} (S : Finset Z) (len : Finset Z → ℝ)
    {x y : Z} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
    cons_pathLength (restrictClusters S H) (restrictLen H len S) {⟨x, hx⟩, ⟨y, hy⟩} =
      cons_pathLength H len {x, y} := by
  have hcard : ∀ A : Finset Z,
      (A.subtype (· ∈ S) ∩ {⟨x, hx⟩, ⟨y, hy⟩}).card = (A ∩ {x, y}).card := by
    intro A
    rw [← card_map (Function.Embedding.subtype (· ∈ S))]
    congr 1
    ext z
    simp only [Finset.mem_map, Finset.mem_inter, Finset.mem_subtype, Finset.mem_insert,
      Finset.mem_singleton, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨w, ⟨hwA, hw⟩, rfl⟩
      rcases hw with rfl | rfl
      · exact ⟨hwA, Or.inl rfl⟩
      · exact ⟨hwA, Or.inr rfl⟩
    · rintro ⟨hzA, rfl | rfl⟩
      · exact ⟨⟨_, hx⟩, ⟨hzA, Or.inl rfl⟩, rfl⟩
      · exact ⟨⟨_, hy⟩, ⟨hzA, Or.inr rfl⟩, rfl⟩
  unfold cons_pathLength restrictLen
  set R' := ((restrictClusters S H).erase univ).filter
    (fun C => (C ∩ {⟨x, hx⟩, ⟨y, hy⟩}).card = 1)
  set s' := (H.erase univ).filter fun A => (A ∩ {x, y}).card = 1
  have hmaps : ∀ A ∈ s', A.subtype (· ∈ S) ∈ R' := by
    intro A hA
    obtain ⟨hA1, hA2⟩ := mem_filter.1 hA
    obtain ⟨hAu, hAH⟩ := mem_erase.1 hA1
    refine mem_filter.2 ⟨mem_erase.2 ⟨fun h => ?_, ?_⟩, by rw [hcard]; exact hA2⟩
    · have h' := hcard A
      rw [h, univ_inter, hA2, card_pair (fun h => hxy (congrArg Subtype.val h))] at h'
      omega
    · refine subtype_mem_restrictClusters hAH ?_
      obtain ⟨z, hz⟩ := card_pos.1 (show 0 < (A ∩ {x, y}).card by omega)
      rw [mem_inter, mem_insert, mem_singleton] at hz
      rcases hz.2 with rfl | rfl
      · exact ⟨_, mem_inter.2 ⟨hz.1, hx⟩⟩
      · exact ⟨_, mem_inter.2 ⟨hz.1, hy⟩⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun C hC => ?_
  have hC1 := (Finset.mem_filter.1 hC).2
  congr 1
  ext A
  simp only [s', Finset.mem_filter, Finset.mem_erase]
  constructor
  · intro h
    refine ⟨⟨⟨h.2.1, h.1⟩, ?_⟩, h.2.2⟩
    rw [← hcard, h.2.2]
    exact hC1
  · intro h
    exact ⟨h.1.1.2, h.1.1.1, h.2⟩

/-- The induced tree of a rooted binary tree is binary. -/
theorem cons_isBinaryHierarchy_restrict {H : Finset (Finset Z)} (hH : IsBinaryHierarchy H)
    (S : Finset Z) (hS : S.Nonempty) : IsBinaryHierarchy (restrictClusters S H) := by
  let σH : SpeciesTree Z :=
    { clusters := H
      univ_mem := hH.1.1
      singleton_mem := hH.1.2.1
      nonempty_of_mem := hH.1.2.2.1
      laminar := hH.1.2.2.2
      length := fun _ => 1
      length_pos := fun _ _ _ => one_pos }
  have hb : σH.IsBinary := (σH.isBinary_iff_isBinaryHierarchy).2 hH
  have := (SpeciesTree.isBinary_iff_isBinaryHierarchy _).1 (SpeciesTree.restrict_isBinary hb S hS)
  rwa [SpeciesTree.restrict_clusters] at this

/-- The law of a pair of sites on a tree is a probability law. -/
theorem cons_treePairProb_sum [Nonempty Z] {H : Finset (Finset Z)} (hH : IsHierarchy H)
    {len : Finset Z → ℝ} (hlen : ∀ A ∈ H, A ≠ univ → 0 ≤ len A) {π : α → ℝ}
    {Q : Matrix α α ℝ} (hQ : IsRateMatrix Q) (hπs : IsStationary π Q) (hπ0 : ∀ i, 0 ≤ π i)
    (hπ1 : ∑ i, π i = 1) :
    (∀ x, 0 ≤ treePairProb H len π Q x) ∧ ∑ x, treePairProb H len π Q x = 1 := by
  have h0 := cons_treePatternProb_nonneg hlen hπ0 hQ (H := H)
  have h1 := cons_treePatternProb_sum (len := len) hH hQ hπs hπ1
  refine ⟨fun x => mul_nonneg (h0 _) (h0 _), ?_⟩
  unfold treePairProb
  refine (Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow Z (fun _ => α) (fun _ => α))
    (fun x => (treePatternProb H len π Q fun a => (x a).1) *
      treePatternProb H len π Q fun a => (x a).2)
    (fun p => treePatternProb H len π Q p.1 * treePatternProb H len π Q p.2)
    (fun x => rfl)).trans ?_
  rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum, h1, one_mul]

/-- **Summing the site law over the taxa outside `T`** (`Phylogenetics.treePatternProb_marginal`):
the expectation of a function of the states at `T` is its expectation under the law on the
induced tree. -/
theorem cons_sum_restrict_site {H : Finset (Finset Z)} (hH : IsHierarchy H) {len : Finset Z → ℝ}
    {π : α → ℝ} {Q : Matrix α α ℝ}
    (hQ : IsRateMatrix Q) (hπs : IsStationary π Q) (T : Finset Z) (hT : T.Nonempty)
    (f : (T → α) → ℝ) :
    ∑ x : Z → α, treePatternProb H len π Q x * f (fun a : T => x a) =
      ∑ y : T → α, treePatternProb (restrictClusters T H) (restrictLen H len T) π Q y * f y := by
  rw [← Finset.sum_fiberwise univ (fun x : Z → α => fun a : T => x a)]
  refine sum_congr rfl fun y _ => ?_
  have h1 : ∑ x ∈ univ with (fun a : T => x a) = y, treePatternProb H len π Q x *
      f (fun a : T => x a) =
      (∑ x ∈ univ with (fun a : T => x a) = y, treePatternProb H len π Q x) * f y := by
    rw [sum_mul]
    refine sum_congr rfl fun x hx => ?_
    rw [(mem_filter.1 hx).2]
  rw [h1, ← treePatternProb_marginal hH hQ hπs T hT y]
  congr 2

/-- The same for the law of a pair of sites. -/
theorem cons_sum_restrict_pair {H : Finset (Finset Z)} (hH : IsHierarchy H) {len : Finset Z → ℝ}
    {π : α → ℝ} {Q : Matrix α α ℝ}
    (hQ : IsRateMatrix Q) (hπs : IsStationary π Q) (T : Finset Z) (hT : T.Nonempty)
    (f : (T → α × α) → ℝ) :
    ∑ x : Z → α × α, treePairProb H len π Q x * f (fun a : T => x a) =
      ∑ y : T → α × α, treePairProb (restrictClusters T H) (restrictLen H len T) π Q y * f y := by
  set P := treePatternProb H len π Q
  set P' := treePatternProb (restrictClusters T H) (restrictLen H len T) π Q
  have eL := Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow Z (fun _ => α) (fun _ => α))
    (fun x => treePairProb H len π Q x * f (fun a : T => x a))
    (fun q => P q.1 * P q.2 * f (fun a : T => (q.1 a, q.2 a))) (fun x => rfl)
  have eR := Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow T (fun _ => α) (fun _ => α))
    (fun y => treePairProb (restrictClusters T H) (restrictLen H len T) π Q y * f y)
    (fun q => P' q.1 * P' q.2 * f (fun a => (q.1 a, q.2 a))) (fun y => rfl)
  rw [eL, eR, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have step1 : ∀ x₁ : Z → α, ∑ x₂ : Z → α, P x₁ * P x₂ * f (fun a : T => (x₁ a, x₂ a)) =
      P x₁ * ∑ y₂ : T → α, P' y₂ * f (fun a : T => (x₁ a, y₂ a)) := by
    intro x₁
    rw [← cons_sum_restrict_site hH hQ hπs T hT (fun y₂ => f (fun a : T => (x₁ a, y₂ a))),
      mul_sum]
    exact sum_congr rfl fun x₂ _ => by ring
  simp_rw [step1]
  rw [show (∑ x₁ : Z → α, P x₁ * ∑ y₂ : T → α, P' y₂ * f (fun a : T => (x₁ a, y₂ a))) =
      ∑ y₂ : T → α, P' y₂ * ∑ x₁ : Z → α, P x₁ * f (fun a : T => (x₁ a, y₂ a)) by
    simp_rw [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring]
  rw [sum_comm]
  refine sum_congr rfl fun y₂ _ => ?_
  rw [cons_sum_restrict_site hH hQ hπs T hT (fun y₁ => f (fun a : T => (y₁ a, y₂ a))),
    mul_sum]
  exact sum_congr rfl fun y₁ _ => by ring

/-- **The excesses of the expected weights on a tree on any set of taxa, through the induced tree
on four of them** (`cons_givenTree_gaps` after summing over the other taxa). -/
theorem cons_givenTree_gaps_restrict {β : Type*} [Fintype β]
    {lawZ : Finset (Finset Z) → (Finset Z → ℝ) → (Z → β) → ℝ} {T : Finset Z}
    {lawT : Finset (Finset T) → (Finset T → ℝ) → (T → β) → ℝ}
    {qlaw : ℝ → ℝ → ℝ → ℝ → ℝ → β → β → β → β → ℝ} {H : Finset (Finset Z)}
    {len : Finset Z → ℝ}
    (hmarg : ∀ f : (T → β) → ℝ, ∑ x : Z → β, lawZ H len x * f (fun a : T => x a) =
      ∑ y, lawT (restrictClusters T H) (restrictLen H len T) y * f y)
    (hpul : cons_IsPulley T lawT qlaw) {w : β → β → β → β → ℝ} (hw : IsQuartetSymmetric w)
    {F : ℝ → ℝ → ℝ} (hF0 : ∀ L, F L 0 = 0) (hgap : cons_HasGap qlaw w F)
    {a b c d : Z} (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hd : d ∈ T)
    (hT : T = {a, b, c, d}) (hnd : [a, b, c, d].Nodup)
    (hH' : IsBinaryHierarchy (restrictClusters T H)) :
    cons_givenTree lawZ H len a b c d w - cons_givenTree lawZ H len a b c d (toACBD w) =
      cons_gapAB F (cons_pathLength H len {a, b} + cons_pathLength H len {c, d},
        cons_pathLength H len {a, c} + cons_pathLength H len {b, d},
        cons_pathLength H len {a, d} + cons_pathLength H len {b, c}) ∧
    cons_givenTree lawZ H len a b c d (toACBD w) - cons_givenTree lawZ H len a b c d (toADBC w) =
      cons_gapAC F (cons_pathLength H len {a, b} + cons_pathLength H len {c, d},
        cons_pathLength H len {a, c} + cons_pathLength H len {b, d},
        cons_pathLength H len {a, d} + cons_pathLength H len {b, c}) := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := cons_nodup_four hnd
  have e : ∀ v : β → β → β → β → ℝ, cons_givenTree lawZ H len a b c d v =
      cons_givenTree lawT (restrictClusters T H) (restrictLen H len T) ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩
        ⟨d, hd⟩ v := fun v =>
    hmarg (fun y => v (y ⟨a, ha⟩) (y ⟨b, hb⟩) (y ⟨c, hc⟩) (y ⟨d, hd⟩))
  have hX' : (univ : Finset T) = {⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩} := by
    ext ⟨z, hz⟩
    simp only [mem_univ, true_iff, mem_insert, mem_singleton, Subtype.mk.injEq]
    rw [hT] at hz
    simpa using hz
  have hnd' : [(⟨a, ha⟩ : T), ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩].Nodup :=
    List.Nodup.of_map Subtype.val hnd
  obtain ⟨g1, g2⟩ := cons_givenTree_gaps hpul hw hF0 hgap hX' hnd' hH' (restrictLen H len T)
  rw [cons_pathLength_restrict T len ha hb hab, cons_pathLength_restrict T len hc hd hcd,
    cons_pathLength_restrict T len ha hc hac, cons_pathLength_restrict T len hb hd hbd,
    cons_pathLength_restrict T len ha hd had, cons_pathLength_restrict T len hb hc hbc] at g1 g2
  rw [e, e, e]
  exact ⟨g1, g2⟩

end TotalMass

/-! ### The schemes of CASTER: Proposition 2 and the weights -/

section SchemeFacts

/-- The excess of Proposition 2, `γ e^{-α L} (1 - e^{-β x})`. -/
theorem cons_excess_props {α β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) :
    (∀ L, γ * Real.exp (-α * L) * (1 - Real.exp (-β * 0)) = 0) ∧
    ∀ L x, 0 < x → 0 < γ * Real.exp (-α * L) * (1 - Real.exp (-β * x)) := by
  refine ⟨fun L => by simp, fun L x hx => ?_⟩
  refine mul_pos (mul_pos hγ (Real.exp_pos _)) (sub_pos.2 (Real.exp_lt_one_iff.2 ?_))
  nlinarith

/-- The weights of CASTER-site's schemes are symmetric. -/
theorem isQuartetSymmetric_siteWeight {s : SiteScheme} (hs : s.IsCaster) :
    IsQuartetSymmetric s.w := by
  rcases hs with ⟨-, -, hw⟩ | ⟨κ, -, -, -, hw⟩
  · rw [hw]; exact isQuartetSymmetric_jcWeight
  · rw [hw]; exact isQuartetSymmetric_f84Weight _

/-- The weights of CASTER-pair's schemes are symmetric. -/
theorem isQuartetSymmetric_pairWeight {s : PairScheme} (hs : s.IsCaster) :
    IsQuartetSymmetric s.w := by
  obtain ⟨α, β, γ, δ, ⟨-, -, hw⟩ | ⟨-, -, hw⟩ | ⟨-, -, hw⟩⟩ := hs <;> rw [hw] <;>
    exact isQuartetSymmetric_lmWeight _ _

/-- **The weights of CASTER-site's schemes are bounded by `2`** (premise 2, `weights_bounded`). -/
theorem abs_siteWeight_le {s : SiteScheme} (hs : s.IsCaster) (xa xb xc xd : Nucleotide) :
    |s.w xa xb xc xd| ≤ 2 := by
  rcases hs with ⟨-, -, hw⟩ | ⟨κ, -, hπ, -, hw⟩
  · rw [hw]; exact (weights_bounded isPosDistribution_uniformFreq).1 xa xb xc xd
  · rw [hw]; exact (weights_bounded hπ).2.1 xa xb xc xd

/-- **The weights of CASTER-pair's schemes are bounded by `2`** (premise 2, `weights_bounded`). -/
theorem abs_pairWeight_le {s : PairScheme} (hs : s.IsCaster)
    (xa xb xc xd : Nucleotide × Nucleotide) : |s.w xa xb xc xd| ≤ 2 := by
  have hπ := (cons_isRateMatrix_of_isGTR (cons_isGTR_of_pairCaster hs)).2.2.2
  obtain ⟨α, β, γ, δ, ⟨-, -, hw⟩ | ⟨-, -, hw⟩ | ⟨-, -, hw⟩⟩ := hs <;> rw [hw]
  · exact (weights_bounded hπ).2.2.1 xa xb xc xd
  · exact (weights_bounded hπ).2.2.2.1 xa xb xc xd
  · exact (weights_bounded hπ).2.2.2.2 xa xb xc xd

/-- **The facts on a CASTER-site scheme that Proposition 1 uses**: Proposition 2 with the excess
`F`, the symmetry and the bound of the weights. -/
theorem cons_site_scheme {s : SiteScheme} (hs : s.IsCaster) :
    ∃ F : ℝ → ℝ → ℝ, (∀ L, F L 0 = 0) ∧ (∀ L x, 0 < x → 0 < F L x) ∧
      cons_HasGap (quartetPatternProb s.π s.Q) s.w F ∧ IsQuartetSymmetric s.w ∧
      ∀ xa xb xc xd, |s.w xa xb xc xd| ≤ 2 := by
  obtain ⟨α, β, γ, -, hβ, hγ, h⟩ := prop2_site hs
  obtain ⟨hF0, hFpos⟩ := cons_excess_props (α := α) hβ hγ
  exact ⟨fun L x => γ * Real.exp (-α * L) * (1 - Real.exp (-β * x)), hF0, hFpos,
    fun ℓa ℓb ℓc ℓd ℓx => h ℓa ℓb ℓc ℓd ℓx, isQuartetSymmetric_siteWeight hs,
    abs_siteWeight_le hs⟩

/-- **The facts on a CASTER-pair scheme that Proposition 1 uses.** -/
theorem cons_pair_scheme {s : PairScheme} (hs : s.IsCaster) :
    ∃ F : ℝ → ℝ → ℝ, (∀ L, F L 0 = 0) ∧ (∀ L x, 0 < x → 0 < F L x) ∧
      cons_HasGap (quartetPairProb s.π s.Q) s.w F ∧ IsQuartetSymmetric s.w ∧
      ∀ xa xb xc xd, |s.w xa xb xc xd| ≤ 2 := by
  obtain ⟨α, β, γ, -, hβ, hγ, h⟩ := prop2_pair hs
  obtain ⟨hF0, hFpos⟩ := cons_excess_props (α := α) hβ hγ
  exact ⟨fun L x => γ * Real.exp (-α * L) * (1 - Real.exp (-β * x)), hF0, hFpos,
    fun ℓa ℓb ℓc ℓd ℓx => h ℓa ℓb ℓc ℓd ℓx, isQuartetSymmetric_pairWeight hs,
    abs_pairWeight_le hs⟩

end SchemeFacts

/-- **Deep coalescence, main text p. 8** (`main:no-ils-same`): "Without deep
coalescence, the gene tree topology matches `S` and site patterns have a higher expected weight for
`S` than the alternatives. With deep coalescence, the expected scores of all three topologies are
the same." The first part almost surely: without deep coalescence the gene tree has the topology
`ab|cd`; the second as expectations over the event of deep coalescence. -/
theorem deep_coalescence_site {S : QuartetSpeciesTree} (hS : S.IsValid) (hf : 0 < S.f)
    {s : SiteScheme} (hs : s.IsCaster) {ρ : RateField} (hρ : IsQuartetRate ρ) :
    (∀ᵐ ω ∂sourcesLaw, ¬ IsDeep S (S.geneTree ω) →
      ({0, 1} : Finset (Fin 4)) ∈ unroot (S.geneTree ω).tree.clusters) ∧
    (∫ ω in {ω | IsDeep S (S.geneTree ω)},
        siteGivenTree (S.suGeneTree ρ (S.geneTree ω)) s s.w ∂sourcesLaw =
      ∫ ω in {ω | IsDeep S (S.geneTree ω)},
        siteGivenTree (S.suGeneTree ρ (S.geneTree ω)) s (toACBD s.w) ∂sourcesLaw) ∧
    (∫ ω in {ω | IsDeep S (S.geneTree ω)},
        siteGivenTree (S.suGeneTree ρ (S.geneTree ω)) s (toACBD s.w) ∂sourcesLaw =
      ∫ ω in {ω | IsDeep S (S.geneTree ω)},
        siteGivenTree (S.suGeneTree ρ (S.geneTree ω)) s (toADBC s.w) ∂sourcesLaw) := by
  obtain ⟨hQ, -, hrev, hπ⟩ := cons_isRateMatrix_of_isGTR (cons_isGTR_of_siteCaster hs)
  obtain ⟨F, hF0, hFpos, hgap, hw, hB⟩ := cons_site_scheme hs
  have h := cons_prop1_four (law := fun H len x => treePatternProb H len s.π s.Q x)
    (cons_isPulley_site hrev) hw hF0 hFpos hgap hB
    (fun H len hH hlen => cons_siteLaw_prob (a := 0) (b := 1) (c := 2) (d := 3)
      (by decide) (by decide) hQ hrev
      (fun x => (hπ.1 x).le) hπ.2 hH hlen)
    (fun H x => cons_measurable_siteLaw _ _ H x) hS hf hρ
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- The same for pairs of sites (`main:no-ils-same`). -/
theorem deep_coalescence_pair {S : QuartetSpeciesTree} (hS : S.IsValid) (hf : 0 < S.f)
    {s : PairScheme} (hs : s.IsCaster) {ρ : RateField} (hρ : IsQuartetRate ρ) :
    (∫ ω in {ω | IsDeep S (S.geneTree ω)},
        pairGivenTree (S.suGeneTree ρ (S.geneTree ω)) s s.w ∂sourcesLaw =
      ∫ ω in {ω | IsDeep S (S.geneTree ω)},
        pairGivenTree (S.suGeneTree ρ (S.geneTree ω)) s (toACBD s.w) ∂sourcesLaw) ∧
    (∫ ω in {ω | IsDeep S (S.geneTree ω)},
        pairGivenTree (S.suGeneTree ρ (S.geneTree ω)) s (toACBD s.w) ∂sourcesLaw =
      ∫ ω in {ω | IsDeep S (S.geneTree ω)},
        pairGivenTree (S.suGeneTree ρ (S.geneTree ω)) s (toADBC s.w) ∂sourcesLaw) := by
  obtain ⟨hQ, -, hrev, hπ⟩ := cons_isRateMatrix_of_isGTR (cons_isGTR_of_pairCaster hs)
  obtain ⟨F, hF0, hFpos, hgap, hw, hB⟩ := cons_pair_scheme hs
  have h := cons_prop1_four (law := fun H len x => treePairProb H len s.π s.Q x)
    (cons_isPulley_pair hrev) hw hF0 hFpos hgap hB
    (fun H len hH hlen => cons_pairLaw_prob (a := 0) (b := 1) (c := 2) (d := 3)
      (by decide) (by decide) hQ hrev
      (fun x => (hπ.1 x).le) hπ.2 hH hlen)
    (fun H x => cons_measurable_pairLaw _ _ H x) hS hf hρ
  exact ⟨h.2.1, h.2.2.1⟩

/-- **The species quartet is the most likely gene quartet** (`main:msc-quartet`, main text p. 2):
"for any four species (a quartet), the most likely gene tree is the species tree under the
multi-species coalescent". From lean4-astral (`External.Astral.quartet_prob_lt`). -/
theorem main_msc_quartet {σ : SpeciesTree X} (hσ : σ.IsBinary) {s r : QuartetTree X}
    (hs : Displays (unroot σ.clusters) s) (hr : r ∈ s.alternatives) :
    displayCF (σ.rootedDist id) unroot r < displayCF (σ.rootedDist id) unroot s :=
  External.Astral.quartet_prob_lt hσ hs hr

/-- **Proposition 1** (`prop1`, eq. S16), for single sites. On the four-taxon species tree `S`
with topology `ab|cd` (`a, b, c, d = 0, 1, 2, 3`; the caterpillar `(((a, b), c), d)` or the balanced
tree `((a, b), (c, d))`, which are the two cases of the proof up to relabelling) with a positive
internal branch, for a gene with a CASTER-site scheme and an admissible rate field, the expected
weight of `ab|cd` is larger than that of `ac|bd`, which equals that of `ad|bc`. -/
theorem prop1_site {S : QuartetSpeciesTree} (hS : S.IsValid) (hf : 0 < S.f) {s : SiteScheme}
    (hs : s.IsCaster) {ρ : RateField} (hρ : IsQuartetRate ρ) :
    ∫ ω, siteGivenTree (S.suGeneTree ρ (S.geneTree ω)) s (toACBD s.w) ∂sourcesLaw <
        ∫ ω, siteGivenTree (S.suGeneTree ρ (S.geneTree ω)) s s.w ∂sourcesLaw ∧
      ∫ ω, siteGivenTree (S.suGeneTree ρ (S.geneTree ω)) s (toACBD s.w) ∂sourcesLaw =
        ∫ ω, siteGivenTree (S.suGeneTree ρ (S.geneTree ω)) s (toADBC s.w) ∂sourcesLaw := by
  obtain ⟨hQ, -, hrev, hπ⟩ := cons_isRateMatrix_of_isGTR (cons_isGTR_of_siteCaster hs)
  obtain ⟨F, hF0, hFpos, hgap, hw, hB⟩ := cons_site_scheme hs
  have h := cons_prop1_four (law := fun H len x => treePatternProb H len s.π s.Q x)
    (cons_isPulley_site hrev) hw hF0 hFpos hgap hB
    (fun H len hH hlen => cons_siteLaw_prob (a := 0) (b := 1) (c := 2) (d := 3)
      (by decide) (by decide) hQ hrev
      (fun x => (hπ.1 x).le) hπ.2 hH hlen)
    (fun H x => cons_measurable_siteLaw _ _ H x) hS hf hρ
  exact ⟨h.2.2.2.1, h.2.2.2.2⟩

/-- **Proposition 1** (`prop1`, eq. S16), for pairs of sites under the LM models. -/
theorem prop1_pair {S : QuartetSpeciesTree} (hS : S.IsValid) (hf : 0 < S.f) {s : PairScheme}
    (hs : s.IsCaster) {ρ : RateField} (hρ : IsQuartetRate ρ) :
    ∫ ω, pairGivenTree (S.suGeneTree ρ (S.geneTree ω)) s (toACBD s.w) ∂sourcesLaw <
        ∫ ω, pairGivenTree (S.suGeneTree ρ (S.geneTree ω)) s s.w ∂sourcesLaw ∧
      ∫ ω, pairGivenTree (S.suGeneTree ρ (S.geneTree ω)) s (toACBD s.w) ∂sourcesLaw =
        ∫ ω, pairGivenTree (S.suGeneTree ρ (S.geneTree ω)) s (toADBC s.w) ∂sourcesLaw := by
  obtain ⟨hQ, -, hrev, hπ⟩ := cons_isRateMatrix_of_isGTR (cons_isGTR_of_pairCaster hs)
  obtain ⟨F, hF0, hFpos, hgap, hw, hB⟩ := cons_pair_scheme hs
  have h := cons_prop1_four (law := fun H len x => treePairProb H len s.π s.Q x)
    (cons_isPulley_pair hrev) hw hF0 hFpos hgap hB
    (fun H len hH hlen => cons_pairLaw_prob (a := 0) (b := 1) (c := 2) (d := 3)
      (by decide) (by decide) hQ hrev
      (fun x => (hπ.1 x).le) hπ.2 hH hlen)
    (fun H x => cons_measurable_pairLaw _ _ H x) hS hf hρ
  exact ⟨h.2.2.2.1, h.2.2.2.2⟩

/-! ### Theorem 1 -/

/-- **The conditions of Remark 2** on the rates of a gene: under the law `ν` of the parameters,
each rate is positive (Remark 2 (2)) and locally integrable along each branch (which Remark 2 (1),
uniform boundedness, gives), and the rate field depends measurably on the draw. -/
structure IsRateLaw {Ω' : Type*} [MeasurableSpace Ω'] (ν : Measure Ω') (ρ : Ω' → MSCRateField X) :
    Prop where
  probability : IsProbabilityMeasure ν
  measurable : ∀ D, Measurable fun p : Ω' × ℝ => ρ p.1 D p.2
  pos : ∀ ω D h, 0 < ρ ω D h
  intervalIntegrable : ∀ ω D a b, IntervalIntegrable (ρ ω D) volume a b

/-- **The conditions of Remark 2** on the scheme of a gene, for CASTER-site: each is a
CASTER-site scheme (Remark 2 (3)), depending measurably on the draw. -/
structure IsSiteSchemeLaw {Ω' : Type*} [MeasurableSpace Ω'] (s : Ω' → SiteScheme) : Prop where
  caster : ∀ ω, (s ω).IsCaster
  measurable_π : ∀ x, Measurable fun ω => (s ω).π x
  measurable_Q : ∀ x y, Measurable fun ω => (s ω).Q x y
  measurable_w : ∀ xa xb xc xd, Measurable fun ω => (s ω).w xa xb xc xd

/-- The same for CASTER-pair. -/
structure IsPairSchemeLaw {Ω' : Type*} [MeasurableSpace Ω'] (s : Ω' → PairScheme) : Prop where
  caster : ∀ ω, (s ω).IsCaster
  measurable_π : ∀ x, Measurable fun ω => (s ω).π x
  measurable_Q : ∀ x y, Measurable fun ω => (s ω).Q x y
  measurable_w : ∀ xa xb xc xd, Measurable fun ω => (s ω).w xa xb xc xd

/-- The law of the pattern of one gene, given its probabilities, as a measure. -/
def patternMeasure {α : Type*} [Fintype α] [MeasurableSpace α] (p : α → ℝ) : Measure α :=
  ∑ x, ENNReal.ofReal (p x) • Measure.dirac x

/-- **The law of the data of one gene** for CASTER-site: its sources and parameters `p`, drawn
from `mscSourcesLaw X ⊗ ν`, and the site pattern on its gene tree. -/
def siteGeneLaw (σ : SpeciesTree X) {Ω' : Type*} [MeasurableSpace Ω'] (ν : Measure Ω')
    (ρ : Ω' → MSCRateField X) (s : Ω' → SiteScheme) :
    Measure ((MSCSources X × Ω') × (X → Nucleotide)) :=
  ((mscSourcesLaw X).prod ν).bind fun p =>
    (Measure.dirac p).prod
      (patternMeasure fun x => sitePatternProb (mscVariableGeneTree σ ρ p) (s p.2).π (s p.2).Q x)

/-- The law of the data of one gene for CASTER-pair. -/
def pairGeneLaw (σ : SpeciesTree X) {Ω' : Type*} [MeasurableSpace Ω'] (ν : Measure Ω')
    (ρ : Ω' → MSCRateField X) (s : Ω' → PairScheme) :
    Measure ((MSCSources X × Ω') × (X → Nucleotide × Nucleotide)) :=
  ((mscSourcesLaw X).prod ν).bind fun p =>
    (Measure.dirac p).prod
      (patternMeasure fun x => pairPatternProb (mscVariableGeneTree σ ρ p) (s p.2).π (s p.2).Q x)

/-- The clusters of a built timed tree form a rooted binary tree on its taxa. -/
theorem cons_isBinaryClusterTree_of_built {Z : Type*} [Fintype Z] [DecidableEq Z]
    {T : TimedTree Z} (hT : T.Built) : IsBinaryClusterTree univ T.tree.leafSet T.tree.clusters := by
  induction hT with
  | leaf x h => exact IsBinaryClusterTree.leaf x
  | join hu hv hd _ _ ihu ihv =>
    rw [Phylogenetics.TimedTree.clusters_join, Phylogenetics.TimedTree.leafSet_join]
    exact IsBinaryClusterTree.node (mem_univ _) (mem_univ _) hd ihu ihv

/-- **The gene tree of the multispecies coalescent** is almost surely a rooted binary tree on all
the taxa, with nonnegative SU lengths for every nonnegative rate field. -/
theorem cons_ae_mscGeneTree (σ : SpeciesTree X) :
    ∀ᵐ ω ∂(mscSourcesLaw X), IsBinaryHierarchy (mscGeneTree σ ω).tree.clusters ∧
      ∀ r : MSCRateField X, (∀ D h, 0 ≤ r D h) → ∀ A ∈ (mscGeneTree σ ω).tree.clusters,
        A ≠ univ → 0 ≤ mscSuLength σ r (mscGeneTree σ ω) A := by
  filter_upwards [ae_mscGeneTree_spec σ] with ω hω
  obtain ⟨hB, hl, -⟩ := hω
  have h := cons_isBinaryClusterTree_of_built hB
  rw [hl] at h
  refine ⟨isBinaryHierarchy_iff_card_childClusters.2 ⟨h.isHierarchy, h.binary⟩, ?_⟩
  intro r hr A hA hAu
  have hAe : A ∈ (Wastral.TimedTree.toGeneTreeData (mscGeneTree σ ω)).edges :=
    mem_erase.2 ⟨fun h' => hAu (h'.trans hl), hA⟩
  have := Wastral.TimedTree.Built.len_nonneg hB A hAe
  simp only [TimedTree.toGeneTreeData, sub_nonneg] at this
  exact intervalIntegral.integral_nonneg this fun u _ => hr _ _

/-- The law of the data given the sources and the parameters has mass one when the pattern law is
a probability law. -/
theorem cons_dirac_prod_patternMeasure_univ {E α : Type*} [MeasurableSpace E] [Fintype α]
    [MeasurableSpace α] {P : α → ℝ} (hP0 : ∀ x, 0 ≤ P x) (hP1 : ∑ x, P x = 1) (p : E) :
    (Measure.dirac p).prod (patternMeasure P) Set.univ = 1 := by
  have : IsFiniteMeasure (patternMeasure P) := isFiniteMeasure_sum_dirac P
  rw [← Set.univ_prod_univ, Measure.prod_prod, measure_univ, one_mul]
  simp only [patternMeasure, sum_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => hP0 x), hP1, ENNReal.ofReal_one]

/-- A probability measure bound with a measurable kernel of mass one almost everywhere is a
probability measure. -/
theorem cons_isProbabilityMeasure_bind {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    {μ : Measure E} [IsProbabilityMeasure μ] {κ : E → Measure F} (hκ : Measurable κ)
    (h1 : ∀ᵐ p ∂μ, κ p Set.univ = 1) : IsProbabilityMeasure (μ.bind κ) := by
  constructor
  rw [Measure.bind_apply MeasurableSet.univ hκ.aemeasurable, lintegral_congr_ae h1,
    lintegral_const, measure_univ, one_mul]

/-- A species tree has a taxon. -/
theorem cons_nonempty_of_speciesTree (σ : SpeciesTree X) : Nonempty X := by
  obtain ⟨x, -⟩ := σ.nonempty_of_mem univ σ.univ_mem
  exact ⟨x⟩

/-- **The law of the data of one gene is a probability measure** for any GTR scheme drawn
measurably. -/
theorem cons_isProbabilityMeasure_siteGeneLaw {σ : SpeciesTree X} {Ω' : Type*}
    [MeasurableSpace Ω'] {ν : Measure Ω'} {ρ : Ω' → MSCRateField X} {s : Ω' → SiteScheme}
    (hρ : IsRateLaw ν ρ) (hg : ∀ ω, IsGTR (s ω).π (s ω).Q)
    (hπ : ∀ x, Measurable fun ω => (s ω).π x) (hQ : ∀ x y, Measurable fun ω => (s ω).Q x y) :
    IsProbabilityMeasure (siteGeneLaw σ ν ρ s) := by
  have := hρ.probability
  have := cons_nonempty_of_speciesTree σ
  refine cons_isProbabilityMeasure_bind (measurable_dirac_prod_sum_dirac fun x =>
    measurable_sitePatternProb σ hρ.measurable hπ hQ x) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (cons_ae_mscGeneTree σ)] with p hp
  obtain ⟨hR, hrev, -, hpos⟩ := cons_isRateMatrix_of_isGTR (hg p.2)
  have hlen := hp.2 (ρ p.2) fun D h => (hρ.pos p.2 D h).le
  exact cons_dirac_prod_patternMeasure_univ
    (cons_treePatternProb_nonneg hlen (fun i => (hpos.1 i).le) hR)
    (cons_treePatternProb_sum hp.1.1 hR hrev hpos.2) p

/-- The same for pairs of sites. -/
theorem cons_isProbabilityMeasure_pairGeneLaw {σ : SpeciesTree X} {Ω' : Type*}
    [MeasurableSpace Ω'] {ν : Measure Ω'} {ρ : Ω' → MSCRateField X} {s : Ω' → PairScheme}
    (hρ : IsRateLaw ν ρ) (hg : ∀ ω, IsGTR (s ω).π (s ω).Q)
    (hπ : ∀ x, Measurable fun ω => (s ω).π x) (hQ : ∀ x y, Measurable fun ω => (s ω).Q x y) :
    IsProbabilityMeasure (pairGeneLaw σ ν ρ s) := by
  have := hρ.probability
  have := cons_nonempty_of_speciesTree σ
  refine cons_isProbabilityMeasure_bind (measurable_dirac_prod_sum_dirac fun x =>
    measurable_pairPatternProb σ hρ.measurable hπ hQ x) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (cons_ae_mscGeneTree σ)] with p hp
  obtain ⟨hR, hrev, -, hpos⟩ := cons_isRateMatrix_of_isGTR (hg p.2)
  have hlen := hp.2 (ρ p.2) fun D h => (hρ.pos p.2 D h).le
  have h0 := cons_treePatternProb_nonneg hlen (fun i => (hpos.1 i).le) hR
  have h1 := cons_treePatternProb_sum (len := mscSuLength σ (ρ p.2) (mscGeneTree σ p.1)) hp.1.1 hR
    hrev hpos.2
  refine cons_dirac_prod_patternMeasure_univ (fun x => mul_nonneg (h0 _) (h0 _)) ?_ p
  refine (Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow X (fun _ => Nucleotide)
    (fun _ => Nucleotide)) _ (fun q => treePatternProb (mscGeneTree σ p.1).tree.clusters
      (mscSuLength σ (ρ p.2) (mscGeneTree σ p.1)) (s p.2).π (s p.2).Q q.1 *
    treePatternProb (mscGeneTree σ p.1).tree.clusters
      (mscSuLength σ (ρ p.2) (mscGeneTree σ p.1)) (s p.2).π (s p.2).Q q.2) (fun x => rfl)).trans ?_
  rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum, h1, one_mul]

/-! ### Premise 3 on `n` taxa: the quartets of the gene trees -/

/-- **The cherry lengths of a quartet in the input gene tree on `n` taxa are those of the induced
four-taxon gene tree with the induced rate field** (lean4-wastral's
`weightLength_mscSuGeneTree_restrictQuartet`, for the cherry lengths): both are computed from the
integrals of the rate along the lineages of the taxa (`TimedTree.Built.pairLength_eq`). -/
theorem cons_cherryLength_restrictQuartet (σ : SpeciesTree X) {T : TimedTree X} (hT : T.Built)
    (hl : T.tree.leafSet = univ)
    (hfit : ∀ C ∈ T.tree.clusters, speciesHeight σ C ≤ T.height C) {e : Fin 4 ↪ X}
    {S : QuartetSpeciesTree} (hS : S.IsInducedBy σ e) (r : MSCRateField X)
    (hloc : ∀ x a b, IntervalIntegrable (fun h => r (mscBranchAt σ {x} h) h) volume a b)
    (q : QuartetTree (Fin 4)) :
    (mscSuGeneTree σ r T).cherryLength (q.map e.injective) =
      (S.suGeneTree (inducedRate σ e (speciesHeight σ (({0, 1} : Finset (Fin 4)).map e)) r)
        (Wastral.TimedTree.restrictQuartet T e
          (speciesHeight σ (({0, 1} : Finset (Fin 4)).map e)))).cherryLength q := by
  set c := speciesHeight σ (({0, 1} : Finset (Fin 4)).map e)
  obtain ⟨hRb, hRl, -, hRm⟩ := Wastral.TimedTree.Built.restrictQuartet_spec hT hl e c
  set R := Wastral.TimedTree.restrictQuartet T e c
  unfold GeneTreeData.cherryLength
  rw [QuartetTree.map_val, sum_image fun B _ B' _ h => image_injective e.injective h]
  refine sum_congr rfl fun P hP => ?_
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 (q.card_of_mem hP)
  have hexy : e x ≠ e y := fun h => hxy (e.injective h)
  rw [image_insert, image_singleton,
    Wastral.TimedTree.Built.pairLength_eq hT hexy (by simp [hl]) (by simp [hl])
      (mscSuGeneTree σ r T) rfl (lineageRateIntegral σ r (e x)) (lineageRateIntegral σ r (e y))
      (fun C hC hCr hxC _ => mscSuLength_eq σ hT hfit r (hloc _) hC hCr hxC)
      (fun C hC hCr hyC _ => mscSuLength_eq σ hT hfit r (hloc _) hC hCr hyC),
    Wastral.TimedTree.Built.pairLength_eq hRb hxy (by simp [hRl]) (by simp [hRl])
      (S.suGeneTree (inducedRate σ e c r) R) rfl (fun a => lineageRateIntegral σ r (e x) (a + c))
      (fun a => lineageRateIntegral σ r (e y) (a + c))
      (fun C hC hCr hxC _ => suLength_restrictQuartet_eq σ hT hl hfit hS r (hloc _) hC hCr hxC)
      (fun C hC hCr hyC _ => suLength_restrictQuartet_eq σ hT hl hfit hS r (hloc _) hC hCr hyC),
    ← Wastral.TimedTree.Built.mrcaHeight_singleton hRb (by simp [hRl] : x ∈ R.tree.leafSet),
    ← Wastral.TimedTree.Built.mrcaHeight_singleton hRb (by simp [hRl] : y ∈ R.tree.leafSet),
    hRm _ (insert_nonempty _ _), hRm _ (singleton_nonempty _), hRm _ (singleton_nonempty _),
    ← Wastral.TimedTree.Built.mrcaHeight_singleton hT (by simp [hl] : e x ∈ T.tree.leafSet),
    ← Wastral.TimedTree.Built.mrcaHeight_singleton hT (by simp [hl] : e y ∈ T.tree.leafSet)]
  simp only [map_insert, map_singleton, sub_add_cancel]

/-- The cherry length of the image of a quartet tree, by the path lengths. -/
theorem cons_cherryLength_map (G : GeneTreeData X) (hl : G.tree.leafSet = univ) (e : Fin 4 ↪ X)
    {q : QuartetTree (Fin 4)} {i j k l : Fin 4} (hq : q.val = {{i, j}, {k, l}})
    (hne : ({i, j} : Finset (Fin 4)) ≠ {k, l}) :
    G.cherryLength (q.map e.injective) = cons_pathLength G.tree.clusters G.len {e i, e j} +
      cons_pathLength G.tree.clusters G.len {e k, e l} := by
  have hne' : ({e i, e j} : Finset X) ≠ {e k, e l} := by
    intro h
    apply hne
    apply image_injective e.injective
    simp only [image_insert, image_singleton]
    exact h
  rw [GeneTreeData.cherryLength, QuartetTree.map_val, hq, image_insert, image_singleton,
    image_insert, image_singleton, image_insert, image_singleton, sum_pair hne']
  simp only [GeneTreeData.pairLength, GeneTreeData.edges, hl, cons_pathLength]

/-- The expected weight `v` under the pattern law `law4` on the four-taxon tree of the profile
`z` (its clusters and the heights of its nodes), with the SU lengths of the rate field `r`. -/
def cons_profileMean {β : Type*} [Fintype β]
    (law4 : Finset (Finset (Fin 4)) → (Finset (Fin 4) → ℝ) → (Fin 4 → β) → ℝ)
    (S : QuartetSpeciesTree) (r : RateField) (v : β → β → β → β → ℝ)
    (z : (Finset (Fin 4) × Finset (Finset (Fin 4))) × (Finset (Fin 4) → ℝ)) : ℝ :=
  cons_givenTree law4 z.1.2
    (fun C => ∫ h in z.2 C..TimedTree.parentHeightOf z.1 z.2 C, r (S.branchAt C h) h) 0 1 2 3 v

/-- The expected weight on a four-taxon timed tree is read off its profile. -/
theorem cons_profileMean_profile {β : Type*} [Fintype β]
    {law4 : Finset (Finset (Fin 4)) → (Finset (Fin 4) → ℝ) → (Fin 4 → β) → ℝ}
    (hcongr : ∀ H len len', (∀ A ∈ H, A ≠ univ → len A = len' A) →
      ∀ x, law4 H len x = law4 H len' x)
    (S : QuartetSpeciesTree) (r : RateField) (v : β → β → β → β → ℝ) (T : TimedTree (Fin 4)) :
    cons_profileMean law4 S r v T.profile =
      cons_givenTree law4 T.tree.clusters (S.suLength r T) 0 1 2 3 v := by
  unfold cons_profileMean cons_givenTree
  refine sum_congr rfl fun x _ => ?_
  congr 1
  refine hcongr _ _ _ (fun A hA _ => ?_) x
  have hp : TimedTree.parentHeightOf T.profile.1 T.profile.2 A = T.parentHeight A := by
    rw [TimedTree.parentHeight_eq]
    unfold TimedTree.parentHeightOf
    congr 1
    exact Set.image_congr fun D hD => ite_eq_left hD.1
  simp only [QuartetSpeciesTree.suLength]
  rw [hp]
  have h1 : T.profile.2 A = T.height A := ite_eq_left hA
  rw [h1]

/-- The expected weight is measurable in the profile. -/
theorem cons_measurable_profileMean {β : Type*} [Fintype β]
    {law4 : Finset (Finset (Fin 4)) → (Finset (Fin 4) → ℝ) → (Fin 4 → β) → ℝ}
    (hmeas : ∀ H x, Measurable fun len => law4 H len x) (S : QuartetSpeciesTree)
    {r : RateField} (hr : S.RateIntegrable r) (v : β → β → β → β → ℝ) :
    Measurable (cons_profileMean law4 S r v) := by
  refine measurable_of_countable_fibers
    (N := fun z : (Finset (Fin 4) × Finset (Finset (Fin 4))) × (Finset (Fin 4) → ℝ) => z.1)
    (fun s => measurable_fst (measurableSet_singleton s))
    (g := fun s z => cons_profileMean law4 S r v (s, z.2)) fun s => ?_
  unfold cons_profileMean cons_givenTree
  refine Finset.measurable_sum _ fun x _ => Measurable.mul_const ?_ _
  refine (hmeas s.2 x).comp (measurable_pi_iff.2 fun C => ?_)
  have hc : Continuous fun t => ∫ h in (0 : ℝ)..t, r (S.branchAt C h) h :=
    intervalIntegral.continuous_primitive (fun a b => hr C a b) 0
  have e : (fun z : (Finset (Fin 4) × Finset (Finset (Fin 4))) × (Finset (Fin 4) → ℝ) =>
      ∫ h in z.2 C..TimedTree.parentHeightOf s z.2 C, r (S.branchAt C h) h) =
      fun z => (∫ h in (0 : ℝ)..TimedTree.parentHeightOf s z.2 C, r (S.branchAt C h) h) -
        ∫ h in (0 : ℝ)..z.2 C, r (S.branchAt C h) h := by
    funext z
    rw [intervalIntegral.integral_interval_sub_left (hr C _ _) (hr C _ _)]
  rw [e]
  exact (hc.measurable.comp ((TimedTree.measurable_parentHeightOf s C).comp measurable_snd)).sub
    (hc.measurable.comp ((measurable_pi_apply C).comp measurable_snd))

/-- **The integral against the law of the data of one gene**: the integral of a bounded measurable
function of the data is the integral, over the sources and the parameters, of its expectation
under the pattern law. -/
theorem cons_integral_bind_pattern {E β : Type*} [MeasurableSpace E] [Fintype β]
    [MeasurableSpace β] [MeasurableSingletonClass β] {μ : Measure E} [IsProbabilityMeasure μ]
    {P : E → β → ℝ} (hP : ∀ x, Measurable fun p => P p x) (hP0 : ∀ᵐ p ∂μ, ∀ x, 0 ≤ P p x)
    (hP1 : ∀ᵐ p ∂μ, ∑ x, P p x = 1) {f : E × β → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ z, |f z| ≤ C) :
    ∫ z, f z ∂(μ.bind fun p => (Measure.dirac p).prod (patternMeasure (P p))) =
      ∫ p, ∑ x, P p x * f (p, x) ∂μ := by
  set κ := fun p => (Measure.dirac p).prod (patternMeasure (P p)) with hκdef
  have hκ : Measurable κ := measurable_dirac_prod_sum_dirac hP
  have := cons_isProbabilityMeasure_bind (μ := μ) hκ
    ((hP0.and hP1).mono fun p hp => cons_dirac_prod_patternMeasure_univ hp.1 hp.2 p)
  have hg0 : ∀ z, 0 ≤ f z + C := fun z => by
    have := hC z; rw [abs_le] at this; linarith
  have hgm : Measurable fun z => f z + C := hf.add_const C
  have hfi : ∀ (ν : Measure (E × β)) [IsFiniteMeasure ν], Integrable f ν := fun ν _ =>
    Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]; exact hC z)
  -- the lintegral against one kernel
  have hk : ∀ p, (∀ x, 0 ≤ P p x) → ∫⁻ z, ENNReal.ofReal (f z + C) ∂κ p =
      ENNReal.ofReal (∑ x, P p x * (f (p, x) + C)) := by
    intro p hp
    have : IsFiniteMeasure (patternMeasure (P p)) := isFiniteMeasure_sum_dirac _
    simp only [κ]
    rw [Measure.dirac_prod, lintegral_map hgm.ennreal_ofReal measurable_prodMk_left]
    simp only [patternMeasure, lintegral_finsetSum_measure, lintegral_smul_measure,
      lintegral_dirac, smul_eq_mul]
    rw [ENNReal.ofReal_sum_of_nonneg (fun x _ => mul_nonneg (hp x) (hg0 _))]
    refine sum_congr rfl fun x _ => ?_
    rw [ENNReal.ofReal_mul (hp x)]
  set h : E → ℝ := fun p => ∑ x, P p x * (f (p, x) + C)
  have hhm : Measurable h := Finset.measurable_sum _ fun x _ =>
    (hP x).mul (hgm.comp (measurable_id.prodMk measurable_const))
  have hh0 : 0 ≤ᵐ[μ] h := hP0.mono fun p hp => sum_nonneg fun x _ => mul_nonneg (hp x) (hg0 _)
  have hh : ∀ᵐ p ∂μ, h p = ∑ x, P p x * f (p, x) + C := (hP0.and hP1).mono fun p hp => by
    simp only [h, mul_add, sum_add_distrib, ← sum_mul, hp.2, one_mul]
  have hi1 : Integrable (fun p => ∑ x, P p x * f (p, x)) μ := by
    refine Integrable.of_bound (Finset.measurable_sum _ fun x _ =>
      (hP x).mul (hf.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable C ?_
    filter_upwards [hP0, hP1] with p hp0 hp1
    rw [Real.norm_eq_abs]
    calc |∑ x, P p x * f (p, x)| ≤ ∑ x, |P p x * f (p, x)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ x, P p x * C := sum_le_sum fun x _ => by
          rw [abs_mul, abs_of_nonneg (hp0 x)]
          exact mul_le_mul_of_nonneg_left (hC _) (hp0 x)
      _ = C := by rw [← sum_mul, hp1, one_mul]
  have key : ∫ z, (f z + C) ∂(μ.bind κ) = ∫ p, h p ∂μ := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hg0) hgm.aestronglyMeasurable,
      Measure.lintegral_bind hκ.aemeasurable hgm.ennreal_ofReal.aemeasurable,
      lintegral_congr_ae (hP0.mono fun p hp => hk p hp),
      ← integral_eq_lintegral_of_nonneg_ae hh0 hhm.aestronglyMeasurable]
  rw [integral_add (hfi _) (integrable_const C), integral_const, integral_congr_ae hh,
    integral_add hi1 (integrable_const C), integral_const] at key
  simp only [probReal_univ, smul_eq_mul, one_mul] at key
  linarith

/-- The induced rate field of a rate field with positive, locally integrable rates is
admissible. -/
theorem cons_isQuartetRate_inducedRate (σ : SpeciesTree X) (e : Fin 4 ↪ X) (c : ℝ)
    {r : MSCRateField X} (hpos : ∀ D h, 0 < r D h)
    (hint : ∀ D a b, IntervalIntegrable (r D) volume a b) :
    IsQuartetRate (inducedRate σ e c r) where
  pos _ _ := hpos _ _
  intervalIntegrable D a b := by
    have heq : inducedRate σ e c r D = ∑ D' : Finset X,
        {h | mscBranchAt σ (D.map e) (h + c) = D'}.indicator (fun h => r D' (h + c)) := by
      funext h
      rw [Finset.sum_apply, Finset.sum_eq_single (mscBranchAt σ (D.map e) (h + c))]
      · rw [Set.indicator_of_mem (by rfl)]
        rfl
      · intro D'' _ hne
        exact Set.indicator_of_notMem
          (fun (h' : mscBranchAt σ (D.map e) (h + c) = D'') => hne h'.symm) _
      · intro h'; exact absurd (mem_univ _) h'
    rw [heq]
    refine IntervalIntegrable.sum _ fun D' _ => ?_
    have h1 : IntervalIntegrable (fun h => r D' (h + c)) volume a b := by
      simpa using (hint D' (a + c) (b + c)).comp_add_right c
    rw [intervalIntegrable_iff] at h1 ⊢
    exact h1.indicator (measurable_add_const c (measurableSet_mscBranchAt_eq σ (D.map e) D'))

/-- The expected weights on the gene trees of a four-taxon species tree are integrable. -/
theorem cons_integrable_geneMean {β : Type*} [Fintype β]
    {law : Finset (Finset (Fin 4)) → (Finset (Fin 4) → ℝ) → (Fin 4 → β) → ℝ}
    (hprob : ∀ H len, IsBinaryHierarchy H → (∀ C ∈ H, C ≠ univ → 0 ≤ len C) →
      (∀ x, 0 ≤ law H len x) ∧ ∑ x, law H len x = 1)
    (hmeas : ∀ H x, Measurable fun len => law H len x) {S : QuartetSpeciesTree}
    (hS : S.IsValid) {ρ : RateField} (hρ : IsQuartetRate ρ) {v : β → β → β → β → ℝ} {B : ℝ}
    (hB : ∀ xa xb xc xd, |v xa xb xc xd| ≤ B) :
    Integrable (cons_geneMean law S ρ v) sourcesLaw :=
  Integrable.of_bound
    (cons_measurable_geneMean hmeas S (cons_rateIntegrable hρ) v).aestronglyMeasurable B
    ((cons_abs_geneMean_le hprob hB hS fun D h => (hρ.pos D h).le).mono fun ω h => by
      rwa [Real.norm_eq_abs])

/-- The excess of the expected weight of the quartet tree `e(ab|cd)` over that of `e(v)` on the
input gene tree on `n` taxa of the sources and parameters `p`. -/
def cons_nGap {β : Type*} [Fintype β] (σ : SpeciesTree X) {Ω' : Type*}
    (ρ : Ω' → MSCRateField X) (e : Fin 4 ↪ X)
    (lawX : Ω' → Finset (Finset X) → (Finset X → ℝ) → (X → β) → ℝ)
    (w : Ω' → β → β → β → β → ℝ) (v : (β → β → β → β → ℝ) → β → β → β → β → ℝ)
    (p : MSCSources X × Ω') : ℝ :=
  ∑ x : X → β, lawX p.2 (mscGeneTree σ p.1).tree.clusters
    (mscSuLength σ (ρ p.2) (mscGeneTree σ p.1)) x * (w p.2 (x (e 0)) (x (e 1)) (x (e 2)) (x (e 3)) -
      v (w p.2) (x (e 0)) (x (e 1)) (x (e 2)) (x (e 3)))

/-- **Premise 3 on `n` taxa, reduced to Proposition 1.** For every draw of the parameters, the
excess of the expected weight of the quartet tree `e(ab|cd)` over that of `e(ac|bd)` (or
`e(ad|bc)`) on the input gene tree on `n` taxa has the law of the corresponding excess on the
induced quartet species tree with the induced rate field: by summing the pattern law over the
other taxa, the excesses are functions of the cherry lengths of the induced timed tree
(`cons_givenTree_gaps_restrict`, `cons_cherryLength_restrictQuartet`), whose law is that of the
four-taxon coalescent (`Wastral.marginal_quartet`). There, Proposition 1 (`hprop1`, for the
scheme of the draw and the induced rate field) makes the expected excess positive. -/
theorem cons_premise3_core {β : Type*} [Fintype β] {σ : SpeciesTree X} {Ω' : Type*}
    [MeasurableSpace Ω'] {ν : Measure Ω'} {ρ : Ω' → MSCRateField X} (hρ : IsRateLaw ν ρ)
    {e : Fin 4 ↪ X} {S : QuartetSpeciesTree} (hS : S.IsInducedBy σ e)
    (lawX : Ω' → Finset (Finset X) → (Finset X → ℝ) → (X → β) → ℝ)
    (lawT : Ω' → Finset (Finset ((univ : Finset (Fin 4)).map e)) →
      (Finset ((univ : Finset (Fin 4)).map e) → ℝ) → (((univ : Finset (Fin 4)).map e) → β) → ℝ)
    (law4 : Ω' → Finset (Finset (Fin 4)) → (Finset (Fin 4) → ℝ) → (Fin 4 → β) → ℝ)
    (qlaw : Ω' → ℝ → ℝ → ℝ → ℝ → ℝ → β → β → β → β → ℝ)
    (w : Ω' → β → β → β → β → ℝ) (F : Ω' → ℝ → ℝ → ℝ) {B : ℝ}
    (hmarg : ∀ ω' (H : Finset (Finset X)) (len : Finset X → ℝ), IsHierarchy H →
      ∀ f : (((univ : Finset (Fin 4)).map e) → β) → ℝ,
        ∑ x : X → β, lawX ω' H len x * f (fun a => x a) =
          ∑ y, lawT ω' (restrictClusters _ H) (restrictLen H len _) y * f y)
    (hpulT : ∀ ω', cons_IsPulley _ (lawT ω') (qlaw ω'))
    (hpul4 : ∀ ω', cons_IsPulley (Fin 4) (law4 ω') (qlaw ω'))
    (hw : ∀ ω', IsQuartetSymmetric (w ω')) (hF0 : ∀ ω' L, F ω' L 0 = 0)
    (hgap : ∀ ω', cons_HasGap (qlaw ω') (w ω') (F ω'))
    (hB : ∀ ω' xa xb xc xd, |w ω' xa xb xc xd| ≤ B)
    (hprop1 : ∀ ω' (r : RateField), IsQuartetRate r →
      ∫ ω, cons_geneMean (law4 ω') S r (toACBD (w ω')) ω ∂sourcesLaw <
          ∫ ω, cons_geneMean (law4 ω') S r (w ω') ω ∂sourcesLaw ∧
        ∫ ω, cons_geneMean (law4 ω') S r (toACBD (w ω')) ω ∂sourcesLaw =
          ∫ ω, cons_geneMean (law4 ω') S r (toADBC (w ω')) ω ∂sourcesLaw)
    (hprob4 : ∀ ω' H len, IsBinaryHierarchy H → (∀ C ∈ H, C ≠ univ → 0 ≤ len C) →
      (∀ x, 0 ≤ law4 ω' H len x) ∧ ∑ x, law4 ω' H len x = 1)
    (hmeas4 : ∀ ω' H x, Measurable fun len => law4 ω' H len x)
    (hcongr4 : ∀ ω' H len len', (∀ A ∈ H, A ≠ univ → len A = len' A) →
      ∀ x, law4 ω' H len x = law4 ω' H len' x)
    (hprobX : ∀ ω' H len, IsHierarchy H → (∀ C ∈ H, C ≠ univ → 0 ≤ len C) →
      (∀ x, 0 ≤ lawX ω' H len x) ∧ ∑ x, lawX ω' H len x = 1)
    (hmeasX : ∀ x, Measurable fun p : MSCSources X × Ω' =>
      lawX p.2 (mscGeneTree σ p.1).tree.clusters (mscSuLength σ (ρ p.2) (mscGeneTree σ p.1)) x)
    (hwm : ∀ xa xb xc xd, Measurable fun ω' => w ω' xa xb xc xd) :
    0 < ∫ p, cons_nGap σ ρ e lawX w toACBD p ∂((mscSourcesLaw X).prod ν) ∧
      0 < ∫ p, cons_nGap σ ρ e lawX w toADBC p ∂((mscSourcesLaw X).prod ν) := by
  have := hρ.probability
  set c := speciesHeight σ (({0, 1} : Finset (Fin 4)).map e) with hc
  set ρq : Ω' → RateField := fun ω' => inducedRate σ e c (ρ ω') with hρq_def
  obtain ⟨hSv, -⟩ := hS.isValid
  have hρq : ∀ ω', IsQuartetRate (ρq ω') := fun ω' =>
    cons_isQuartetRate_inducedRate σ e c (hρ.pos ω') (hρ.intervalIntegrable ω')
  set U : Finset X := (univ : Finset (Fin 4)).map e
  have hU : U = {e 0, e 1, e 2, e 3} := by
    ext x
    simp only [U, Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · rintro (rfl | rfl | rfl | rfl) <;> exact ⟨_, rfl⟩
  have hnd : [e 0, e 1, e 2, e 3].Nodup :=
    List.Nodup.map e.injective (by decide : [(0 : Fin 4), 1, 2, 3].Nodup)
  have hmem : ∀ i, e i ∈ U := fun i => mem_map_of_mem e (mem_univ i)
  -- the excesses on `n` taxa are those on four taxa, through the induced timed tree
  have hinner : ∀ ω' (v : (β → β → β → β → ℝ) → β → β → β → β → ℝ),
      (v = toACBD ∨ v = toADBC) →
      ∫ ω, cons_nGap σ ρ e lawX w v (ω, ω') ∂(mscSourcesLaw X) =
        ∫ ω, (cons_geneMean (law4 ω') S (ρq ω') (w ω') ω -
          cons_geneMean (law4 ω') S (ρq ω') (v (w ω')) ω) ∂sourcesLaw := by
    intro ω' v hv
    have hr := cons_rateIntegrable (S := S) (hρq ω')
    set Ψ := fun z => cons_profileMean (law4 ω') S (ρq ω') (w ω') z -
      cons_profileMean (law4 ω') S (ρq ω') (v (w ω')) z
    have hΨ : Measurable Ψ := (cons_measurable_profileMean (hmeas4 ω') S hr (w ω')).sub
      (cons_measurable_profileMean (hmeas4 ω') S hr (v (w ω')))
    have hloc : ∀ x a b, IntervalIntegrable (fun h => ρ ω' (mscBranchAt σ {x} h) h) volume a b :=
      intervalIntegrable_lineage σ (fun D => (hρ.measurable D).comp measurable_prodMk_left)
        (hρ.intervalIntegrable ω')
    have hae : (fun ω => cons_nGap σ ρ e lawX w v (ω, ω')) =ᵐ[mscSourcesLaw X]
        fun ω => Ψ (Wastral.TimedTree.restrictQuartet (mscGeneTree σ ω) e c).profile := by
      filter_upwards [ae_mscGeneTree_spec σ, cons_ae_mscGeneTree σ] with ω hω hω2
      obtain ⟨hT, hl, hfit⟩ := hω
      set T := mscGeneTree σ ω
      have hH := hω2.1
      obtain ⟨hRb, hRl, -, -⟩ := Wastral.TimedTree.Built.restrictQuartet_spec hT hl e c
      set R := Wastral.TimedTree.restrictQuartet T e c
      have hRH : IsBinaryHierarchy R.tree.clusters := by
        have h := cons_isBinaryClusterTree_of_built hRb
        rw [hRl] at h
        exact isBinaryHierarchy_iff_card_childClusters.2 ⟨h.isHierarchy, h.binary⟩
      have hH' := cons_isBinaryHierarchy_restrict hH U ⟨e 0, hmem 0⟩
      obtain ⟨gn1, gn2⟩ := cons_givenTree_gaps_restrict (hmarg ω' _ _ hH.1) (hpulT ω')
        (hw ω') (hF0 ω') (hgap ω') (hmem 0) (hmem 1) (hmem 2) (hmem 3) hU hnd hH'
      obtain ⟨g41, g42⟩ := cons_givenTree_gaps (hpul4 ω') (hw ω') (hF0 ω') (hgap ω')
        (a := 0) (b := 1) (c := 2) (d := 3) (by decide) (by decide) hRH (S.suLength (ρq ω') R)
      -- the cherry lengths agree
      have hcl := fun q => cons_cherryLength_restrictQuartet σ hT hl hfit hS (ρ ω') hloc q
      have n1 := cons_cherryLength_map (mscSuGeneTree σ (ρ ω') T) hl e quartetABCD_val (by decide)
      have n2 := cons_cherryLength_map (mscSuGeneTree σ (ρ ω') T) hl e quartetACBD_val (by decide)
      have n3 := cons_cherryLength_map (mscSuGeneTree σ (ρ ω') T) hl e quartetADBC_val (by decide)
      have f1 := cons_cherryLength_eq (S.suGeneTree (ρq ω') R) hRl quartetABCD_val (by decide)
      have f2 := cons_cherryLength_eq (S.suGeneTree (ρq ω') R) hRl quartetACBD_val (by decide)
      have f3 := cons_cherryLength_eq (S.suGeneTree (ρq ω') R) hRl quartetADBC_val (by decide)
      rw [hcl, f1] at n1
      rw [hcl, f2] at n2
      rw [hcl, f3] at n3
      simp only [mscSuGeneTree, QuartetSpeciesTree.suGeneTree] at n1 n2 n3
      rw [← n1, ← n2, ← n3] at gn1 gn2
      have eL : cons_nGap σ ρ e lawX w v (ω, ω') =
          cons_givenTree (lawX ω') T.tree.clusters (mscSuLength σ (ρ ω') T) (e 0) (e 1) (e 2)
            (e 3) (w ω') -
          cons_givenTree (lawX ω') T.tree.clusters (mscSuLength σ (ρ ω') T) (e 0) (e 1) (e 2)
            (e 3) (v (w ω')) := by
        simp only [cons_nGap, cons_givenTree, mul_sub, sum_sub_distrib]
        rfl
      have eR : Ψ R.profile =
          cons_givenTree (law4 ω') R.tree.clusters (S.suLength (ρq ω') R) 0 1 2 3 (w ω') -
          cons_givenTree (law4 ω') R.tree.clusters (S.suLength (ρq ω') R) 0 1 2 3 (v (w ω')) := by
        simp only [Ψ, cons_profileMean_profile (hcongr4 ω')]
      rw [eL, eR]
      rcases hv with rfl | rfl
      · rw [gn1, g41]
      · have a1 : ∀ x y z : ℝ, x - z = (x - y) + (y - z) := fun x y z => by ring
        rw [a1 _ (cons_givenTree (lawX ω') T.tree.clusters (mscSuLength σ (ρ ω') T) (e 0) (e 1)
            (e 2) (e 3) (toACBD (w ω'))), gn1, gn2,
          a1 _ (cons_givenTree (law4 ω') R.tree.clusters (S.suLength (ρq ω') R) 0 1 2 3
            (toACBD (w ω'))), g41, g42]
    rw [integral_congr_ae hae]
    refine ((marginal_quartet σ e S hS).comp hΨ).integral_eq.trans
      (integral_congr_ae (ae_of_all _ fun ω => ?_))
    simp only [Ψ, Function.comp, cons_profileMean_profile (hcongr4 ω')]
    rfl
  -- the four-taxon excesses are positive, by Proposition 1 on the induced quartet species tree
  have hpos : ∀ ω' (v : (β → β → β → β → ℝ) → β → β → β → β → ℝ),
      (v = toACBD ∨ v = toADBC) →
      0 < ∫ ω, (cons_geneMean (law4 ω') S (ρq ω') (w ω') ω -
          cons_geneMean (law4 ω') S (ρq ω') (v (w ω')) ω) ∂sourcesLaw := by
    intro ω' v hv
    have h := hprop1 ω' (ρq ω') (hρq ω')
    have i0 := cons_integrable_geneMean (hprob4 ω') (hmeas4 ω') hSv (hρq ω') (hB ω')
    have i1 := cons_integrable_geneMean (hprob4 ω') (hmeas4 ω') hSv (hρq ω')
      (v := toACBD (w ω')) fun _ _ _ _ => hB ω' _ _ _ _
    have i2 := cons_integrable_geneMean (hprob4 ω') (hmeas4 ω') hSv (hρq ω')
      (v := toADBC (w ω')) fun _ _ _ _ => hB ω' _ _ _ _
    rcases hv with rfl | rfl
    · rw [integral_sub i0 i1]; linarith [h.1]
    · rw [integral_sub i0 i2]; linarith [h.1, h.2]
  -- Fubini, and the positivity for every draw of the parameters
  have hfin : ∀ (v : (β → β → β → β → ℝ) → β → β → β → β → ℝ),
      (∀ xa xb xc xd, Measurable fun ω' => v (w ω') xa xb xc xd) →
      (∀ ω' xa xb xc xd, |v (w ω') xa xb xc xd| ≤ B) → (v = toACBD ∨ v = toADBC) →
      0 < ∫ p, cons_nGap σ ρ e lawX w v p ∂((mscSourcesLaw X).prod ν) := by
    intro v hvm hvB hv
    have hGm : Measurable (cons_nGap σ ρ e lawX w v) := by
      unfold cons_nGap
      refine Finset.measurable_sum _ fun x _ => (hmeasX x).mul ?_
      exact ((hwm _ _ _ _).comp measurable_snd).sub ((hvm _ _ _ _).comp measurable_snd)
    have hGi : Integrable (cons_nGap σ ρ e lawX w v) ((mscSourcesLaw X).prod ν) := by
      refine Integrable.of_bound hGm.aestronglyMeasurable (2 * B) ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (cons_ae_mscGeneTree σ)] with p hp
      have hlen := hp.2 (ρ p.2) fun D h => (hρ.pos p.2 D h).le
      obtain ⟨h0, h1⟩ := hprobX p.2 _ _ hp.1.1 hlen
      rw [Real.norm_eq_abs]
      unfold cons_nGap
      calc |∑ x : X → β, lawX p.2 _ _ x * (w p.2 (x (e 0)) (x (e 1)) (x (e 2)) (x (e 3)) -
              v (w p.2) (x (e 0)) (x (e 1)) (x (e 2)) (x (e 3)))|
          ≤ ∑ x : X → β, |lawX p.2 (mscGeneTree σ p.1).tree.clusters
              (mscSuLength σ (ρ p.2) (mscGeneTree σ p.1)) x *
              (w p.2 (x (e 0)) (x (e 1)) (x (e 2)) (x (e 3)) -
                v (w p.2) (x (e 0)) (x (e 1)) (x (e 2)) (x (e 3)))| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ x : X → β, lawX p.2 (mscGeneTree σ p.1).tree.clusters
              (mscSuLength σ (ρ p.2) (mscGeneTree σ p.1)) x * (2 * B) :=
            sum_le_sum fun x _ => by
              rw [abs_mul, abs_of_nonneg (h0 x)]
              refine mul_le_mul_of_nonneg_left ?_ (h0 x)
              calc _ ≤ |w p.2 (x (e 0)) (x (e 1)) (x (e 2)) (x (e 3))| +
                    |v (w p.2) (x (e 0)) (x (e 1)) (x (e 2)) (x (e 3))| := abs_sub _ _
                _ ≤ B + B := add_le_add (hB _ _ _ _ _) (hvB _ _ _ _ _)
                _ = 2 * B := by ring
        _ = 2 * B := by rw [← sum_mul, h1, one_mul]
    rw [integral_prod_symm _ hGi]
    have hint := hGi.integral_prod_right
    refine (integral_pos_iff_support_of_nonneg (fun ω' => ?_) hint).2 ?_
    · rw [hinner ω' v hv]
      exact (hpos ω' v hv).le
    · have : Function.support (fun ω' => ∫ ω, cons_nGap σ ρ e lawX w v (ω, ω')
          ∂(mscSourcesLaw X)) = Set.univ := by
        ext ω'
        simp only [Function.mem_support, Set.mem_univ, iff_true]
        rw [hinner ω' v hv]
        exact (hpos ω' v hv).ne'
      rw [this, measure_univ]
      exact one_pos
  refine ⟨hfin toACBD (fun _ _ _ _ => hwm _ _ _ _) (fun ω' _ _ _ _ => hB ω' _ _ _ _) (Or.inl rfl),
    hfin toADBC (fun _ _ _ _ => hwm _ _ _ _) (fun ω' _ _ _ _ => hB ω' _ _ _ _) (Or.inr rfl)⟩

/-- The law of the data of one gene is a probability measure (so that the limits of Theorem 1 are
about genuine product laws). -/
theorem isProbabilityMeasure_siteGeneLaw {σ : SpeciesTree X} {Ω' : Type*} [MeasurableSpace Ω']
    {ν : Measure Ω'} {ρ : Ω' → MSCRateField X} {s : Ω' → SiteScheme} (hρ : IsRateLaw ν ρ)
    (hs : IsSiteSchemeLaw s) : IsProbabilityMeasure (siteGeneLaw σ ν ρ s) :=
  cons_isProbabilityMeasure_siteGeneLaw hρ (fun ω => cons_isGTR_of_siteCaster (hs.caster ω))
    hs.measurable_π hs.measurable_Q

/-- The same for CASTER-pair. -/
theorem isProbabilityMeasure_pairGeneLaw {σ : SpeciesTree X} {Ω' : Type*} [MeasurableSpace Ω']
    {ν : Measure Ω'} {ρ : Ω' → MSCRateField X} {s : Ω' → PairScheme} (hρ : IsRateLaw ν ρ)
    (hs : IsPairSchemeLaw s) : IsProbabilityMeasure (pairGeneLaw σ ν ρ s) :=
  cons_isProbabilityMeasure_pairGeneLaw hρ (fun ω => cons_isGTR_of_pairCaster (hs.caster ω))
    hs.measurable_π hs.measurable_Q

/-- The weight of a quartet tree on a pattern `m` is measurable in the parameters `ω` when the
weights `w ω` are. -/
theorem measurable_quartetWeight_param {α Ω' : Type*} [MeasurableSpace Ω']
    {w : Ω' → α → α → α → α → ℝ} (hw : ∀ xa xb xc xd, Measurable fun ω => w ω xa xb xc xd)
    (q : QuartetTree X) (m : X → α) :
    Measurable fun ω => quartetWeight (w ω) q m := by
  unfold quartetWeight
  refine Measurable.const_mul (Finset.measurable_sum _ fun abcd _ => ?_) _
  split_ifs
  · exact hw _ _ _ _
  · exact measurable_const

/-- **The weight of a quartet tree on the data of one gene is measurable**: on a unit of data
`((z, ω), m)`, when the weights `w ω` depend measurably on the parameters `ω` and the pattern `m`
takes values in a countable set with measurable points. -/
theorem measurable_quartetWeight {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] {E Ω' : Type*} [MeasurableSpace E] [MeasurableSpace Ω']
    {w : Ω' → α → α → α → α → ℝ} (hw : ∀ xa xb xc xd, Measurable fun ω => w ω xa xb xc xd)
    (q : QuartetTree X) :
    Measurable fun g : (E × Ω') × (X → α) => quartetWeight (w g.1.2) q g.2 :=
  measurable_from_prod_countable_left fun m =>
    (measurable_quartetWeight_param hw q m).comp measurable_snd

/-- **The weight of a quartet tree is bounded** when the weights are: by `|X|⁴ B` for weights
bounded by `B`. -/
theorem abs_quartetWeight_le {α : Type*} {w : α → α → α → α → ℝ} {B : ℝ} (hB0 : 0 ≤ B)
    (hw : ∀ xa xb xc xd, |w xa xb xc xd| ≤ B) (q : QuartetTree X) (m : X → α) :
    |quartetWeight w q m| ≤ Fintype.card (X × X × X × X) * B := by
  unfold quartetWeight
  rw [abs_mul]
  calc |(1 / 8 : ℝ)| * |∑ abcd : X × X × X × X, if ({abcd.1, abcd.2.1} ∈ q.val ∧
          {abcd.2.2.1, abcd.2.2.2} ∈ q.val ∧ abcd.1 ≠ abcd.2.1 ∧ abcd.2.2.1 ≠ abcd.2.2.2 ∧
          ({abcd.1, abcd.2.1} : Finset X) ≠ {abcd.2.2.1, abcd.2.2.2}) then
          w (m abcd.1) (m abcd.2.1) (m abcd.2.2.1) (m abcd.2.2.2) else 0|
      ≤ 1 * ∑ _abcd : X × X × X × X, B := by
        refine mul_le_mul (by rw [abs_of_pos (by norm_num)]; norm_num) ?_ (abs_nonneg _)
          zero_le_one
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun abcd _ => ?_)
        split_ifs
        · exact hw _ _ _ _
        · rw [abs_zero]; exact hB0
    _ = Fintype.card (X × X × X × X) * B := by
        rw [one_mul, sum_const, card_univ, nsmul_eq_mul]

/-- The weight of the image of a quartet tree on `0, 1, 2, 3` with the cherry `{i, j}`, read at
`e i, e j, e k, e l`. -/
theorem cons_quartetWeight_map {α : Type*} {w : α → α → α → α → ℝ} (hw : IsQuartetSymmetric w)
    (e : Fin 4 ↪ X) {q : QuartetTree (Fin 4)} {i j k l : Fin 4} (hq : q.val = {{i, j}, {k, l}})
    (hd : [i, j, k, l].Nodup) (m : X → α) :
    quartetWeight w (q.map e.injective) m = w (m (e i)) (m (e j)) (m (e k)) (m (e l)) := by
  refine quartetWeight_eq hw ?_ ?_ (List.Nodup.map e.injective hd) m
  · rw [QuartetTree.map_val, hq]
    exact mem_image.2 ⟨{i, j}, mem_insert_self _ _, by simp [image_insert]⟩
  · rw [QuartetTree.map_val, hq]
    exact mem_image.2 ⟨{k, l}, mem_insert_of_mem (mem_singleton_self _), by simp [image_insert]⟩

/-- The expected weights over the law of the data of one gene, for the quartet trees around the
image of `ab|cd`: the excess of `e(ab|cd)` over its alternative `r` is the integral of the excess
on the gene trees (`cons_nGap`). -/
theorem cons_integral_quartetWeight_sub {β : Type*} [Fintype β] [MeasurableSpace β]
    [MeasurableSingletonClass β] {E Ω' : Type*} [MeasurableSpace E] [MeasurableSpace Ω']
    {μ : Measure (E × Ω')} [IsProbabilityMeasure μ] {P : E × Ω' → (X → β) → ℝ}
    (hP : ∀ x, Measurable fun p => P p x) (hP0 : ∀ᵐ p ∂μ, ∀ x, 0 ≤ P p x)
    (hP1 : ∀ᵐ p ∂μ, ∑ x, P p x = 1) {w : Ω' → β → β → β → β → ℝ}
    (hw : ∀ ω, IsQuartetSymmetric (w ω)) (hwm : ∀ xa xb xc xd, Measurable fun ω => w ω xa xb xc xd)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ ω xa xb xc xd, |w ω xa xb xc xd| ≤ B) (e : Fin 4 ↪ X)
    {r : QuartetTree (Fin 4)} {v : (β → β → β → β → ℝ) → β → β → β → β → ℝ}
    (hrv : ∀ ω (m : X → β), quartetWeight (w ω) (r.map e.injective) m =
      v (w ω) (m (e 0)) (m (e 1)) (m (e 2)) (m (e 3))) :
    ∫ g, quartetWeight (w g.1.2) (quartetABCD.map e.injective) g.2
        ∂(μ.bind fun p => (Measure.dirac p).prod (patternMeasure (P p))) -
      ∫ g, quartetWeight (w g.1.2) (r.map e.injective) g.2
        ∂(μ.bind fun p => (Measure.dirac p).prod (patternMeasure (P p))) =
      ∫ p, ∑ x, P p x * (w p.2 (x (e 0)) (x (e 1)) (x (e 2)) (x (e 3)) -
        v (w p.2) (x (e 0)) (x (e 1)) (x (e 2)) (x (e 3))) ∂μ := by
  have hκ := measurable_dirac_prod_sum_dirac hP
  have : IsProbabilityMeasure (μ.bind fun p => (Measure.dirac p).prod (patternMeasure (P p))) :=
    cons_isProbabilityMeasure_bind (μ := μ) hκ
      ((hP0.and hP1).mono fun p hp => cons_dirac_prod_patternMeasure_univ hp.1 hp.2 p)
  have hm := fun (s : QuartetTree X) =>
    measurable_quartetWeight (E := E) (α := β) (w := w) hwm s
  have hbd := fun (s : QuartetTree X) (g : (E × Ω') × (X → β)) =>
    abs_quartetWeight_le hB0 (hB g.1.2) s g.2
  have hi := fun (s : QuartetTree X) =>
    Integrable.of_bound (μ := μ.bind fun p => (Measure.dirac p).prod (patternMeasure (P p)))
      (hm s).aestronglyMeasurable _ (ae_of_all _ fun g => by rw [Real.norm_eq_abs]; exact hbd s g)
  rw [← integral_sub (hi _) (hi _)]
  rw [cons_integral_bind_pattern (f := fun g => quartetWeight (w g.1.2)
    (quartetABCD.map e.injective) g.2 - quartetWeight (w g.1.2) (r.map e.injective) g.2)
    hP hP0 hP1 ((hm _).sub (hm _)) (C := 2 * (Fintype.card
    (X × X × X × X) * B)) (fun g => by
      calc _ ≤ _ := abs_sub _ _
        _ ≤ _ := add_le_add (hbd _ g) (hbd _ g)
        _ = _ := by ring)]
  refine integral_congr_ae (ae_of_all _ fun p => sum_congr rfl fun x _ => ?_)
  rw [cons_quartetWeight_map (hw p.2) e quartetABCD_val (by decide), hrv]

/-- **Premise 3 on `n` taxa for one site**, for any measurable GTR scheme satisfying Proposition 2
with weights bounded by `B`, and Proposition 1 (`hprop1`) for each draw: the quartet tree `q` of
the species tree goes to the quartet species tree that `σ` induces on its four species, with the
site law summed over the other species and the induced rate field, where Proposition 1 applies. -/
theorem cons_premise3_site {σ : SpeciesTree X} (hσ : σ.IsBinary) {Ω' : Type*}
    [MeasurableSpace Ω'] {ν : Measure Ω'} {ρ : Ω' → MSCRateField X} {s : Ω' → SiteScheme}
    (hρ : IsRateLaw ν ρ) (hg : ∀ ω, IsGTR (s ω).π (s ω).Q)
    (hπm : ∀ x, Measurable fun ω => (s ω).π x) (hQm : ∀ x y, Measurable fun ω => (s ω).Q x y)
    (hwm : ∀ xa xb xc xd, Measurable fun ω => (s ω).w xa xb xc xd) {B : ℝ}
    (hfacts : ∀ ω, ∃ F : ℝ → ℝ → ℝ, (∀ L, F L 0 = 0) ∧
      cons_HasGap (quartetPatternProb (s ω).π (s ω).Q) (s ω).w F ∧ IsQuartetSymmetric (s ω).w ∧
      ∀ xa xb xc xd, |(s ω).w xa xb xc xd| ≤ B)
    (hprop1 : ∀ ω (S : QuartetSpeciesTree), S.IsValid → 0 < S.f → ∀ r : RateField,
      IsQuartetRate r →
      ∫ ω₀, siteGivenTree (S.suGeneTree r (S.geneTree ω₀)) (s ω) (toACBD (s ω).w) ∂sourcesLaw <
          ∫ ω₀, siteGivenTree (S.suGeneTree r (S.geneTree ω₀)) (s ω) (s ω).w ∂sourcesLaw ∧
        ∫ ω₀, siteGivenTree (S.suGeneTree r (S.geneTree ω₀)) (s ω) (toACBD (s ω).w) ∂sourcesLaw =
          ∫ ω₀, siteGivenTree (S.suGeneTree r (S.geneTree ω₀)) (s ω) (toADBC (s ω).w) ∂sourcesLaw)
    {q : QuartetTree X} (hq : Displays (unroot σ.clusters) q) {r : QuartetTree X}
    (hr : r ∈ q.alternatives) :
    ∫ g, quartetWeight (s g.1.2).w r g.2 ∂(siteGeneLaw σ ν ρ s) <
      ∫ g, quartetWeight (s g.1.2).w q g.2 ∂(siteGeneLaw σ ν ρ s) := by
  have := hρ.probability
  have hX := cons_nonempty_of_speciesTree σ
  obtain ⟨e, S, rfl, hS⟩ := exists_isInducedBy σ hσ hq
  obtain ⟨hSv, hf⟩ := hS.isValid
  choose F hF0 hgap hw hB' using hfacts
  have hB : ∀ ω xa xb xc xd, |(s ω).w xa xb xc xd| ≤ max B 0 := fun ω xa xb xc xd =>
    (hB' ω xa xb xc xd).trans (le_max_left _ _)
  have hB0 : 0 ≤ max B 0 := le_max_right _ _
  have hR := fun ω => cons_isRateMatrix_of_isGTR (hg ω)
  set U : Finset X := (univ : Finset (Fin 4)).map e
  have hUne : U.Nonempty := ⟨e 0, mem_map_of_mem e (mem_univ 0)⟩
  have hcore := cons_premise3_core (β := Nucleotide) hρ hS
    (fun ω H len x => treePatternProb H len (s ω).π (s ω).Q x)
    (fun ω H len x => treePatternProb H len (s ω).π (s ω).Q x)
    (fun ω H len x => treePatternProb H len (s ω).π (s ω).Q x)
    (fun ω => quartetPatternProb (s ω).π (s ω).Q) (fun ω => (s ω).w) F
    (fun ω H len hH f => cons_sum_restrict_site hH (hR ω).1 (hR ω).2.1 U hUne f)
    (fun ω => cons_isPulley_site (hR ω).2.2.1)
    (fun ω => cons_isPulley_site (hR ω).2.2.1) hw hF0 hgap hB
    (fun ω r hr => hprop1 ω S hSv hf r hr)
    (fun ω H len hH hlen => cons_siteLaw_prob (a := 0) (b := 1) (c := 2) (d := 3) (by decide)
      (by decide) (hR ω).1 (hR ω).2.2.1 (fun x => ((hR ω).2.2.2.1 x).le)
      (hR ω).2.2.2.2 hH hlen)
    (fun ω H x => cons_measurable_siteLaw _ _ H x)
    (fun ω H len len' h x => cons_treePatternProb_congr h _ _ x)
    (fun ω H len hH hlen => ⟨cons_treePatternProb_nonneg hlen (fun x => ((hR ω).2.2.2.1 x).le)
      (hR ω).1, cons_treePatternProb_sum hH (hR ω).1 (hR ω).2.1 (hR ω).2.2.2.2⟩)
    (fun x => measurable_sitePatternProb σ hρ.measurable hπm hQm x) hwm
  have hP0 : ∀ᵐ p ∂((mscSourcesLaw X).prod ν), ∀ x, 0 ≤ sitePatternProb
      (mscVariableGeneTree σ ρ p) (s p.2).π (s p.2).Q x := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (cons_ae_mscGeneTree σ)] with p hp x
    exact cons_treePatternProb_nonneg (hp.2 (ρ p.2) fun D h => (hρ.pos p.2 D h).le)
      (fun x => ((hR p.2).2.2.2.1 x).le) (hR p.2).1 x
  have hP1 : ∀ᵐ p ∂((mscSourcesLaw X).prod ν), ∑ x, sitePatternProb
      (mscVariableGeneTree σ ρ p) (s p.2).π (s p.2).Q x = 1 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (cons_ae_mscGeneTree σ)] with p hp
    exact cons_treePatternProb_sum hp.1.1
      (hR p.2).1 (hR p.2).2.1 (hR p.2).2.2.2.2
  rw [alternatives_map_quartetABCD, mem_insert, mem_singleton] at hr
  have hPm := fun x => measurable_sitePatternProb σ hρ.measurable hπm hQm x
  rcases hr with rfl | rfl
  · have key : ∫ g, quartetWeight (s g.1.2).w (quartetABCD.map e.injective) g.2
          ∂(siteGeneLaw σ ν ρ s) -
        ∫ g, quartetWeight (s g.1.2).w (quartetACBD.map e.injective) g.2 ∂(siteGeneLaw σ ν ρ s) =
        ∫ p, cons_nGap σ ρ e (fun ω H len x => treePatternProb H len (s ω).π (s ω).Q x)
          (fun ω => (s ω).w) toACBD p ∂((mscSourcesLaw X).prod ν) :=
      cons_integral_quartetWeight_sub
        (P := fun p x => sitePatternProb (mscVariableGeneTree σ ρ p) (s p.2).π (s p.2).Q x)
        hPm hP0 hP1 hw hwm hB0 hB e
        (fun ω m => cons_quartetWeight_map (hw ω) e quartetACBD_val (by decide) m)
    rw [← sub_pos, key]
    exact hcore.1
  · have key : ∫ g, quartetWeight (s g.1.2).w (quartetABCD.map e.injective) g.2
          ∂(siteGeneLaw σ ν ρ s) -
        ∫ g, quartetWeight (s g.1.2).w (quartetADBC.map e.injective) g.2 ∂(siteGeneLaw σ ν ρ s) =
        ∫ p, cons_nGap σ ρ e (fun ω H len x => treePatternProb H len (s ω).π (s ω).Q x)
          (fun ω => (s ω).w) toADBC p ∂((mscSourcesLaw X).prod ν) :=
      cons_integral_quartetWeight_sub
        (P := fun p x => sitePatternProb (mscVariableGeneTree σ ρ p) (s p.2).π (s p.2).Q x)
        hPm hP0 hP1 hw hwm hB0 hB e
        (fun ω m => cons_quartetWeight_map (hw ω) e quartetADBC_val (by decide) m)
    rw [← sub_pos, key]
    exact hcore.2

/-- **Premise 3 on `n` taxa for pairs of sites**, for any measurable GTR scheme satisfying
Proposition 2 with weights bounded by `B`, and Proposition 1 (`hprop1`) for each draw. -/
theorem cons_premise3_pair {σ : SpeciesTree X} (hσ : σ.IsBinary) {Ω' : Type*}
    [MeasurableSpace Ω'] {ν : Measure Ω'} {ρ : Ω' → MSCRateField X} {s : Ω' → PairScheme}
    (hρ : IsRateLaw ν ρ) (hg : ∀ ω, IsGTR (s ω).π (s ω).Q)
    (hπm : ∀ x, Measurable fun ω => (s ω).π x) (hQm : ∀ x y, Measurable fun ω => (s ω).Q x y)
    (hwm : ∀ xa xb xc xd, Measurable fun ω => (s ω).w xa xb xc xd) {B : ℝ}
    (hfacts : ∀ ω, ∃ F : ℝ → ℝ → ℝ, (∀ L, F L 0 = 0) ∧
      cons_HasGap (quartetPairProb (s ω).π (s ω).Q) (s ω).w F ∧ IsQuartetSymmetric (s ω).w ∧
      ∀ xa xb xc xd, |(s ω).w xa xb xc xd| ≤ B)
    (hprop1 : ∀ ω (S : QuartetSpeciesTree), S.IsValid → 0 < S.f → ∀ r : RateField,
      IsQuartetRate r →
      ∫ ω₀, pairGivenTree (S.suGeneTree r (S.geneTree ω₀)) (s ω) (toACBD (s ω).w) ∂sourcesLaw <
          ∫ ω₀, pairGivenTree (S.suGeneTree r (S.geneTree ω₀)) (s ω) (s ω).w ∂sourcesLaw ∧
        ∫ ω₀, pairGivenTree (S.suGeneTree r (S.geneTree ω₀)) (s ω) (toACBD (s ω).w) ∂sourcesLaw =
          ∫ ω₀, pairGivenTree (S.suGeneTree r (S.geneTree ω₀)) (s ω) (toADBC (s ω).w) ∂sourcesLaw)
    {q : QuartetTree X} (hq : Displays (unroot σ.clusters) q) {r : QuartetTree X}
    (hr : r ∈ q.alternatives) :
    ∫ g, quartetWeight (s g.1.2).w r g.2 ∂(pairGeneLaw σ ν ρ s) <
      ∫ g, quartetWeight (s g.1.2).w q g.2 ∂(pairGeneLaw σ ν ρ s) := by
  have := hρ.probability
  have hX := cons_nonempty_of_speciesTree σ
  obtain ⟨e, S, rfl, hS⟩ := exists_isInducedBy σ hσ hq
  obtain ⟨hSv, hf⟩ := hS.isValid
  choose F hF0 hgap hw hB' using hfacts
  have hB : ∀ ω xa xb xc xd, |(s ω).w xa xb xc xd| ≤ max B 0 := fun ω xa xb xc xd =>
    (hB' ω xa xb xc xd).trans (le_max_left _ _)
  have hB0 : 0 ≤ max B 0 := le_max_right _ _
  have hR := fun ω => cons_isRateMatrix_of_isGTR (hg ω)
  set U : Finset X := (univ : Finset (Fin 4)).map e
  have hUne : U.Nonempty := ⟨e 0, mem_map_of_mem e (mem_univ 0)⟩
  have hcore := cons_premise3_core (β := Nucleotide × Nucleotide) hρ hS
    (fun ω H len x => treePairProb H len (s ω).π (s ω).Q x)
    (fun ω H len x => treePairProb H len (s ω).π (s ω).Q x)
    (fun ω H len x => treePairProb H len (s ω).π (s ω).Q x)
    (fun ω => quartetPairProb (s ω).π (s ω).Q) (fun ω => (s ω).w) F
    (fun ω H len hH f => cons_sum_restrict_pair hH (hR ω).1 (hR ω).2.1 U hUne f)
    (fun ω => cons_isPulley_pair (hR ω).2.2.1)
    (fun ω => cons_isPulley_pair (hR ω).2.2.1) hw hF0 hgap hB
    (fun ω r hr => hprop1 ω S hSv hf r hr)
    (fun ω H len hH hlen => cons_pairLaw_prob (a := 0) (b := 1) (c := 2) (d := 3) (by decide)
      (by decide) (hR ω).1 (hR ω).2.2.1 (fun x => ((hR ω).2.2.2.1 x).le)
      (hR ω).2.2.2.2 hH hlen)
    (fun ω H x => cons_measurable_pairLaw _ _ H x)
    (fun ω H len len' h x => by
      simp only [treePairProb]
      rw [cons_treePatternProb_congr h _ _ (fun a => (x a).1),
        cons_treePatternProb_congr h _ _ (fun a => (x a).2)])
    (fun ω H len hH hlen => cons_treePairProb_sum hH hlen (hR ω).1 (hR ω).2.1
      (fun x => ((hR ω).2.2.2.1 x).le) (hR ω).2.2.2.2)
    (fun x => measurable_pairPatternProb σ hρ.measurable hπm hQm x) hwm
  have hP0 : ∀ᵐ p ∂((mscSourcesLaw X).prod ν), ∀ x, 0 ≤ pairPatternProb
      (mscVariableGeneTree σ ρ p) (s p.2).π (s p.2).Q x := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (cons_ae_mscGeneTree σ)] with p hp x
    exact (cons_treePairProb_sum hp.1.1 (hp.2 (ρ p.2) fun D h => (hρ.pos p.2 D h).le)
      (hR p.2).1 (hR p.2).2.1 (fun x => ((hR p.2).2.2.2.1 x).le) (hR p.2).2.2.2.2).1 x
  have hP1 : ∀ᵐ p ∂((mscSourcesLaw X).prod ν), ∑ x, pairPatternProb
      (mscVariableGeneTree σ ρ p) (s p.2).π (s p.2).Q x = 1 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (cons_ae_mscGeneTree σ)] with p hp
    exact (cons_treePairProb_sum hp.1.1 (hp.2 (ρ p.2) fun D h => (hρ.pos p.2 D h).le)
      (hR p.2).1 (hR p.2).2.1 (fun x => ((hR p.2).2.2.2.1 x).le) (hR p.2).2.2.2.2).2
  rw [alternatives_map_quartetABCD, mem_insert, mem_singleton] at hr
  have hPm := fun x => measurable_pairPatternProb σ hρ.measurable hπm hQm x
  rcases hr with rfl | rfl
  · have key : ∫ g, quartetWeight (s g.1.2).w (quartetABCD.map e.injective) g.2
          ∂(pairGeneLaw σ ν ρ s) -
        ∫ g, quartetWeight (s g.1.2).w (quartetACBD.map e.injective) g.2 ∂(pairGeneLaw σ ν ρ s) =
        ∫ p, cons_nGap σ ρ e (fun ω H len x => treePairProb H len (s ω).π (s ω).Q x)
          (fun ω => (s ω).w) toACBD p ∂((mscSourcesLaw X).prod ν) :=
      cons_integral_quartetWeight_sub
        (P := fun p x => pairPatternProb (mscVariableGeneTree σ ρ p) (s p.2).π (s p.2).Q x)
        hPm hP0 hP1 hw hwm hB0 hB e
        (fun ω m => cons_quartetWeight_map (hw ω) e quartetACBD_val (by decide) m)
    rw [← sub_pos, key]
    exact hcore.1
  · have key : ∫ g, quartetWeight (s g.1.2).w (quartetABCD.map e.injective) g.2
          ∂(pairGeneLaw σ ν ρ s) -
        ∫ g, quartetWeight (s g.1.2).w (quartetADBC.map e.injective) g.2 ∂(pairGeneLaw σ ν ρ s) =
        ∫ p, cons_nGap σ ρ e (fun ω H len x => treePairProb H len (s ω).π (s ω).Q x)
          (fun ω => (s ω).w) toADBC p ∂((mscSourcesLaw X).prod ν) :=
      cons_integral_quartetWeight_sub
        (P := fun p x => pairPatternProb (mscVariableGeneTree σ ρ p) (s p.2).π (s p.2).Q x)
        hPm hP0 hP1 hw hwm hB0 hB e
        (fun ω m => cons_quartetWeight_map (hw ω) e quartetADBC_val (by decide) m)
    rw [← sub_pos, key]
    exact hcore.2

/-- **Premise 3 of Theorem 1 on `n` taxa** (`thm1:premises`), for CASTER-site: for every gene, the
expected weight of a quartet tree displayed by the unrooted species tree is larger than that of
each of its alternatives. As the paper says, this is formally stated in Proposition 1: the quartet
tree goes to the quartet species tree that `σ` induces on its four species, with the induced rate
field and the site law summed over the other species, and Proposition 1 (`prop1_site`) applies
there for each draw of the parameters. -/
theorem premise3_site {σ : SpeciesTree X} (hσ : σ.IsBinary) {Ω' : Type*} [MeasurableSpace Ω']
    {ν : Measure Ω'} {ρ : Ω' → MSCRateField X} {s : Ω' → SiteScheme}
    (hρ : IsRateLaw ν ρ) (hs : IsSiteSchemeLaw s) {q : QuartetTree X}
    (hq : Displays (unroot σ.clusters) q) {r : QuartetTree X} (hr : r ∈ q.alternatives) :
    ∫ g, quartetWeight (s g.1.2).w r g.2 ∂(siteGeneLaw σ ν ρ s) <
      ∫ g, quartetWeight (s g.1.2).w q g.2 ∂(siteGeneLaw σ ν ρ s) :=
  cons_premise3_site hσ hρ (fun ω => cons_isGTR_of_siteCaster (hs.caster ω)) hs.measurable_π
    hs.measurable_Q hs.measurable_w
    (fun ω => by
      obtain ⟨F, hF0, -, hgap, hw, hB⟩ := cons_site_scheme (hs.caster ω)
      exact ⟨F, hF0, hgap, hw, hB⟩)
    (fun ω _ hS hf _ hr => prop1_site hS hf (hs.caster ω) hr) hq hr

/-- **Premise 3 of Theorem 1 on `n` taxa** (`thm1:premises`), for CASTER-pair, by Proposition 1
(`prop1_pair`) on the induced quartet species tree for each draw of the parameters. -/
theorem premise3_pair {σ : SpeciesTree X} (hσ : σ.IsBinary) {Ω' : Type*} [MeasurableSpace Ω']
    {ν : Measure Ω'} {ρ : Ω' → MSCRateField X} {s : Ω' → PairScheme}
    (hρ : IsRateLaw ν ρ) (hs : IsPairSchemeLaw s) {q : QuartetTree X}
    (hq : Displays (unroot σ.clusters) q) {r : QuartetTree X} (hr : r ∈ q.alternatives) :
    ∫ g, quartetWeight (s g.1.2).w r g.2 ∂(pairGeneLaw σ ν ρ s) <
      ∫ g, quartetWeight (s g.1.2).w q g.2 ∂(pairGeneLaw σ ν ρ s) :=
  cons_premise3_pair hσ hρ (fun ω => cons_isGTR_of_pairCaster (hs.caster ω)) hs.measurable_π
    hs.measurable_Q hs.measurable_w
    (fun ω => by
      obtain ⟨F, hF0, -, hgap, hw, hB⟩ := cons_pair_scheme (hs.caster ω)
      exact ⟨F, hF0, hgap, hw, hB⟩)
    (fun ω _ hS hf _ hr => prop1_pair hS hf (hs.caster ω) hr) hq hr

/-- **CASTER's score** (Eq. 1, eq. S4) of the candidate tree `T` after the first `k` genes of the
data `g`: each gene contributes the weights of its scheme on its pattern, summed over the quartet
trees of `T`. -/
def siteScore {Ω' : Type*} (s : Ω' → SiteScheme) (k : ℕ)
    (g : ℕ → (MSCSources X × Ω') × (X → Nucleotide)) (T : Finset (Finset X)) : ℝ :=
  ∑ i ∈ range k, quartetSupport (fun q => quartetWeight (s (g i).1.2).w q (g i).2) T

/-- CASTER-pair's score. -/
def pairScore {Ω' : Type*} (s : Ω' → PairScheme) (k : ℕ)
    (g : ℕ → (MSCSources X × Ω') × (X → Nucleotide × Nucleotide)) (T : Finset (Finset X)) : ℝ :=
  ∑ i ∈ range k, quartetSupport (fun q => quartetWeight (s (g i).1.2).w q (g i).2) T

/-- The species tree `S` is the only binary tree of largest score. -/
def IsUniqueMax (score : Finset (Finset X) → ℝ) (S : Finset (Finset X)) : Prop :=
  ∀ T, IsBinaryTree T → T ≠ S → score T < score S

/-- **The unique maximum from the quartet margins**, as in the proof of Theorem 1 (eq. S14): if
each quartet tree displayed by the unrooted tree of the binary species tree `σ` has a larger weight
`c` than each of its alternatives, the unrooted species tree has a larger quartet support than
every other binary tree. Another binary tree is the unrooted tree of a rooted binary tree that
displays other quartet trees (`cons_exists_rooted_of_ne`), and the difference of the supports is
the sum of the margins on the sets of four species where they differ (`cons_quartetSupport_lt`). -/
theorem isUniqueMax_of_quartet_margins {σ : SpeciesTree X} (hσ : σ.IsBinary)
    {c : QuartetTree X → ℝ}
    (hm : ∀ q r : QuartetTree X, Displays (unroot σ.clusters) q → r ∈ q.alternatives →
      c r < c q) :
    IsUniqueMax (quartetSupport c) (unroot σ.clusters) := by
  intro T hT hne
  obtain ⟨R, hR, rfl, hdiff⟩ := cons_exists_rooted_of_ne hT hne
  have h := cons_quartetSupport_lt (cons_isBinaryClusterTree_species hσ) hR (m := c)
    (fun q _ hq r hr => hm q r (Phylogenetics.displays_unroot_iff.2 hq) hr) hdiff
  rwa [cons_quartetSupport_restrictWeight_univ, cons_quartetSupport_restrictWeight_univ] at h

/-- **Theorem 1** (`thm1`), for CASTER-site. On a binary species tree `σ`, with the genes
independent and identically distributed (their gene trees from the multispecies coalescent, their
parameters from a law `ν` satisfying Remark 2, one site per gene), the probability that the
unrooted species tree is the only binary tree that maximizes CASTER's score tends to one as the
number of genes grows: maximizing `W(S, M)` is a statistically consistent estimator of the
topology of the species tree. -/
theorem theorem1_site {σ : SpeciesTree X} (hσ : σ.IsBinary) {Ω' : Type*} [MeasurableSpace Ω']
    {ν : Measure Ω'} {ρ : Ω' → MSCRateField X} {s : Ω' → SiteScheme}
    (hρ : IsRateLaw ν ρ) (hs : IsSiteSchemeLaw s) :
    Tendsto (fun k => Measure.infinitePi (fun _ : ℕ => siteGeneLaw σ ν ρ s)
        {g | IsUniqueMax (siteScore s k g) (unroot σ.clusters)}) atTop (𝓝 1) := by
  have := isProbabilityMeasure_siteGeneLaw (σ := σ) hρ hs
  refine cons_tendsto_isUniqueMax (fun q => measurable_quartetWeight hs.measurable_w q)
    (C := Fintype.card (X × X × X × X) * 2) (fun g q => ?_) hσ
    (fun q hq r hr => premise3_site hσ hρ hs hq hr)
  exact abs_quartetWeight_le (by norm_num) (abs_siteWeight_le (hs.caster g.1.2)) q g.2

/-- **Theorem 1** (`thm1`), for CASTER-pair under the LM models. -/
theorem theorem1_pair {σ : SpeciesTree X} (hσ : σ.IsBinary) {Ω' : Type*} [MeasurableSpace Ω']
    {ν : Measure Ω'} {ρ : Ω' → MSCRateField X} {s : Ω' → PairScheme}
    (hρ : IsRateLaw ν ρ) (hs : IsPairSchemeLaw s) :
    Tendsto (fun k => Measure.infinitePi (fun _ : ℕ => pairGeneLaw σ ν ρ s)
        {g | IsUniqueMax (pairScore s k g) (unroot σ.clusters)}) atTop (𝓝 1) := by
  have := isProbabilityMeasure_pairGeneLaw (σ := σ) hρ hs
  refine cons_tendsto_isUniqueMax (fun q => measurable_quartetWeight hs.measurable_w q)
    (C := Fintype.card (X × X × X × X) * 2) (fun g q => ?_) hσ
    (fun q hq r hr => premise3_pair hσ hρ hs hq hr)
  exact abs_quartetWeight_le (by norm_num) (abs_pairWeight_le (hs.caster g.1.2)) q g.2

/-- CASTER-pair with the three LM weights summed, under F81 or K81 (which are in all three LM
models), the combination that CASTER-pair uses for pairs of sites with fewer than four distinct
letters (main text p. 8, supplementary p. S11-S12). -/
def PairScheme.IsSummed (s : PairScheme) : Prop :=
  (IsF81 s.π s.Q ∨ (s.π = uniformFreq ∧ IsK81 s.Q)) ∧
    s.w = fun xa xb xc xd => lm1Weight s.π xa xb xc xd + lm2Weight s.π xa xb xc xd +
      lm3Weight s.π xa xb xc xd

/-- The scheme laws for the summed weights. -/
structure IsSummedSchemeLaw {Ω' : Type*} [MeasurableSpace Ω'] (s : Ω' → PairScheme) : Prop where
  summed : ∀ ω, (s ω).IsSummed
  measurable_π : ∀ x, Measurable fun ω => (s ω).π x
  measurable_Q : ∀ x y, Measurable fun ω => (s ω).Q x y
  measurable_w : ∀ xa xb xc xd, Measurable fun ω => (s ω).w xa xb xc xd

/-- The models of CASTER-pair with the summed weights are GTR models. -/
theorem cons_isGTR_of_summed {s : PairScheme} (hs : s.IsSummed) : IsGTR s.π s.Q := by
  rcases hs.1 with h | ⟨hπ, h⟩
  · exact isGTR_of_isLM1 (isLMi_of_isF81 h).1
  · rw [hπ]
    exact isGTR_of_isLM1 (isLMi_of_isK81 h).1

/-- **The facts on the summed scheme that Proposition 1 uses**: Proposition 2 for each of the three
LM weights, which F81 and K81 satisfy, gives Proposition 2 for their sum, with the sum of the three
excesses. -/
theorem cons_summed_scheme {s : PairScheme} (hs : s.IsSummed) :
    ∃ F : ℝ → ℝ → ℝ, (∀ L, F L 0 = 0) ∧ (∀ L x, 0 < x → 0 < F L x) ∧
      cons_HasGap (quartetPairProb s.π s.Q) s.w F ∧ IsQuartetSymmetric s.w ∧
      ∀ xa xb xc xd, |s.w xa xb xc xd| ≤ 6 := by
  have hLM : IsLM1 s.π s.Q ∧ IsLM2 s.π s.Q ∧ IsLM3 s.π s.Q := by
    rcases hs.1 with h | ⟨hπ, h⟩
    · exact isLMi_of_isF81 h
    · rw [hπ]; exact isLMi_of_isK81 h
  have hπ : IsPosDist s.π := (cons_isRateMatrix_of_isGTR (cons_isGTR_of_summed hs)).2.2.2
  obtain ⟨⟨a1, b1, c1, d1, hp1, hQ1⟩, ⟨a2, b2, c2, d2, hp2, hQ2⟩, ⟨a3, b3, c3, d3, hp3, hQ3⟩⟩ := hLM
  obtain ⟨α₁, β₁, γ₁, -, hβ₁, hγ₁, h₁⟩ :=
    prop2_pair (w := lm1Weight s.π) ⟨a1, b1, c1, d1, Or.inl ⟨hp1, hQ1, rfl⟩⟩
  obtain ⟨α₂, β₂, γ₂, -, hβ₂, hγ₂, h₂⟩ :=
    prop2_pair (w := lm2Weight s.π) ⟨a2, b2, c2, d2, Or.inr (Or.inl ⟨hp2, hQ2, rfl⟩)⟩
  obtain ⟨α₃, β₃, γ₃, -, hβ₃, hγ₃, h₃⟩ :=
    prop2_pair (w := lm3Weight s.π) ⟨a3, b3, c3, d3, Or.inr (Or.inr ⟨hp3, hQ3, rfl⟩)⟩
  obtain ⟨z₁, p₁⟩ := cons_excess_props (α := α₁) hβ₁ hγ₁
  obtain ⟨z₂, p₂⟩ := cons_excess_props (α := α₂) hβ₂ hγ₂
  obtain ⟨z₃, p₃⟩ := cons_excess_props (α := α₃) hβ₃ hγ₃
  refine ⟨fun L x => γ₁ * Real.exp (-α₁ * L) * (1 - Real.exp (-β₁ * x)) +
      γ₂ * Real.exp (-α₂ * L) * (1 - Real.exp (-β₂ * x)) +
      γ₃ * Real.exp (-α₃ * L) * (1 - Real.exp (-β₃ * x)),
    fun L => by simp only [z₁, z₂, z₃, add_zero],
    fun L x hx => add_pos (add_pos (p₁ L x hx) (p₂ L x hx)) (p₃ L x hx), ?_, ?_, ?_⟩
  · intro ℓa ℓb ℓc ℓd ℓx
    obtain ⟨e₁, f₁⟩ := h₁ ℓa ℓb ℓc ℓd ℓx
    obtain ⟨e₂, f₂⟩ := h₂ ℓa ℓb ℓc ℓd ℓx
    obtain ⟨e₃, f₃⟩ := h₃ ℓa ℓb ℓc ℓd ℓx
    have L0 : cons_quartetMean (quartetPairProb s.π s.Q) ℓa ℓb ℓc ℓd ℓx s.w =
        expectedPairWeight s.π s.Q ℓa ℓb ℓc ℓd ℓx (lm1Weight s.π) +
        expectedPairWeight s.π s.Q ℓa ℓb ℓc ℓd ℓx (lm2Weight s.π) +
        expectedPairWeight s.π s.Q ℓa ℓb ℓc ℓd ℓx (lm3Weight s.π) := by
      rw [hs.2]; simp only [cons_quartetMean, expectedPairWeight, mul_add, sum_add_distrib]
    have L1 : cons_quartetMean (quartetPairProb s.π s.Q) ℓa ℓb ℓc ℓd ℓx (toACBD s.w) =
        expectedPairWeight s.π s.Q ℓa ℓb ℓc ℓd ℓx (toACBD (lm1Weight s.π)) +
        expectedPairWeight s.π s.Q ℓa ℓb ℓc ℓd ℓx (toACBD (lm2Weight s.π)) +
        expectedPairWeight s.π s.Q ℓa ℓb ℓc ℓd ℓx (toACBD (lm3Weight s.π)) := by
      rw [hs.2]; simp only [cons_quartetMean, expectedPairWeight, toACBD, mul_add, sum_add_distrib]
    have L2 : cons_quartetMean (quartetPairProb s.π s.Q) ℓa ℓb ℓc ℓd ℓx (toADBC s.w) =
        expectedPairWeight s.π s.Q ℓa ℓb ℓc ℓd ℓx (toADBC (lm1Weight s.π)) +
        expectedPairWeight s.π s.Q ℓa ℓb ℓc ℓd ℓx (toADBC (lm2Weight s.π)) +
        expectedPairWeight s.π s.Q ℓa ℓb ℓc ℓd ℓx (toADBC (lm3Weight s.π)) := by
      rw [hs.2]; simp only [cons_quartetMean, expectedPairWeight, toADBC, mul_add, sum_add_distrib]
    rw [L0, L1, L2]
    constructor <;> linarith
  · rw [hs.2]
    obtain ⟨s1, s2, s3⟩ := isQuartetSymmetric_lmWeight classRY (piR s.π * piY s.π)
    obtain ⟨t1, t2, t3⟩ := isQuartetSymmetric_lmWeight classWS ((s.π A + s.π T) * (s.π C + s.π G))
    obtain ⟨u1, u2, u3⟩ := isQuartetSymmetric_lmWeight classMK ((s.π A + s.π C) * (s.π G + s.π T))
    refine ⟨fun xa xb xc xd => ?_, fun xa xb xc xd => ?_, fun xa xb xc xd => ?_⟩ <;>
      simp only [lm1Weight, lm2Weight, lm3Weight]
    · rw [s1, t1, u1]
    · rw [s2, t2, u2]
    · rw [s3, t3, u3]
  · rw [hs.2]
    intro xa xb xc xd
    obtain ⟨-, -, b1, b2, b3⟩ := weights_bounded hπ
    calc |lm1Weight s.π xa xb xc xd + lm2Weight s.π xa xb xc xd + lm3Weight s.π xa xb xc xd|
        ≤ |lm1Weight s.π xa xb xc xd| + |lm2Weight s.π xa xb xc xd| +
          |lm3Weight s.π xa xb xc xd| := abs_add_three _ _ _
      _ ≤ 2 + 2 + 2 := add_le_add_three (b1 _ _ _ _) (b2 _ _ _ _) (b3 _ _ _ _)
      _ = 6 := by norm_num

/-- Proposition 1 for the summed weights: the pairing argument (`cons_prop1_four`) with
Proposition 2 for the sum of the three LM weights (`cons_summed_scheme`). -/
theorem cons_prop1_summed {S : QuartetSpeciesTree} (hS : S.IsValid) (hf : 0 < S.f)
    {s : PairScheme} (hs : s.IsSummed) {ρ : RateField} (hρ : IsQuartetRate ρ) :
    ∫ ω, pairGivenTree (S.suGeneTree ρ (S.geneTree ω)) s (toACBD s.w) ∂sourcesLaw <
        ∫ ω, pairGivenTree (S.suGeneTree ρ (S.geneTree ω)) s s.w ∂sourcesLaw ∧
      ∫ ω, pairGivenTree (S.suGeneTree ρ (S.geneTree ω)) s (toACBD s.w) ∂sourcesLaw =
        ∫ ω, pairGivenTree (S.suGeneTree ρ (S.geneTree ω)) s (toADBC s.w) ∂sourcesLaw := by
  obtain ⟨hQ, -, hrev, hπ⟩ := cons_isRateMatrix_of_isGTR (cons_isGTR_of_summed hs)
  obtain ⟨F, hF0, hFpos, hgap, hw, hB⟩ := cons_summed_scheme hs
  have h := cons_prop1_four (law := fun H len x => treePairProb H len s.π s.Q x)
    (cons_isPulley_pair hrev) hw hF0 hFpos hgap hB
    (fun H len hH hlen => cons_pairLaw_prob (a := 0) (b := 1) (c := 2) (d := 3)
      (by decide) (by decide) hQ hrev
      (fun x => (hπ.1 x).le) hπ.2 hH hlen)
    (fun H x => cons_measurable_pairLaw _ _ H x) hS hf hρ
  exact ⟨h.2.2.2.1, h.2.2.2.2⟩

/-- **CASTER-pair with the summed weights under F81 and K81** (`main:pair-sum`): "With additional
counters, CASTER-pair is still statistically consistent under simpler models such as F81 and K81"
(supplementary p. S12), for the weights `LM1 + LM2 + LM3` on every pair of sites. CASTER-pair
switches between the weights of LM1 alone (pairs with four distinct letters) and the sum by the
letters of the whole columns; with more than four species that switch makes the expected weights
of the two alternative topologies of a quartet differ on one gene tree, so that Proposition 2 and
the proof of Theorem 1 do not apply to it. -/
theorem theorem1_pair_sum {σ : SpeciesTree X} (hσ : σ.IsBinary) {Ω' : Type*} [MeasurableSpace Ω']
    {ν : Measure Ω'} {ρ : Ω' → MSCRateField X} {s : Ω' → PairScheme}
    (hρ : IsRateLaw ν ρ) (hs : IsSummedSchemeLaw s) :
    Tendsto (fun k => Measure.infinitePi (fun _ : ℕ => pairGeneLaw σ ν ρ s)
        {g | IsUniqueMax (pairScore s k g) (unroot σ.clusters)}) atTop (𝓝 1) := by
  have := cons_isProbabilityMeasure_pairGeneLaw (σ := σ) hρ
    (fun ω => cons_isGTR_of_summed (hs.summed ω)) hs.measurable_π hs.measurable_Q
  refine cons_tendsto_isUniqueMax (fun q => measurable_quartetWeight hs.measurable_w q)
    (C := Fintype.card (X × X × X × X) * 6) (fun g q => ?_) hσ
    (fun q hq r hr => cons_premise3_pair hσ hρ (fun ω => cons_isGTR_of_summed (hs.summed ω))
      hs.measurable_π hs.measurable_Q hs.measurable_w
      (fun ω => by
        obtain ⟨F, hF0, -, hgap, hw, hB⟩ := cons_summed_scheme (hs.summed ω)
        exact ⟨F, hF0, hgap, hw, hB⟩)
      (fun ω _ hS hf _ hr => cons_prop1_summed hS hf (hs.summed ω) hr) hq hr)
  obtain ⟨-, -, -, -, -, hB⟩ := cons_summed_scheme (hs.summed g.1.2)
  exact abs_quartetWeight_le (by norm_num) hB q g.2

end Caster
