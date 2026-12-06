module

public import Mathlib

/-!
# The two-locus coalescent of a pair unit: the chain of the relevant material

Zhang, Nielsen, Mirarab (2025), main text p. 8 and supplementary p. S5 (`supp:hudson`): CASTER-pair
under Hudson's coalescent with recombination. A pair unit is two sites of a genome that share
their substitution parameters; their genealogies come from the two-locus coalescent on the species
tree, with a recombination rate between the two sites.

For the topology `xy|zw` of a quartet, the weight of a pair depends on the genealogy `G₁` of the
first site through the path between `x` and `y`, and on the genealogy `G₂` of the second site
through the path between `z` and `w`. The ancestral material that matters is four *atoms*: the
first site of `x` and of `y` (atoms `0`, `1`) and the second site of `z` and of `w` (atoms `2`,
`3`); the atoms `0, 1` and `2, 3` are *partners*. Going back in time, the lineages carrying them
form a Markov chain on the partitions of the atoms (the sampling consistency of the coalescent with
recombination):

* two lineages in one population coalesce at rate `1` per coalescent unit (CU);
* a lineage carrying atoms of both sites splits into its atoms of each site at rate `R`;
* while an atom is not on the lineage of its partner, its genealogy accumulates substitution
  length at the rate `μ` of its population (SU per CU): the weight `exp (-λ d)` of the path is the
  survival probability of the chain killed at rate `λ μ` per such atom.

## The configurations

A configuration `b : Fin 4 → Fin 4` labels each atom by the smallest atom on its lineage
(`Canonical`). A population moves only its *active* atoms `A` (the atoms of the species below it);
the lineage of an inactive atom is in another population.

* `mergeCfg b (l, l')`: the lineages labelled `l < l'` coalesce.
* `splitCfg b l`: the lineage labelled `l` separates its atoms of the second site; its label is
  then an atom of the first site (`l < 2`), and the new lineage takes the smallest atom of the
  second site it carries.
* `apart K b`: the atoms of `K` that are not on the lineage of their partner.

## The chain

The chain is written by uniformization: with `Λ = unifRate R c` at least the total rate of the
events and of the killing, the transfer of a population of length `x` is
`∑ₙ e^{-Λx} (Λx)ⁿ / n! Pⁿ`, where `P = I + (Q - K) / Λ` is the substochastic kernel `kernel`
(the matrix `e^{x (Q - K)}` of the generator `Q` with killing `K`).

* `kernel A K R c f b`: one step of the uniformized chain from `b`, with the active atoms `A`, the
  killed atoms `K`, recombination rate `R` and killing rate `c` per atom.
* `segOp A K R c x f`: the transfer of a population segment of CU length `x`.
* `popOp A lam R segs f`: the transfer of a population cut into segments `(length, rate)`, the
  killing rate of a segment being `lam` times its substitution rate.
* `rootVal R c`: the root population, of infinite length, from each configuration: the
  probability that the chain is never killed, `⨅ₙ Pⁿ 1`.
* `pairCoeffs lam ss`: for two partner atoms apart at the bottom of a population, the weights at
  its top of the configurations apart and merged; `segLength`, `segSU`: the CU and SU lengths of a
  population; `segRateD d ss u`: its rate at the offset `u` from its bottom, `d` above it.
-/

@[expose] public noncomputable section

open Finset

namespace Caster.Hudson.PairUnit

/-! ### Configurations -/

/-- A configuration of the four atoms: `b i` labels the lineage that carries the atom `i`. -/
abbrev Cfg : Type := Fin 4 → Fin 4

/-- The configuration with every atom on its own lineage. -/
def Cfg.init : Cfg := fun i => i

/-- The partner of an atom: `0 ↔ 1` (the first site), `2 ↔ 3` (the second site). -/
def partner (i : Fin 4) : Fin 4 := ![1, 0, 3, 2] i

/-- **Canonical labels**: each atom is labelled by an atom of its lineage at most itself, and a
label labels itself; so the label of a lineage is its smallest atom. -/
def Canonical (b : Cfg) : Prop := ∀ i, b i ≤ i ∧ b (b i) = b i

/-- The lineages of `b` lie each in the population of `A` or outside it. -/
def Closed (A : Finset (Fin 4)) (b : Cfg) : Prop := ∀ i, (b i ∈ A ↔ i ∈ A)

/-- The coalescence of the lineages labelled `p.1 < p.2`. -/
def mergeCfg (b : Cfg) (p : Fin 4 × Fin 4) : Cfg := fun i => if b i = p.2 then p.1 else b i

/-- The recombination of the lineage labelled `l < 2`: its atoms of the second site leave it, on a
new lineage labelled by the smallest of them. -/
def splitCfg (b : Cfg) (l : Fin 4) : Cfg :=
  fun i => if 2 ≤ i ∧ b i = l then (if b 2 = l then 2 else 3) else b i

/-- The pairs of active lineages, by their labels `l < l'`. -/
def mergePairs (A : Finset (Fin 4)) (b : Cfg) : Finset (Fin 4 × Fin 4) :=
  univ.filter fun p => p.1 < p.2 ∧ b p.1 = p.1 ∧ b p.2 = p.2 ∧ p.1 ∈ A ∧ p.2 ∈ A

/-- The active lineages carrying atoms of both sites, by their labels. -/
def splitLabels (A : Finset (Fin 4)) (b : Cfg) : Finset (Fin 4) :=
  univ.filter fun l => l < 2 ∧ b l = l ∧ l ∈ A ∧ (b 2 = l ∨ b 3 = l)

/-- The number of atoms of `K` not on the lineage of their partner. -/
def apart (K : Finset (Fin 4)) (b : Cfg) : ℕ := (K.filter fun i => b i ≠ b (partner i)).card

/-! ### The uniformized chain -/

/-- The uniformization rate `Λ`: at least the total rate of the events (at most `6` coalescences
and `2` recombinations) and of the killing (at most `4` atoms). -/
def unifRate (R c : ℝ) : ℝ := 7 + 2 * R + 4 * c

/-- **One step of the uniformized chain** `P = I + (Q - K) / Λ`: from `b`, each coalescence of
two active lineages with probability `1 / Λ`, each recombination with probability `R / Λ`, and
the killing of the atoms of `K` apart from their partners at rate `c` each. -/
def kernel (A K : Finset (Fin 4)) (R c : ℝ) (f : Cfg → ℝ) (b : Cfg) : ℝ :=
  (1 - ((mergePairs A b).card + R * (splitLabels A b).card + c * apart K b) / unifRate R c) *
      f b +
    ((∑ p ∈ mergePairs A b, f (mergeCfg b p)) + R * ∑ l ∈ splitLabels A b, f (splitCfg b l)) /
      unifRate R c

/-- The Poisson weights `e^{-t} tⁿ / n!`. -/
def poissonW (t : ℝ) (n : ℕ) : ℝ := Real.exp (-t) * t ^ n / n.factorial

/-- **The transfer of a population segment** of CU length `x`: `e^{x (Q - K)} f` by
uniformization. -/
def segOp (A K : Finset (Fin 4)) (R c x : ℝ) (f : Cfg → ℝ) (b : Cfg) : ℝ :=
  ∑' n, poissonW (unifRate R c * x) n * (kernel A K R c)^[n] f b

/-- A segment of a population: its length in coalescent units and its substitution rate (SU per
CU). -/
abbrev Seg : Type := ℝ × ℝ

/-- **The transfer of a population** cut into segments, from the bottom up, with the active atoms
`A`, all killed, at `lam` times the substitution rate of each segment. -/
def popOp (A : Finset (Fin 4)) (lam R : ℝ) : List Seg → (Cfg → ℝ) → Cfg → ℝ
  | [], f => f
  | s :: ss, f => segOp A A R (lam * s.2) s.1 (popOp A lam R ss f)

/-- **The root population**, of infinite length, all atoms active and killed at rate `c`: the
probability `⨅ₙ Pⁿ 1` that the chain from `b` is never killed. -/
def rootVal (R c : ℝ) (b : Cfg) : ℝ := ⨅ n : ℕ, (kernel univ univ R c)^[n] (fun _ => 1) b

/-! ### A pair of atoms of one site -/

/-- The weights at the top of a population of the two states of a pair of atoms of one site that
start apart: apart (`.1`, killed at rate `2 lam μ` throughout) and merged (`.2`, killed until the
merge). -/
def pairCoeffs (lam : ℝ) : List Seg → ℝ × ℝ
  | [] => (1, 0)
  | s :: ss =>
    let a := Real.exp (-(1 + 2 * lam * s.2) * s.1)
    let r := pairCoeffs lam ss
    (a * r.1, (1 - a) / (1 + 2 * lam * s.2) + a * r.2)

/-- The total CU length of a population. -/
def segLength (ss : List Seg) : ℝ := (ss.map Prod.fst).sum

/-- The total SU length of a population, `∑ length × rate`. -/
def segSU (ss : List Seg) : ℝ := (ss.map fun s => s.1 * s.2).sum

theorem segLength_cons (s : Seg) (ss : List Seg) : segLength (s :: ss) = s.1 + segLength ss := by
  simp [segLength]

theorem segSU_cons (s : Seg) (ss : List Seg) : segSU (s :: ss) = s.1 * s.2 + segSU ss := by
  simp [segSU]

/-- The rate at the offset `u` along a list of segments, `d` beyond them. -/
def segRateD (d : ℝ) : List Seg → ℝ → ℝ
  | [], _ => d
  | s :: ss, u => if u < s.1 then s.2 else segRateD d ss (u - s.1)

end Caster.Hudson.PairUnit
