module

public import Phylogenetics.MSC.Times.Basic
public import Phylogenetics.Coalescent.Times.Kingman
public import Wastral.Length.MSCTimes.Restrict
public import Wastral.Length.MSCTimes.Induce
public import Wastral.Length.MSCTimes.Valid
public import Mathlib.Probability.ProductMeasure

/-!
# The multispecies coalescent with recombination

The coalescent with recombination along a genome of `k` sites (Hudson 1983, "Properties of a
neutral allele model with intragenic recombination", Theor. Popul. Biol. 23; its graph of
ancestry is the ancestral recombination graph of Griffiths and Marjoram 1997), run on a rooted
species tree `σ` on the finite set `X` of species, one lineage sampled per species.

## The model

* **Sites** are `Fin k`. The breakpoint `b` lies between the sites `b` and `b + 1`; its
  recombination rate, in coalescent units, is `r b ≥ 0`.
* **A lineage** (`Lineage`) carries its ancestral material, a set of sites, and for each site the
  timed tree of that site below it (`Phylogenetics.TimedTree`, on the species below it at that
  site).
  The trees of the sites outside the material are not read.
* **A state of a population** (`State`) is the list of its lineages and, for each site, the tree
  of that site if the site has found its most recent common ancestor (MRCA).
* **The population of a cluster `A`** of `σ` is the branch above its node, from
  `Phylogenetics.speciesHeight σ A` to `Phylogenetics.populationTop σ A` (`⊤` for the root), as
  in the multispecies coalescent of `Phylogenetics.mscLineages`. In it, events occur at the total
  rate `rate r s`:
  * every pair of lineages coalesces at rate `1`. The new lineage carries the union of the
    materials; at a site carried by both, the two trees join at the current height; at a site
    carried by one, its tree is kept (`Lineage.coalesce`);
  * every lineage recombines at every breakpoint `b` strictly inside the span of its material
    (`min ≤ b < max`) at rate `r b`. It splits into its material at sites `≤ b` and its material
    at sites `> b`, each with its trees (`Lineage.left`, `Lineage.right`);
  * after each event, a site whose tree holds all the species has found its MRCA: it leaves the
    material and its tree is recorded, and lineages left with no material are dropped
    (`State.settle`). This is Hudson's convention of following ancestral material only. Since the
    tree of a site must hold every species, a site finds its MRCA only in the root population.
* **Between populations**: the lineages leaving the populations of the children of `A` enter the
  population of `A` together; the population of the leaf `{x}` is entered by the sampled lineage
  of `x`, at the height of the leaf, carrying all the sites with the leaf `x` as their tree
  (`enteringState`).
* **The root population** has no top: it runs until every site has found its MRCA. The genealogy
  of the site `j` (`genealogy`) is the tree that `j` holds when it finds its MRCA (a leaf at
  height `0` if it never does).

## Construction from sources

Each population reads its own sequence of independent sources `(E, U)`, `E` exponential with rate
`1` and `U` uniform on `[0, 1)` (`popSourceLaw`); the sources of the populations are independent
(`hudsonLaw`). From a state `s` at height `t`, with total rate `λ = rate r s > 0`, the next event
comes at the height `t + E / λ`, if that is below the top of the population; `U` picks it among the
events in proportion to their rates (`pickEvent`). Otherwise the lineages leave the population
(`stepPop`, `runPop`, `outPop`). Since `E / λ` is exponential with rate `λ`, this is the
continuous-time Markov chain of Hudson's model. On the event, of probability zero, that infinitely
many events come before the top, `outPop` returns the state entering the population.

## Main definitions

* `Lineage`, `State`, `events`, `rate`, `stepPop`, `runPop`, `outPop`: one population.
* `leavingState σ r η A`: the state leaving the population of `A`, for the sources `η`;
  `rootRun`: the steps of the root population; `genealogy σ r η j`: the genealogy of the site `j`.
* `popSourceLaw`, `hudsonLaw`: the law of the sources.

## Facts on the model

* `isProbabilityMeasure_hudsonLaw`: the law of the sources is a probability measure.
* `Caster.Hudson.length_carriers_le`, `Caster.Hudson.length_lins_le` (`Caster.Hudson.Valid`):
  along the process, each site is carried by at most `|X|` lineages, so there are at most `k |X|`
  lineages.
* `Caster.Hudson.measurable_genealogy` (`Caster.Hudson.Measurable`): the clusters and heights of
  the genealogies (`Phylogenetics.TimedTree.profile`) are a measurable function of the sources.
* `Caster.Hudson.hudson_marginal` (`Caster.Hudson.Marginal`): the genealogy of each site has the
  law of the gene tree of the multispecies coalescent.
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory Phylogenetics Wastral

namespace Caster.Hudson

/-! ### Lineages and states -/

/-- **A lineage** of a genome of `k` sites: its ancestral material and the timed tree of each site
below it. The trees of the sites outside the material are not read. -/
structure Lineage (X : Type*) (k : ℕ) where
  /-- The ancestral material: the sites the lineage carries. -/
  sites : Finset (Fin k)
  /-- The timed tree of each site below the lineage. -/
  tree : Fin k → TimedTree X

/-- **The state of a population**: its lineages, and for each site the tree of that site if the
site has found its most recent common ancestor. -/
structure State (X : Type*) (k : ℕ) where
  /-- The lineages present. -/
  lins : List (Lineage X k)
  /-- The tree of each site that has found its most recent common ancestor. -/
  found : Fin k → Option (TimedTree X)

/-- An event of the process: `Sum.inl (a, b)`, the coalescence of the lineages at the positions
`a < b`; `Sum.inr (a, b)`, the recombination of the lineage at the position `a` at the breakpoint
`b`. -/
abbrev Event : Type := (ℕ × ℕ) ⊕ (ℕ × ℕ)

variable {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}

namespace Lineage

/-- The breakpoints strictly inside the span of the material of `l`: the `b` with
`min ≤ b < max`. -/
def breaks (l : Lineage X k) : List ℕ :=
  (List.range k).filter fun b =>
    decide (∃ i ∈ l.sites, (i : ℕ) ≤ b) && decide (∃ i ∈ l.sites, b < i)

/-- The part of `l` at the sites `≤ b`. -/
def left (l : Lineage X k) (b : ℕ) : Lineage X k := ⟨l.sites.filter fun i => (i : ℕ) ≤ b, l.tree⟩

/-- The part of `l` at the sites `> b`. -/
def right (l : Lineage X k) (b : ℕ) : Lineage X k := ⟨l.sites.filter fun i => b < (i : ℕ), l.tree⟩

/-- **The coalescence of two lineages** at height `t`: the union of their materials; at a site
carried by both, their trees join at `t`; at a site carried by one, its tree is kept. -/
def coalesce (u v : Lineage X k) (t : ℝ) : Lineage X k where
  sites := u.sites ∪ v.sites
  tree i := if i ∈ u.sites then (if i ∈ v.sites then (u.tree i).join (v.tree i) t else u.tree i)
    else v.tree i

/-- The tree of the site `i` holds all the species. -/
def Complete (l : Lineage X k) (i : Fin k) : Prop := (l.tree i).tree.leafSet = univ

instance (l : Lineage X k) (i : Fin k) : Decidable (l.Complete i) :=
  inferInstanceAs (Decidable (_ = _))

/-- `l` without the sites whose tree holds all the species. -/
def settle (l : Lineage X k) : Lineage X k := ⟨l.sites.filter fun i => ¬ l.Complete i, l.tree⟩

end Lineage

namespace State

/-- The forest of the site `j`: the trees of `j` of the lineages carrying it, and the tree of `j`
if it has found its most recent common ancestor. -/
def forest (s : State X k) (j : Fin k) : List (TimedTree X) :=
  s.lins.filterMap (fun l => if j ∈ l.sites then some (l.tree j) else none) ++ (s.found j).toList

/-- The coalescence of the lineages at the positions `a < b` at height `t`: the two are removed
and the new lineage is put last. -/
def coalesce (s : State X k) (a b : ℕ) (t : ℝ) : State X k :=
  match s.lins[a]?, s.lins[b]? with
  | some u, some v => ⟨(s.lins.eraseIdx b).eraseIdx a ++ [u.coalesce v t], s.found⟩
  | _, _ => s

/-- The recombination of the lineage at the position `a` at the breakpoint `b`: it is removed and
its two parts are put last. -/
def recombine (s : State X k) (a b : ℕ) : State X k :=
  match s.lins[a]? with
  | some l => ⟨s.lins.eraseIdx a ++ [l.left b, l.right b], s.found⟩
  | none => s

/-- The state after the event `e` at height `t`. -/
def apply (s : State X k) : Event → ℝ → State X k
  | .inl (a, b), t => s.coalesce a b t
  | .inr (a, b), _ => s.recombine a b

/-- **The sites that find their most recent common ancestor**: a site whose tree holds all the
species leaves the material and its tree is recorded; the lineages with no material left are
dropped. -/
def settle (s : State X k) : State X k where
  lins := (s.lins.map Lineage.settle).filter fun l => l.sites.Nonempty
  found i := match s.lins.find? (fun l => decide (i ∈ l.sites ∧ l.Complete i)) with
    | some l => some (l.tree i)
    | none => s.found i

/-- The union of two states. -/
def append (s s' : State X k) : State X k :=
  ⟨s.lins ++ s'.lins, fun i => (s.found i).or (s'.found i)⟩

/-- The state with no lineage and no site found. -/
def empty : State X k := ⟨[], fun _ => none⟩

end State

/-! ### One population -/

/-- **The events of the state `s` with their rates**: the coalescence of each pair of lineages,
at rate `1`; the recombination of each lineage at each breakpoint strictly inside the span of its
material, at the rate `r b` of the breakpoint. -/
def events (r : ℕ → ℝ) (s : State X k) : List (Event × ℝ) :=
  (lineagePairs s.lins.length).map (fun p => (Sum.inl p, 1)) ++
    s.lins.zipIdx.flatMap fun la => la.1.breaks.map fun b => (Sum.inr (la.2, b), r b)

/-- The total rate of the events of `s`. -/
def rate (r : ℕ → ℝ) (s : State X k) : ℝ := ((events r s).map Prod.snd).sum

/-- The event that `x` picks in a list of events with their rates: the first whose rates, summed
up to it, exceed `x`. For `x = U λ`, `U` uniform on `[0, 1)` and `λ` the total rate, each event is
picked with probability its rate over `λ`. -/
def pickEvent {α : Type*} : List (α × ℝ) → ℝ → Option α
  | [], _ => none
  | (e, w) :: rest, x => if x < w then some e else pickEvent rest (x - w)

/-- **One step in a population** of top `top`, from the state `st.1` at the height `st.2`, read
from the source `p = (E, U)`: if the total rate `λ` is positive and `st.2 + E / λ` is below the
top, the event picked by `U` happens at that height (`some`); otherwise the lineages leave the
population (`none`). -/
def stepPop (r : ℕ → ℝ) (top : WithTop ℝ) (p : ℝ × ℝ) (st : State X k × ℝ) :
    Option (State X k × ℝ) :=
  if 0 < rate r st.1 ∧ ((st.2 + p.1 / rate r st.1 : ℝ) : WithTop ℝ) < top then
    (pickEvent (events r st.1) (p.2 * rate r st.1)).map fun e =>
      ((st.1.apply e (st.2 + p.1 / rate r st.1)).settle, st.2 + p.1 / rate r st.1)
  else none

/-- **At most `n` steps in a population**, reading the sources `ω 0, ω 1, …`; once the lineages
leave the population, the state is kept. -/
def runPop (r : ℕ → ℝ) (top : WithTop ℝ) : ℕ → State X k × ℝ → (ℕ → ℝ × ℝ) → State X k × ℝ
  | 0, st, _ => st
  | n + 1, st, ω =>
    match stepPop r top (ω 0) st with
    | some st' => runPop r top n st' fun m => ω (m + 1)
    | none => st

open Classical in
/-- **The state leaving a population**: the state of the run when the lineages leave the
population; the state entering it if they never do (which has probability zero). -/
def outPop (r : ℕ → ℝ) (top : WithTop ℝ) (st : State X k × ℝ) (ω : ℕ → ℝ × ℝ) : State X k :=
  if h : ∃ n, stepPop r top (ω n) (runPop r top n st ω) = none then
    (runPop r top (Nat.find h) st ω).1
  else st.1

/-! ### The species tree -/

/-- The lineage of the species `x`, sampled at height `h`, carrying all the sites. -/
def sample (k : ℕ) (x : X) (h : ℝ) : Lineage X k := ⟨univ, fun _ => TimedTree.leaf x h⟩

/-- **The state leaving the population of the cluster `A`** of the species tree `σ`, for the
sources `η`: the state entering it (the lineage of `x`, sampled at the height of the leaf, for
`A = {x}`; the states leaving its children otherwise), run from the bottom of its branch to its
top with the sources `η A`. -/
def leavingState (σ : SpeciesTree X) (r : ℕ → ℝ) (η : Finset X → ℕ → ℝ × ℝ) (A : Finset X) :
    State X k :=
  outPop r (populationTop σ A)
    ((State.append ⟨if A.card = 1 then A.toList.map fun x => sample k x (speciesHeight σ A) else [],
        fun _ => none⟩
      (((childClusters σ.clusters A).toList.attach.map fun B => leavingState σ r η B.1).foldr
        State.append State.empty)).settle, speciesHeight σ A) (η A)
termination_by A.card
decreasing_by
  rename_i B
  exact Finset.card_lt_card (mem_childClusters.1 (Finset.mem_toList.1 B.2)).2.1

/-- The state entering the population of the cluster `A`. -/
def enteringState (σ : SpeciesTree X) (r : ℕ → ℝ) (η : Finset X → ℕ → ℝ × ℝ) (A : Finset X) :
    State X k :=
  (State.append ⟨if A.card = 1 then A.toList.map fun x => sample k x (speciesHeight σ A) else [],
      fun _ => none⟩
    (((childClusters σ.clusters A).toList.map fun B => leavingState σ r η B).foldr
      State.append State.empty)).settle

/-- The first `n` steps of the root population. -/
def rootRun (σ : SpeciesTree X) (r : ℕ → ℝ) (η : Finset X → ℕ → ℝ × ℝ) (n : ℕ) :
    State X k × ℝ :=
  runPop r (populationTop σ univ) n (enteringState σ r η univ, speciesHeight σ univ) (η univ)

/-- A leaf at height `0`: the genealogy of a site that never finds its most recent common
ancestor. -/
def defaultTree (σ : SpeciesTree X) : TimedTree X :=
  .leaf (σ.nonempty_of_mem univ σ.univ_mem).choose 0

open Classical in
/-- **The genealogy of the site `j`**: the tree that `j` holds when it finds its most recent common
ancestor in the root population (`defaultTree σ` if it never does). -/
def genealogy (σ : SpeciesTree X) (r : ℕ → ℝ) (η : Finset X → ℕ → ℝ × ℝ) (j : Fin k) :
    TimedTree X :=
  if h : ∃ n, ((rootRun σ r η n).1.found j).isSome then
    ((rootRun σ r η (Nat.find h)).1.found j).getD (defaultTree σ)
  else defaultTree σ

/-! ### The law of the sources -/

/-- The uniform law on `[0, 1)`. -/
def uniform01 : Measure ℝ := volume.restrict (Set.Ico 0 1)

instance : IsProbabilityMeasure uniform01 :=
  ⟨by rw [uniform01, Measure.restrict_apply_univ, Real.volume_Ico, sub_zero, ENNReal.ofReal_one]⟩

/-- The law of the sources of one population: independent pairs `(E, U)`, `E` exponential with
rate `1` and `U` uniform on `[0, 1)`, independent. -/
def popSourceLaw : Measure (ℕ → ℝ × ℝ) :=
  Measure.infinitePi fun _ => (expMeasure 1).prod uniform01

instance : IsProbabilityMeasure popSourceLaw := by
  unfold popSourceLaw
  infer_instance

variable (X) in
/-- **The law of the sources**: the sources of the populations, indexed by the sets of species
(those that are not clusters are not read), are independent, each with law `popSourceLaw`. -/
def hudsonLaw : Measure (Finset X → ℕ → ℝ × ℝ) := Measure.pi fun _ => popSourceLaw

/-- The law of the sources is a probability measure. -/
instance isProbabilityMeasure_hudsonLaw : IsProbabilityMeasure (hudsonLaw X) := by
  unfold hudsonLaw
  infer_instance

end Caster.Hudson
