module

public import Astral.Approach.Coalescent

/-!
# The most probable quartet gene tree (lean4-astral)

Under the multispecies coalescent on a binary species tree, every quartet tree that the species
tree displays is strictly more probable, as the quartet tree of a gene tree, than either of its two
alternatives. Zhang, Nielsen, Mirarab (2025) state it ("for any four species (a quartet), the most
likely gene tree is the species tree under the multi-species coalescent (MSC)", refs. 35-38, among
them Allman, Degnan, Rhodes 2011). The repository lean4-astral proves it
(`Astral.quartet_prob_lt`, its row `thm2:quartet`: Degnan's four-taxon statement with Lemma 5 of
Allman, Degnan, Rhodes 2011).
-/

@[expose] public section

open Phylogenetics

namespace External.Astral

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **The quartet trees of the species tree are the most probable** (`astral:thm2:quartet`). -/
theorem quartet_prob_lt {σ : SpeciesTree X} (hσ : σ.IsBinary) {s r : QuartetTree X}
    (hs : Displays (unroot σ.clusters) s) (hr : r ∈ s.alternatives) :
    displayCF (σ.rootedDist id) unroot r < displayCF (σ.rootedDist id) unroot s :=
  _root_.Astral.quartet_prob_lt hσ hs hr

end External.Astral
