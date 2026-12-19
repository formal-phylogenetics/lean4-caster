# CASTER (Zhang, Nielsen, Mirarab 2025), in Lean

[![Lean Action CI](https://github.com/formal-phylogenetics/lean4-caster/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/formal-phylogenetics/lean4-caster/actions/workflows/lean_action_ci.yml)

This repository is a Lean 4 formalization of Chao Zhang, Rasmus Nielsen and Siavash
Mirarab (2025), "CASTER: Direct species tree inference from whole-genome alignments", Science
387(6737), eadk9688, [doi:10.1126/science.adk9688](https://doi.org/10.1126/science.adk9688), with
its Supplementary Materials. CASTER estimates a species tree directly from a whole-genome alignment:
it gives each site (CASTER-site) or pair of sites (CASTER-pair) a weight, positive, zero or
negative, for each of the three topologies of each quartet of species, and looks for the tree whose
quartet trees have the largest total weight. The paper proves that this estimator is statistically
consistent under the multispecies coalescent with the JC69, F84 or lumpable (LM) substitution
models and rates that vary across genes and branches (Theorem 1), from an identity for the expected
weights on one gene tree (Proposition 2) and an average over the coalescent (Proposition 1); that
its greedy search with a dynamic program over tripartitions finds the species tree given enough
data (Theorem 2); and it bounds the running time of the search and claims consistency under the
coalescent with recombination.

Every mathematical claim of the paper and of its supplement is formalized and proved, including
consistency under the coalescent with recombination, which the paper only sketches: for
CASTER-site, and for CASTER-pair when the two sites of a pair share their substitution process.
Several
statements are false as printed (the F84 weights of Fig. 1D, the memory bounds of the search as its
pseudocode orders the recursion, the consistency of CASTER-pair's switching of weights, the
unconditional running time of the two-step search, and the uniqueness claim of fig. S1): each is
proved in corrected form beside a Lean refutation of the printed one. The results that the proofs
take from other works are proved, here or in the formalizations this repository requires. The
paper belongs to the hub
[lean4-phylo-species-tree](https://github.com/formal-phylogenetics/lean4-phylo-species-tree), in
the collection rooted at
[lean4-phylogenetics](https://github.com/formal-phylogenetics/lean4-phylogenetics).

## Status

| Part of the paper | Status |
| --- | --- |
| Substitution models: LM1-LM3, Remark 1, Lemma 1, the inclusions between JC69, F81, K81, F84, TN93, LM and GTR, the parameter counts | Proved |
| Weights and score: Fig. 1C, eq. S9 and S31, fig. S2, Eq. 1, the examples of Fig. 1B and 1C | Proved, with the F84 weights of eq. S9 and S31; those printed in Fig. 1D refuted (E1) |
| Proposition 2 (eq. S21-S48) | Proved, with the gaps of the weights, six and four times those of eq. S30 and S33 (E8, E9) |
| Proposition 1, Theorem 1 for CASTER-site and CASTER-pair | Proved, with independent, identically distributed genes (Remark 2; E3) |
| Several sites per gene; the summed pair weights under F81 and K81 | Proved |
| CASTER-pair's switching rule (supplement pp. S11-S12) | Refuted, with and without the grouping of sites (E6) |
| Consistency under the Hudson coalescent | Proved for CASTER-site and for CASTER-pair (pairs sharing their substitution process), by arguments of the formalization's own (E5) |
| Tripartition scoring (eq. S5-S10), Algorithms 1 and 2, Theorem 2 | Proved |
| Running time and memory | `O(n² k)` proved; the stack and the memory-saving variant refuted with the height order of Algorithm 1's line 17 and proved with the order by size (E4); the two-step bound proved under weighted ASTRAL's condition (6) and refuted without it (E7) |
| Fig. S1 | Proved; the caption's uniqueness of `-1/2` refuted on `1 ≤ r < 12` and proved over `r ≥ 1` (E10) |
| Simulations and empirical analyses | Not mathematical claims |

## Main results

The theorems marked ✓ are compared with their statements in the Challenge
([`palomar/Caster/Challenge.lean`](palomar/Caster/Challenge.lean)).

| Paper | Lean | Statement |
| --- | --- | --- |
| Lemma 1 ✓ | [`Caster.lemma1`](Caster/Models.lean#L284) | Lumping LM1 into purines and pyrimidines gives, for every branch length, a lumpable transition matrix with the two-state chain of eq. S3. |
| Proposition 2 ✓ | [`Caster.prop2_site`](Caster/Prop2.lean#L2104), [`Caster.prop2_pair`](Caster/Prop2.lean#L2125) | On a gene tree `ab\|cd`, the expected weight of `ab\|cd` exceeds those of `ac\|bd` and `ad\|bc`, which are equal, by `γ e^{-α(ℓa + ℓb + ℓc + ℓd)} (1 - e^{-β ℓx})`, under JC69, F84 and the LM models. |
| Eq. S30, S33 | [`Caster.prop2_jc69`](Caster/Prop2.lean#L921), [`Caster.prop2_f84`](Caster/Prop2.lean#L1330) | `γ = 3/4` for JC69 and `8 π_A π_C π_G π_T π_R π_Y` for F84. |
| Fig. 1D ✓ | [`Caster.printed_not_prop2`](Caster/Prop2.lean#L1418) | With the F84 weights as printed, an alternative topology has the larger expected weight on a gene tree. |
| Proposition 1 | [`Caster.prop1_site`](Caster/Consistency.lean#L1559), [`Caster.prop1_pair`](Caster/Consistency.lean#L1576) | On a four-species tree `ab\|cd`, for every gene, the expected weight of `ab\|cd` exceeds those of the alternatives, which are equal. |
| Theorem 1 ✓ | [`Caster.theorem1_site`](Caster/Consistency.lean#L2506), [`Caster.theorem1_pair`](Caster/Consistency.lean#L2518) | With independent, identically distributed genes, the probability that the species tree is the only binary tree of largest score tends to one. |
| Theorem 1, summed pair weights | [`Caster.theorem1_pair_sum`](Caster/Consistency.lean#L2642) | The weights `LM1 + LM2 + LM3` on every pair are consistent under F81 and K81. |
| Switching rule | [`Caster.nodrop_not_consistent`](Caster/Switching.lean#L234), [`Caster.grouped_not_consistent`](Caster/Switching.lean#L530) | Under JC69, with rates allowed by Remark 2, a wrong tree outscores the species tree with probability tending to one under CASTER-pair's switching of weights. |
| Theorem 2 | [`Caster.theorem2_site`](Caster/Search.lean#L651), [`Caster.theorem2_pair`](Caster/Search.lean#L683) | In every order of the species, the tree built by Algorithm 1, and the tree the search returns, is the species tree with probability tending to one. |
| Algorithms 1, 2 | [`Caster.greedy_placement`](Caster/Search.lean#L171), [`Caster.alg2_optimal`](Caster/Search.lean#L250) | Each placement step returns a placement of largest score; Algorithm 2 returns a tree of largest score among those built from the tripartitions of the greedy trees. |
| Running time | [`Caster.greedyCost_le`](Caster/Cost.lean#L783), [`Caster.wrHeld_not_log`](Caster/Cost.lean#L910), [`Caster.lowMemCost_not_nlogn`](Caster/Cost.lean#L986), [`Caster.sizeOrder_held_le`](Caster/Cost.lean#L1115) | Algorithm 1 takes `O(n² k)` operations; with the height order of line 17 the stack holds `Θ(√n)` matrices and the memory-saving variant takes `Θ(n^{3/2} k)` per placement; with the order by size, `O(log n)` and `O(nk log n)`. |
| Two-step search | [`Caster.dac_cost`](Caster/DAC.lean#L842), [`Caster.dac_cost_unconditional_false`](Caster/DAC.lean#L983) | Under condition (6), `O(n^{1.5+ε} k)` operations with high probability; without it, `Θ(n² k)` can occur. |
| Several sites per gene | [`Caster.theorem_multiSite`](Caster/MultiSite.lean#L789) | Consistency holds with a random number of sites per gene, independent of its gene tree. |
| Hudson coalescent | [`Caster.Hudson.caster_consistent_hudson`](Caster/Hudson/Consistency.lean#L61), [`Caster.Hudson.caster_pair_consistent_hudson_full`](Caster/Hudson/PairUnit/BridgeH3.lean#L1155), [`Caster.Hudson.hudson_equilibrium`](Caster/Hudson/Equilibrium.lean#L62) | Under the multispecies coalescent with recombination, two sites are within `C/R` of independence; CASTER-site is consistent over the sites of a genome, and CASTER-pair over its pairs, with any recombination inside a pair when its two sites share their substitution process. |
| Fig. S1 ✓ | [`Caster.figS1_unique_false`](Caster/FigS1.lean#L263), [`Caster.figS1_unique`](Caster/FigS1.lean#L299) | A weight other than `-1/2` gives both zone trees positive gaps for every `1 ≤ r < 12`; over all `r ≥ 1`, `-1/2` is the only one. |

## What the audit found

| | Finding |
| --- | --- |
| E1 | Fig. 1D and the table of p. S5 print two F84 weights exchanged against eq. S9 and the proof's eq. S31; with them Proposition 2 fails on a gene tree, without incomplete lineage sorting. The preprint prints the same exchange. |
| E6 | CASTER-pair's switching between the LM1 weights and their sum with LM2 and LM3, by the letters of whole columns, is not consistent under F81 and K81, with or without the grouping of sites. |
| E4 | Line 17 of Algorithm 1 orders the children by height; with that order the stack holds `Θ(√n)` matrices and the memory-saving variant does not reach `O(n² k log n)`. The bounds hold with the order by size, which the implementation uses. |
| E7 | The bound `O(n^{1.5+ε} k)` of the two-step search is weighted ASTRAL's, which needs its condition (6); without it the bound fails. |
| E10 | Fig. S1's caption calls `-1/2` the only weight with positive gaps for all `1 ≤ r < 12`; `-49/100` has them too. Over `r ≥ 1` the claim holds. |
| E8, E9 | Eq. S30 and S33 state the gaps of representative patterns: the gaps of the weights are six and four times larger. Proposition 2 stands. |
| E3 | Theorem 1's law of large numbers needs identically distributed genes, which Remark 2 provides; with fixed parameters for each gene it can fail. |
| E2, E5 | Theorem 1's proof uses the restriction of the coalescent and of the site law to four species without stating it; the sketch for the Hudson coalescent combines a growing number of bins without a rate, and its bins miss sites. |

The full list is in [REPORT.md](docs/Caster/REPORT.md), with the use of cited results and the
paper's place in the literature. Every formal proof follows the paper's argument except the one for
the Hudson coalescent, where the paper's sketch has a gap; the departure is in
[REPORT.md](docs/Caster/REPORT.md), Section 7.

## Trust

- `lake build` succeeds with no `sorry` outside the Challenge's statements, no `axiom` and no
  `native_decide`.
- [`scripts/Audit.lean`](scripts/Audit.lean) checks that every declaration of the library, with what it uses in the
  libraries it requires, depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound), and lists the results
  from prior work that each result uses.
- [`scripts/route_check.py`](scripts/route_check.py) checks that each proof uses the results that the paper's proof cites
  ([`docs/Caster/paper_routes.tsv`](docs/Caster/paper_routes.tsv), written from the text, since the paper has no TeX source), with
  the differences recorded in [`docs/Caster/route_differences.tsv`](docs/Caster/route_differences.tsv).
- Comparator accepts the Solution.
- AI agents reviewed the statements against the paper before the proofs, and an independent agent
  checked the findings of the audit against the paper. No person has reviewed the formalization
  yet.

## Dependencies

| Library | Provides |
| --- | --- |
| [Mathlib](https://github.com/leanprover-community/mathlib4) | The matrix exponential, probability, the strong law of large numbers |
| [lean4-phylogenetics](https://github.com/formal-phylogenetics/lean4-phylogenetics) | Trees as split families and hierarchies, quartet trees and quartet support, species trees; substitution models as continuous-time Markov chains and the law of a site pattern on a tree (pruning, marginalization, the pulley principle); the matrix exponential as a semigroup of transition matrices; the multispecies coalescent with coalescence times on any number of species |
| [lean4-phylo-species-tree](https://github.com/formal-phylogenetics/lean4-phylo-species-tree) | The hub's library of species tree estimation |
| [lean4-phylo-astral](https://github.com/formal-phylogenetics/lean4-phylo-astral) | The library of ASTRAL and the methods built on it: the placements of a species on a rooted tree, the weights restricted to a set of species |
| [lean4-wastral](https://github.com/formal-phylogenetics/lean4-wastral) | Weighted ASTRAL (Zhang, Mirarab 2022): the multispecies coalescent on four species and its marginalization to quartets, rate fields, the dynamic program over tripartitions, the two-step search and its running time |
| [lean4-astral](https://github.com/formal-phylogenetics/lean4-astral) | ASTRAL (Mirarab et al. 2014): the four-taxon theorem of the multispecies coalescent |
| [lean4-allman2011](https://github.com/formal-phylogenetics/lean4-allman2011), through lean4-astral and lean4-wastral | Allman, Degnan, Rhodes 2011: the four-taxon gene tree probabilities |
| [lean4-complexity](https://github.com/vltanh/lean4-complexity), through lean4-astral, on CSLib | The complexity theory of lean4-astral's NP-hardness result, which this repository does not use |

## Palomar

[`palomar/Caster/`](palomar/Caster) holds the submission: [`Challenge.lean`](palomar/Caster/Challenge.lean) (the statements, in Mathlib's
vocabulary, with the definitions copied from [`Caster/Defs.lean`](Caster/Defs.lean)), [`Solution.lean`](palomar/Caster/Solution.lean) (their
proofs, from the library, through [`Caster/Bridge.lean`](Caster/Bridge.lean), [`Caster/BridgeTrees.lean`](Caster/BridgeTrees.lean) and
[`Caster/BridgeData.lean`](Caster/BridgeData.lean)) and [`comparator.json`](palomar/Caster/comparator.json). To compare them:

```sh
lake env lake comparator --config=palomar/Caster/comparator.json
```

## Building

```sh
lake exe cache get
lake build
lake build Phylogenetics PhyloSpeciesTree PhyloAstral Allman2011 Astral Wastral Complexity
lake env lean scripts/Audit.lean
python3 scripts/route_check.py check docs/Caster/paper_routes.tsv --accept docs/Caster/route_differences.tsv
```

Lean and Mathlib `v4.37.0-rc1` ([`lean-toolchain`](lean-toolchain),
[`lake-manifest.json`](lake-manifest.json)). The audit reads every module of the required
libraries, which the third command builds.

## Layout

| Path | Holds |
| --- | --- |
| [`Caster/Models.lean`](Caster/Models.lean), [`Caster/Weights.lean`](Caster/Weights.lean), [`Caster/Examples.lean`](Caster/Examples.lean) | The LM models and Lemma 1, the weights and Eq. 1, the examples of Fig. 1 |
| [`Caster/Prop2.lean`](Caster/Prop2.lean) | Proposition 2 and eq. S22-S48 |
| [`Caster/Consistency.lean`](Caster/Consistency.lean), [`Caster/ConsistencyAux.lean`](Caster/ConsistencyAux.lean), [`Caster/Measurability.lean`](Caster/Measurability.lean), [`Caster/Model.lean`](Caster/Model.lean), [`Caster/MultiSite.lean`](Caster/MultiSite.lean) | Proposition 1, Theorem 1, the model in absolute time, several sites per gene |
| [`Caster/Linkage.lean`](Caster/Linkage.lean), [`Caster/Hudson/`](Caster/Hudson) | Consistency with linked sites; the multispecies coalescent with recombination, its one-site marginal, linkage equilibrium, and CASTER-site under it |
| [`Caster/Switching.lean`](Caster/Switching.lean), [`Caster/Switching/`](Caster/Switching) | The refutation of CASTER-pair's switching rule |
| [`Caster/Scoring.lean`](Caster/Scoring.lean), [`Caster/Search.lean`](Caster/Search.lean), [`Caster/SearchAux.lean`](Caster/SearchAux.lean) | Tripartition scoring, Algorithms 1 and 2, Theorem 2 |
| [`Caster/Cost.lean`](Caster/Cost.lean), [`Caster/DAC.lean`](Caster/DAC.lean) | The running time and memory of the search, and the two-step search |
| [`Caster/FigS1.lean`](Caster/FigS1.lean) | The weight of three-base sites under JC69 (fig. S1) |
| [`Caster/External/`](Caster/External) | The results the paper cites, proved ([README](Caster/External/README.md)) |
| [`Caster/Basic/`](Caster/Basic) | General mathematics: laws close in total variation ([README](Caster/Basic/README.md)) |
| [`Caster/Foundations/`](Caster/Foundations) | Deprecated modules, each importing the module of lean4-phylogenetics (`Phylogenetics/Models/`) that holds its declarations under the same names: the substitution models and the law of a site pattern on a tree |
| [`Caster/Defs.lean`](Caster/Defs.lean), [`Caster/Bridge.lean`](Caster/Bridge.lean), [`Caster/BridgeTrees.lean`](Caster/BridgeTrees.lean), [`Caster/BridgeData.lean`](Caster/BridgeData.lean) | The Challenge's definitions in Mathlib's vocabulary, and their agreement with the library's |
| [`palomar/Caster/`](palomar/Caster) | The Palomar submission |
| [`docs/Caster/`](docs/Caster) | The audit report, the credits, the routes of the paper's proofs |
| [`scripts/`](scripts) | The audit, the route check, the documentation checks |

## Related work and credits

- Lake's evolutionary parsimony (1987) gives the equality of the expected weights of the
  two alternatives in Proposition 2 for JC69 and for F84 with balanced frequencies; the paper does
  not cite it. SVDQuartets and METAL are earlier site-based and distance-based methods with
  guarantees; ASTRAL and weighted ASTRAL give CASTER its score and its search. No erratum of the
  paper was found. Its preprint claims guarantees under GTR, which the published paper does not,
  and prints the F84 weights of E1 exchanged in the same way. The paper's place in the literature,
  and what could come next: [REPORT.md](docs/Caster/REPORT.md), Sections 10 and 11.
- Some proofs are adapted from lean4-aster and lean4-wastral (Apache-2.0), with a notice in their
  docstrings.
- The author of the formalization is The-Anh Vu-Le. It was written with Claude Code, with Claude
  Opus 5.5, following the [formalize-math-paper](https://github.com/vltanh/formalize-math-paper)
  procedure; no person has reviewed the proofs yet. How it was made:
  [CREDITS.md](docs/Caster/CREDITS.md).

## License

Apache-2.0: [LICENSE](LICENSE).
