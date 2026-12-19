# Audit of the paper and the formalization

Paper: Chao Zhang, Rasmus Nielsen, Siavash Mirarab, *CASTER: Direct species tree inference from
whole-genome alignments*, Science 387(6737) (2025) eadk9688,
[doi:10.1126/science.adk9688](https://doi.org/10.1126/science.adk9688), with its Supplementary
Materials. Published online on 2025-01-23 (First Release); bioRxiv preprint
[doi:10.1101/2023.10.04.560884](https://doi.org/10.1101/2023.10.04.560884), posted 2023-10-06.
The paper has no TeX source: the audit was made against the First Release PDF and the
Supplementary Materials (the PDF headed "Science 387, eadk9688 (2025)"). Page numbers of the form
"p. 8" are those of the First Release's main text, and those of the form "p. S27" those of the
Supplementary Materials; equation, figure and result numbers are the paper's. The labels in
backticks are assigned in [`paper_routes.tsv`](paper_routes.tsv) and appear in the docstrings of
the Lean results: `main:` for the running text of the paper, `supp:` for that of the supplement,
`eq:Sn` for the supplement's equations, and `fig1b:`, `fig1c:` and `figS1:` for claims in figures
and captions.

Status of the formalization:

- Proved: the substitution models as continuous-time Markov chains (JC69, F81, F84, TN93, K81,
  GTR and LM1-LM3), Remark 1, Lemma 1 and its analogues for LM2 and LM3, the inclusions between
  the models and the count of their parameters; the weights of Fig. 1C, of eq. S9 and S31, and of
  fig. S2, Eq. 1 and the examples of Fig. 1B and 1C; Proposition 2 for JC69, F84 and the LM
  models, with eq. S22-S48; Proposition 1; Theorem 1 for CASTER-site and CASTER-pair, under the
  multispecies coalescent with coalescence times on any number of species and substitution rates
  that vary across genes, across the branches of the species tree and along each branch; the
  model in absolute time; several sites per gene; the summed pair weights under F81 and K81, and
  the failure of CASTER-pair's switching rule; tripartition scoring (eq. S5-S10); Algorithms 1 and
  2 and Theorem 2; the running time and the memory of the search; the claims of fig. S1. Section 9
  lists what is not a mathematical claim.
- The Hudson coalescent (main text p. 8, supplement pp. S5-S6): the multispecies coalescent with
  recombination is built on any species tree; the genealogy of each site has the law of a gene
  tree of the multispecies coalescent ([`Caster.Hudson.hudson_marginal`](../../Caster/Hudson/Marginal.lean#L190)); two sites with total
  recombination rate `R` between them are within `C/R` of independence, with `C` depending only on
  the species tree ([`Caster.Hudson.hudson_equilibrium`](../../Caster/Hudson/Equilibrium.lean#L62)); and CASTER-site is consistent
  ([`Caster.Hudson.caster_consistent_hudson`](../../Caster/Hudson/Consistency.lean#L61)). For CASTER-pair, whose two sites of a pair may
  recombine, premise 3 holds for a pair at every recombination rate when the two sites share their
  substitution process, and CASTER-pair is consistent too
  ([`Caster.Hudson.caster_pair_consistent_hudson_full`](../../Caster/Hudson/PairUnit/BridgeH3.lean#L1152); E5).
- The results that the paper's proofs cite are proved (Section 2): Kemeny and Snell's Theorem 6.3.2
  in [`Caster/External/KemenySnell1976/`](../../Caster/External/KemenySnell1976) by their argument;
  the four-taxon theorem of the multispecies coalescent from lean4-astral; the coalescent with
  coalescence times from lean4-phylogenetics; its marginalization to quartets, the dynamic program
  over tripartitions and the running time of weighted ASTRAL's two-step search from lean4-wastral.
  The formalization is not conditional.
- `lake build` succeeds with no `sorry` outside the Challenge's statements, no `axiom` and no
  `native_decide`. [`scripts/Audit.lean`](../../scripts/Audit.lean) checks that every declaration of
  the library, and every theorem that Comparator checks, depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext),
  [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound).
- The Challenge ([`palomar/Caster/Challenge.lean`](../../palomar/Caster/Challenge.lean)) states, in
  Mathlib's vocabulary, Theorem 1 for CASTER-site and CASTER-pair, Proposition 2 for single sites
  and for pairs, Lemma 1, the failure of Proposition 2 with the F84 weights printed in Fig. 1D,
  and the two statements on fig. S1's uniqueness claim; the Solution proves them from the library,
  and Comparator accepts it.
- Some statements of the paper are false as printed, and are formalized in corrected form beside
  a Lean refutation of the printed one: the F84 weights of Fig. 1D (E1), the bounds on the stack
  and the memory-saving variant of Algorithm 1 as its line 17 orders the children (E4), the
  consistency of CASTER-pair's switching rule (E6), the unconditional running time of the
  two-step search (E7) and the uniqueness claim of fig. S1 (E10). Theorem 1 is read with
  identically distributed genes, as Remark 2 provides (E3).
- The proofs follow the paper's, except the argument for the Hudson coalescent (Section 7).

## 1. Summary

| Kind | Findings |
| --- | --- |
| Errors | E1: Fig. 1D and the table of p. S5 print two F84 weights exchanged; with them Proposition 2 fails on a gene tree, without incomplete lineage sorting. E4: with the height order of line 17 of Algorithm 1, the stack holds `Θ(√n)` counter matrices and the memory-saving variant takes `Θ(n^{3/2} k)` operations per placement, not `O(k log n)` memory and `O(nk log n)` time. E6: CASTER-pair's switching between the LM1 weights and their sum with LM2 and LM3, by the letters of whole columns, is not consistent under F81 and K81. E7: the bound `O(n^{1.5+ε} k)` of the two-step search fails without weighted ASTRAL's condition (6). E8, E9: eq. S30 and S33 state the gaps of representative patterns, a sixth and a quarter of the gaps of the weights. E10: fig. S1's claim that `-1/2` is the only good weight for `1 ≤ r < 12` is false; it holds over `r ≥ 1` |
| Gaps | E2: the proof of Theorem 1 applies Proposition 1, on four species, to every quartet of the species tree without the two marginalizations that this needs. E3: its law of large numbers needs identically distributed genes. E5: the sketch for the Hudson coalescent combines a growing number of bins without a rate for each, and its bins miss sites |
| Missing hypotheses | E3: Theorem 1 under the model of p. S2 needs identically distributed parameters of the genes (Remark 2). E7: the two-step bound needs condition (6) |
| Redundant hypotheses | `κ ≥ 0` for the identity of Proposition 2 under F84; the uniform bound of Remark 2; the range of `r` in fig. S1's claims for `-1/2` (Section 5) |
| Use of cited results | Kemeny and Snell's Theorem 6.3.2, stated for chains in discrete time, is applied through the rates of a chain in continuous time, correctly; weighted ASTRAL's running time is applied without its condition (E7); the others are used correctly (Section 2) |
| Typos | E11 |

## 2. Results from prior work and how the paper uses them

### Proved in `External/`

| Result | Where the paper uses it | Source | Theorem in `External/` | Argument |
| --- | --- | --- | --- | --- |
| A finite Markov chain is lumpable with respect to a partition if and only if, for any two blocks, the probability of moving into the second is the same from every state of the first (`kemenysnell:thm6.3.2`) | Lemma 1 (p. S4; proof p. S26: "we conclude this CTMC lumpable into two states `R` and `Y` using Theorem 6.3.2"); the analogues for LM2, LM3 and "all strongly 2-lumpable models" (p. S4) | Kemeny, Snell, *Finite Markov Chains* (Van Nostrand 1960; Springer 1976), Theorem 6.3.2 (ref. 44, cited as "(43)", E11) | [`External.KemenySnell1976.theorem_6_3_2`](../../Caster/External/KemenySnell1976/Lumpability.lean#L139), with [`External.KemenySnell1976.IsLumpable`](../../Caster/External/KemenySnell1976/Lumpability.lean#L44) (Definition 6.3.1) and [`External.KemenySnell1976.lumped_eq_toBlock`](../../Caster/External/KemenySnell1976/Lumpability.lean#L160) | Kemeny and Snell's proof: sufficiency by induction on the length of the path, necessity by starting the chain at one state |
| Under the multispecies coalescent, every quartet tree of a binary species tree is strictly more probable, as the quartet tree of a gene tree, than either alternative (`astral:thm2:quartet`) | main text p. 2: "for any four species (a quartet), the most likely gene tree is the species tree under the multi-species coalescent (MSC)" (refs. 35-38) | Allman, Degnan, Rhodes 2011 (ref. 38) | [`External.Astral.quartet_prob_lt`](../../Caster/External/Astral/Quartet.lean#L26) | lean4-astral's [`Astral.quartet_prob_lt`](https://github.com/formal-phylogenetics/lean4-astral/blob/318df7cf88593066f667bf8f1f00092baa461201/Astral/Approach/Coalescent.lean#L288): Degnan's four-taxon probabilities with Lemma 5 of Allman, Degnan, Rhodes 2011 |

The paper uses only the statements of these results. The four-taxon theorem gives context: the
proofs of Proposition 1 and Theorem 1 do not use it, and it enters the formalization only in
[`Caster.main_msc_quartet`](../../Caster/Consistency.lean#L1544).

### Used from the formalizations that this repository requires

These are results of lean4-wastral, the formalization of weighted ASTRAL (Zhang, Mirarab 2022,
the paper's ref. 54), and of the libraries it builds on: lean4-phylogenetics holds the
multispecies coalescent with coalescence times, and lean4-phylo-astral the placements of a species
on a rooted tree. The library uses them directly.

| Result | Where the paper uses it | Source | In the formalizations required | In this formalization |
| --- | --- | --- | --- | --- |
| The multispecies coalescent with coalescence times on any number of species, built from independent sources (for each population and each number `m` of lineages, an exponential clock of rate `C(m, 2)` and a uniform pair), with the lengths in substitution units of a rate field | Models and notations (p. S2): the gene trees "are generated independently at random from the true species tree S under the multi-species coalescent (MSC) process (86)" | Degnan, Rosenberg 2009 (ref. 86); Kingman's coalescent in each population | [`Phylogenetics.mscGeneTree`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/MSC/Times/Defs.lean#L304), [`Phylogenetics.mscSourcesLaw`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/MSC/Times/Defs.lean#L81), [`Wastral.MSCRateField`](https://github.com/formal-phylogenetics/lean4-wastral/blob/bf764bfe380c513e14a6f19ede50a3a1b4129a08/Wastral/Length/MSCTimes/Variable.lean#L51), [`Wastral.mscSuGeneTree`](https://github.com/formal-phylogenetics/lean4-wastral/blob/bf764bfe380c513e14a6f19ede50a3a1b4129a08/Wastral/Length/MSCTimes/Variable.lean#L66) | the model of Theorem 1 and of its Challenge statement |
| The restriction of that coalescent to four species is the coalescent on the induced quartet species tree | the proof of Theorem 1, premise 3 (E2), without statement | the consistency of Kingman's coalescent under sampling, population by population | [`Wastral.marginal_quartet`](https://github.com/formal-phylogenetics/lean4-wastral/blob/bf764bfe380c513e14a6f19ede50a3a1b4129a08/Wastral/Length/MSCTimes/Marginal.lean#L50) | premise 3 on `n` species ([`Caster.premise3_site`](../../Caster/Consistency.lean#L2434), [`Caster.premise3_pair`](../../Caster/Consistency.lean#L2449)) |
| The four-species trees in their two rooted shapes, and the measure-preserving involutions of the sources that exchange two species in the choices of the coalescing pairs | Proposition 1: the coalescent histories with the same times and different topologies (pp. S29-S33) | lean4-wastral's symmetries of the coalescent with times | [`Wastral.QuartetSpeciesTree`](https://github.com/formal-phylogenetics/lean4-wastral/blob/bf764bfe380c513e14a6f19ede50a3a1b4129a08/Wastral/Length/Coalescent.lean#L647), [`Wastral.catSwapBC`](https://github.com/formal-phylogenetics/lean4-wastral/blob/bf764bfe380c513e14a6f19ede50a3a1b4129a08/Wastral/Length/Proposition3/SymCaterpillar.lean#L38), [`Wastral.balSwapBC`](https://github.com/formal-phylogenetics/lean4-wastral/blob/bf764bfe380c513e14a6f19ede50a3a1b4129a08/Wastral/Length/Proposition3/SymBalanced.lean#L25), [`Wastral.catSwapAB`](https://github.com/formal-phylogenetics/lean4-wastral/blob/bf764bfe380c513e14a6f19ede50a3a1b4129a08/Wastral/Length/Proposition3/SymAlternatives.lean#L23), [`Wastral.balSwapAB`](https://github.com/formal-phylogenetics/lean4-wastral/blob/bf764bfe380c513e14a6f19ede50a3a1b4129a08/Wastral/Length/Proposition3/SymAlternatives.lean#L49) | Proposition 1 ([`Caster.prop1_site`](../../Caster/Consistency.lean#L1554), [`Caster.prop1_pair`](../../Caster/Consistency.lean#L1571)) |
| The dynamic program over tripartitions, whose search space for the table of a placement is the set of placements, and whose value is twice the score | Algorithm 1, line 9, and Algorithm 2; "an algorithmic trick inspired by (weighted) ASTRAL (48, 50)" (p. S9) | Zhang, Mirarab 2022, Theorem 3 | [`Wastral.optimalTreeDP`](https://github.com/formal-phylogenetics/lean4-wastral/blob/bf764bfe380c513e14a6f19ede50a3a1b4129a08/Wastral/Algorithm/DP.lean#L92), [`Wastral.IsDPTraceback`](https://github.com/formal-phylogenetics/lean4-wastral/blob/bf764bfe380c513e14a6f19ede50a3a1b4129a08/Wastral/Algorithm/DP.lean#L83), [`Wastral.mem_placements_of_isTableTree`](https://github.com/formal-phylogenetics/lean4-wastral/blob/bf764bfe380c513e14a6f19ede50a3a1b4129a08/Wastral/Algorithm/Place.lean#L1243), [`Wastral.isTableTree_of_mem_placements`](https://github.com/formal-phylogenetics/lean4-wastral/blob/bf764bfe380c513e14a6f19ede50a3a1b4129a08/Wastral/Algorithm/Place.lean#L1266), [`Wastral.IsTableTree.value_eq`](https://github.com/formal-phylogenetics/lean4-wastral/blob/bf764bfe380c513e14a6f19ede50a3a1b4129a08/Wastral/Algorithm/DP.lean#L463) | [`Caster.greedy_placement`](../../Caster/Search.lean#L171), [`Caster.alg2_optimal`](../../Caster/Search.lean#L250) |
| The placement of a species that agrees with a tree | the proof of Theorem 2 (p. S40) | Zhang, Mirarab 2022, proof of Theorem 4 | [`Wastral.exists_place_agrees`](https://github.com/formal-phylogenetics/lean4-wastral/blob/bf764bfe380c513e14a6f19ede50a3a1b4129a08/Wastral/Algorithm/NaivePlacement.lean#L643), on the placements [`PhyloAstral.place`](https://github.com/formal-phylogenetics/lean4-phylo-astral/blob/9f4fce8967142ce568d8c8abc0f677708145a2fe/PhyloAstral/Placement.lean#L60) | [`Caster.theorem2_site`](../../Caster/Search.lean#L650), [`Caster.theorem2_pair`](../../Caster/Search.lean#L682) |
| The running time of the two-step search under condition (6), and the size of the clusters it forms | p. S11: "using weighted ASTRAL's divide-and-conquer (i.e., two-step) approach" | Zhang, Mirarab 2022, Theorem 5 and Proposition 8 | [`Wastral.twoStepPlacement_cost`](https://github.com/formal-phylogenetics/lean4-wastral/blob/bf764bfe380c513e14a6f19ede50a3a1b4129a08/Wastral/Algorithm/DAC.lean#L3507), [`Wastral.subsampleProb_exists_pathSpecies_le_exp`](https://github.com/formal-phylogenetics/lean4-wastral/blob/bf764bfe380c513e14a6f19ede50a3a1b4129a08/Wastral/Algorithm/DAC.lean#L3356), [`Wastral.subsampleProb_card_ge_le`](https://github.com/formal-phylogenetics/lean4-wastral/blob/bf764bfe380c513e14a6f19ede50a3a1b4129a08/Wastral/Algorithm/DAC.lean#L3278) | [`Caster.dac_cost`](../../Caster/DAC.lean#L842), which follows the proof of Theorem 5 with CASTER's placements (E7) |

Some proofs are adapted, with a notice in their docstrings, from other formalizations of the
collection (Apache-2.0): the closed forms of the F84 and JC69 transition probabilities and the
computation of expected weights from lean4-aster's restatement of CASTER's expected weights
(`Aster/External/Zhang2025`), the structure of the law of large numbers for quartet scores from
lean4-aster's framework, the bridge between the Challenge's coalescent and the library's from
lean4-wastral's, the two-step search from lean4-wastral's, and the forests of Kingman's coalescent
and their measurability, in [`Caster/Hudson/`](../../Caster/Hudson), from lean4-wastral's coalescent with coalescence
times.

### Assumed

None.

### Models defined from the cited sources

The substitution models are the rate matrices of their sources (JC69, ref. 40; F84, ref. 24; GTR,
ref. 42; TN93, F81 and K81, standard), in the module [`Phylogenetics.Models.Substitution`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Models/Substitution.lean) of
lean4-phylogenetics. Hudson's
coalescent with recombination (Hudson 1983, ref. 46, cited as "(45)" in the supplement) is
defined on a species tree in [`Caster/Hudson/Model.lean`](../../Caster/Hudson/Model.lean), from
independent sources, as Section 6 describes.

### Standard facts used without citation

| Fact | Where | In the formalization |
| --- | --- | --- |
| The strong law of large numbers | proof of Theorem 1: "by the law of large numbers" (eq. S15, p. S27) | `ProbabilityTheory.strong_law_ae_real`, in [`Caster.consistent_of_quartetGaps`](../../Caster/ConsistencyAux.lean#L182), with lean4-astral's passage from "almost surely for all large `k`" to a limit of probabilities ([`Astral.tendsto_measure_of_ae_eventually`](https://github.com/formal-phylogenetics/lean4-astral/blob/318df7cf88593066f667bf8f1f00092baa461201/Astral/Approach/Theorem2.lean#L119)) |
| The pattern law on a tree (eq. S24) and Felsenstein's pruning recursion | Proposition 2 | [`Phylogenetics.quartetPatternProb`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Models/SiteLaw.lean#L49), [`Phylogenetics.treePatternProb`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Models/SiteLaw.lean#L68) |
| Summing out the leaves outside a set gives the pattern law on the induced tree, with the lengths of the merged edges added | proof of Theorem 1, premise 3 (E2) | [`Phylogenetics.treePatternProb_marginal`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Models/SiteLaw.lean#L156) |
| The pulley principle: under a reversible model the pattern law on four leaves depends only on the unrooted tree | Proposition 2 ("irrespective of the species tree topology"), Proposition 1 | [`Phylogenetics.treePatternProb_quartet`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Models/SiteLaw.lean#L555) |
| A rate `μ(t) Q` along a branch gives the transition matrix `exp ((∫ μ) • Q)`; the closed forms of eq. S22, S34 and S36 solve the forward equation | Models and notations, Proposition 2 | [`Phylogenetics.transition_of_rate`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Models/Substitution.lean#L115), [`Caster.transition_eq`](../../Caster/Model.lean#L78), [`Matrix.exp_smul_eq_of_hasDerivAt`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/ForMathlib/Analysis/MatrixExponential.lean#L79) |
| A binary tree is determined by its quartet trees, so that `ΔQ` is not empty for `S* ≠ S` | eq. S14 | [`Phylogenetics.subset_of_forall_displays`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Tree/Splits.lean#L1074), in [`Caster.consistent_of_quartetGaps`](../../Caster/ConsistencyAux.lean#L182) |

### Does the paper use each cited result correctly?

| Cited result | Where | Verdict |
| --- | --- | --- |
| Kemeny, Snell, Theorem 6.3.2 | Lemma 1; p. S4 | Applied loosely but correctly. The theorem concerns chains in discrete time; the paper checks its condition on the rates of LM1 (`q_AY = q_GY`, `q_CR = q_TR`), which carries over to the transition matrix `exp (t Q)` of every branch length `t`, a chain to which the theorem applies ([`Caster.lumpable_of_strongly`](../../Caster/Models.lean#L239)). It is cited under the number of Burke and Rosenblatt (E11) |
| The four-taxon theorem (refs. 35-38) | main text p. 2 | Correct; it motivates the method and is not used in the proofs |
| Weighted ASTRAL's dynamic program and tripartition scoring (ref. 54, cited as "(48, 50)", E11) | eq. S7, Algorithms 1 and 2 | Correct ([`Caster.greedy_placement`](../../Caster/Search.lean#L171), [`Caster.alg2_optimal`](../../Caster/Search.lean#L250)) |
| Weighted ASTRAL's two-step approach and its running time (ref. 54) | p. S11 | The bound is applied without its condition (6) and without "with arbitrarily high probability" (E7) |
| The multispecies coalescent (ref. 86) | Models and notations, Theorem 1 | Correct; its restriction to four species is used without statement (E2) |
| Hudson's coalescent with recombination (ref. 46) | main text p. 8, p. S5 | The model; the consistency claimed under it rests on a sketch with a gap (E5) |

The citations of Burke and Rosenblatt (ref. 43, main text p. 2, for the lumpable models), of the
substitution models (refs. 24, 40, 42), of Felsenstein 1978 (ref. 41) and Siddall 1998 (ref. 77)
for the zones of fig. S1, of Yu 2023 (ref. 45) for sample splitting, of SVDQuartets and METAL
(refs. 25, 29), and of the simulators and data sets give context or describe software, and are
not used in proofs.

## 3. Errors and gaps in the paper

### E1. The F84 weights of Fig. 1D and of the table of p. S5

Theorem 1 names "the associated site pattern weights defined in Fig. 1, C and D, and fig. S2A",
and the supplement says: "Weights for JC69 and F84 models are defined in Fig. 1CD and weights for
LM models are defined in Fig. S2A, and they are all summarized in the table below" (p. S4). Fig. 1D
and that table (p. S5) give the columns `AG|CC` and `AG|TT` (`R₁R₂|Y₁Y₁`) the weight
`-2 π_A π_G (π_C² + π_T²)`, and the columns `AA|CT` and `GG|CT` (`R₁R₁|Y₁Y₂`) the weight
`-2 (π_A² + π_G²) π_C π_T`. The supplement's counting formula (eq. S9, p. S10) and the
representative table of the proof of Proposition 2 (p. S37, eq. S31, introduced by "according to
Fig. 1D") use the product form `φ_R(x_a, x_b) φ_Y(x_c, x_d) + φ_Y(x_a, x_b) φ_R(x_c, x_d)`, where
`φ_R(x, y)` is `2 π_A π_G` for two equal purines, `-(π_A² + π_G²)` for two distinct purines and `0`
otherwise, and `φ_Y` the same for pyrimidines. It gives these two kinds of columns each other's
weights ([`Caster.f84Printed_ne`](../../Caster/Weights.lean#L123), [`Caster.f84Weight_eq_phi`](../../Caster/Weights.lean#L95)). The two tables agree exactly when
`π_A π_G / π_R² = π_C π_T / π_Y²`: in particular for equal frequencies within the classes, and for
strand-symmetric frequencies (`π_A = π_T`, `π_C = π_G`).

With the printed weights Proposition 2 fails on a gene tree, without incomplete lineage sorting.
Take `(π_A, π_C, π_G, π_T) = (2/5, 1/5, 1/10, 3/10)`, `κ = 0` (F81), and a gene tree `ab|cd` with
`e^{-λℓ} = 19/20` on the pendant edges of `a` and `b`, `3/5` on those of `c` and `d`, and `99/100`
on the internal edge. The printed weights give `ab|cd` the expected weight `-44627/2500000000`,
below the common value `-9957/1250000000` of `ac|bd` and `ad|bc`; the product form gives
`9747/625000000`, `0` and `0` ([`Caster.printed_not_prop2`](../../Caster/Prop2.lean#L1416), in the Challenge as
[`CasterChallenge.printed_not_prop2`](../../palomar/Caster/Challenge.lean#L705)). With `e^{-λℓ} = 19/20, 3/5, 19/20, 3/5` on `a, b, c, d` and
`99/100` on the internal edge, the printed weights also give the two alternatives different
expected weights, by `4851/200000000`, so the equality in eq. S21 fails as well (computed for
this audit). The proof of Theorem 1 then does not apply; for a species tree with little
incomplete lineage sorting whose gene trees concentrate near this gene tree, Theorem 1 itself
fails with the printed weights (an argument by continuity, not formalized).

The proof computes with the product form, and with it Proposition 2 and Theorem 1 hold
([`Caster.prop2_f84`](../../Caster/Prop2.lean#L1328), [`Caster.theorem1_site`](../../Caster/Consistency.lean#L2501)): the figure and the table misstate the weights. The
formalization uses the weights of eq. S9 and S31 ([`Caster.f84Weight`](../../Caster/Weights.lean#L69)). The same exchange is in
the Fig. 1D of the 2023 preprint; ASTER's implementation uses the product form. No correction was
found (Section 10).

### E2. Theorem 1 on `n` species: premise 3 from Proposition 1 (proof of Theorem 1, p. S27)

The proof of Theorem 1 needs premise 3: "For all `T ∈ T(S)` and `i`, `E[w_i(ab|cd)] > E[w_i(ac|bd)]
= E[w_i(ad|bc)]`, where `T = ab|cd`", and says: "The third premise is formally stated in
Proposition 1". Proposition 1 concerns "the true species tree S of four leaves" (p. S27). On `n`
species two facts carry it to each quartet:

- the gene tree restricted to the four species is a gene tree of the multispecies coalescent with
  coalescence times on the quartet species tree that `S` induces, with the induced rates
  (lean4-wastral's [`Wastral.marginal_quartet`](https://github.com/formal-phylogenetics/lean4-wastral/blob/bf764bfe380c513e14a6f19ede50a3a1b4129a08/Wastral/Length/MSCTimes/Marginal.lean#L50));
- the pattern of a site at the four species has the law on the induced tree, whose edges carry
  the sums of the lengths of the edges they merge ([`Phylogenetics.treePatternProb_marginal`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Models/SiteLaw.lean#L156), by
  stationarity), and this law depends only on the unrooted tree
  ([`Phylogenetics.treePatternProb_quartet`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Models/SiteLaw.lean#L555), by reversibility).

Neither is stated in the paper. Both hold, and premise 3 follows as the paper says
([`Caster.premise3_site`](../../Caster/Consistency.lean#L2434), [`Caster.premise3_pair`](../../Caster/Consistency.lean#L2449)). Theorem 1 stands.

### E3. Theorem 1: the law of large numbers needs identically distributed genes (pp. S2, S26-S27)

The model fixes the parameters of each gene: "`𝚷 = (Π_1, …, Π_k)` represents the list of
equilibrium frequencies for all `k` genes, and `Q = (Q_1, …, Q_k)` represents the list of
substitution rate matrices", with a rate `μ_e^i` for each gene (p. S2). The proof of Theorem 1
concludes from premises 1-3 (independence, bounded weights, a positive expected gap for every gene)
that "as `k → +∞`, `P(W(S) - W(S*) > 0) = 1` (S15) by the law of large numbers" (p. S27). For
independent bounded variables that are not identically distributed, positive means are not
enough: they may tend to zero. For instance, let the rates of gene `i` be those of a fixed rate
field scaled by `c_i > 0` with `∑ c_i < ∞`; they are positive and uniformly bounded. The
probability that gene `i` has no substitution is at least `e^{-c_i K}` for a constant `K`, so with
probability at least `e^{-K ∑ c_i} > 0` no gene has a substitution, every column is constant, every
weight is `0`, and the species tree is not the only maximum of the score (an argument on paper, not
formalized).

Remark 2 supplies the condition: "equilibrium frequencies, transition rates, and mutation rates for
each gene are independently sampled from a uniformly bounded distribution". Read with one
distribution for all genes, it makes the genes independent and identically distributed, and the
strong law of large numbers applies to the per-gene differences of eq. S14. Read with a
distribution for each gene, uniformly bounded, the example above satisfies it, and it is not
enough. The formalization states Theorem 1 with independent, identically distributed genes, their
parameters drawn from a law `ν` that satisfies the other conditions of Remark 2
([`Caster.IsRateLaw`](../../Caster/Consistency.lean#L1592), [`Caster.IsSiteSchemeLaw`](../../Caster/Consistency.lean#L1601), [`Caster.IsPairSchemeLaw`](../../Caster/Consistency.lean#L1608)), and with this reading
Theorem 1 holds ([`Caster.theorem1_site`](../../Caster/Consistency.lean#L2501), [`Caster.theorem1_pair`](../../Caster/Consistency.lean#L2513)). A uniform positive lower bound
on the expected gaps of the genes would serve as well. Eq. S15 also writes a limit of
probabilities as an equality.

### E4. The stack and the memory-saving variant of Algorithm 1 (main text p. 8; pp. S7, S10-S11)

Line 17 of Algorithm 1 (p. S7) takes "`(u, v)` ← the children of `w` with higher and lower subtree
height", visits `u` first and keeps `Σ_u` while it visits `v`. The supplement says: "It requires
memory allocation for storing the matrix `Σ_u` in each layer of the recursion, which can lead to a
stack of size `O(k log n)`. To reduce the memory consumption, we avoid saving `Σ_u` and `Σ_v` onto
the stack; instead, we swap the order of lines 18 and 19, and recompute `Σ_v` by simply
re-counting site patterns. Thus, we reduce the memory to `O(k)` at the cost of slightly increasing
the time complexity to `O(n² k log n)`" (pp. S10-S11); the main text repeats the last bound (p. 8).

With the height order the bounds fail. On the trees `stackTree m`, with `m² + m + 1` leaves, each
node's higher child is a caterpillar and its lower child the next tree of the family, so the
recursion holds `m` matrices at once: `Θ(√n)` matrices, `Θ(k √n)` memory, and no bound
`C (log₂ n + 1)` holds ([`Caster.wrHeld_not_log`](../../Caster/Cost.lean#L910)); at most `√(2n)` matrices are ever held
([`Caster.wrHeld_le_sqrt`](../../Caster/Cost.lean#L976)). On the same trees the memory-saving variant recounts at least `m³ k / 3`
patterns, of order `n^{3/2} k`, for one placement, against the `O(nk log n)` that the bound
`O(n² k log n)` needs ([`Caster.lowMemCost_not_nlogn`](../../Caster/Cost.lean#L986)); it never exceeds `O(n^{3/2} k)`
([`Caster.lowMemCost_le`](../../Caster/Cost.lean#L1086)). A run whose backbones have this shape for a linear number of placements,
a worst case over the orders of insertion, then takes `Θ(n^{5/2} k)` operations (not formalized).

With the children ordered by their numbers of leaves, the stack holds at most `log₂ n + 1`
matrices and the variant takes at most `12 nk + nk log₂ n` operations per placement
([`Caster.sizeOrder_held_le`](../../Caster/Cost.lean#L1115)): the stated bounds. Line 8 of the same algorithm starts the recursion
at "the heavy child of the root", ASTER's implementation orders the children by their numbers of
leaves (its source, read on 2026-12-06), and weighted ASTRAL's placement uses "the smaller-child
trick", by size: "height" in line 17 is a slip for size. The bound `O(n² k)` of Algorithm 1 holds
in either order ([`Caster.greedyCost_le`](../../Caster/Cost.lean#L783)).

### E5. The Hudson coalescent: the bins (main text p. 8; pp. S5-S6)

The main text says: "While the model assumes independence of sites (pairs) per gene, we use all
sites of the alignment in practice. This is justified since CASTER can be shown statistically
consistent under the Hudson coalescent model" (p. 8). The supplement sketches the proof: "We can
divide `k` sites into `⌊√k⌋` bins in a round-robin manner; i.e., `j`-th bin includes `i⌊√k⌋ + j`-th
sites (`0 < i ≤ ⌊√k⌋`). As `k → +∞`, sites in each bin are at linkage equilibrium (when
`⌊√k⌋ → +∞`) and therefore follow our assumed model. Thus, maximizing Eq. S4 with respect to sites
in any bin creates a statistically consistent estimator of the true species tree topology
(`k/⌊√k⌋ → +∞`). It follows that maximizing Eq. S4 with respect to sites in all bins is also
statistically consistent" (pp. S5-S6). The sketch has three gaps:

- the number of bins grows with `k`, so concluding for their sum from the consistency of each bin
  needs a failure probability `o(1/√k)` for each bin (for a union bound), or another argument;
  consistency on one bin gives no rate;
- with `m = ⌊√k⌋`, the indices `i m + j` for `0 < i ≤ m` and `1 ≤ j ≤ m` are the sites `m + 1` to
  `m² + m`: they run past `k` when `k < m² + m`, and the sites `1` to `m` are in no bin;
- the sites of a bin, `m` apart, are only asymptotically independent: they "follow our assumed
  model" only in the limit, while consistency on a bin needs the model for every `k`.

The claim also needs recombination between distant sites to grow with their distance; with no
recombination all sites share one genealogy.

For CASTER-site the claim holds, by another argument (Section 7). The formalization builds the
multispecies coalescent with recombination on a species tree (Section 6); proves that the genealogy
of each site has the law of a gene tree of the multispecies coalescent
([`Caster.Hudson.hudson_marginal`](../../Caster/Hudson/Marginal.lean#L190)); proves linkage equilibrium: two sites with total
recombination rate `R` between them are within `C/R` of independence on every measurable set, with
`C = |X| + n(2|X|² + 4|X|⁴)` for a species tree on `|X|` species with `n` clusters, whatever the
number of sites, the lengths of the branches and the rates outside the two sites
([`Caster.Hudson.hudson_equilibrium`](../../Caster/Hudson/Equilibrium.lean#L62)); proves that bounded weights with premise 3 under the law of one site, on sites at linkage equilibrium, give a consistent score, by a
second-moment argument ([`Caster.consistent_of_linked_weights`](../../Caster/Linkage.lean#L371)); and concludes for CASTER-site with
recombination rates between adjacent sites bounded below ([`Caster.Hudson.caster_consistent_hudson`](../../Caster/Hudson/Consistency.lean#L61)).

The claim covers pairs ("independence of sites (pairs) per gene"), and CASTER-pair pairs sites
"less than 20bp apart" (p. 8). Under recombination the two sites of a pair need not share a
genealogy, while Theorem 1's model for pairs, and Proposition 2 for pairs, evolve both sites on
one gene tree: premise 3 for a pair unit under the coalescent with recombination is a statement of
its own, which the paper does not consider. It holds. For each quartet tree of the species tree
and each alternative, the expected LM pair weight of a pair of sites with any recombination rate
`R` between them, sharing their substitution process, favours the quartet tree by a margin that
does not depend on `R` ([`Caster.Hudson.premise3_pairLaw`](../../Caster/Hudson/PairUnit/BridgeH3.lean#L1106)). The proof runs on the chain of the four
relevant pieces of ancestral material on the quartet: whether a pair has merged is a two-state
chain of its own whatever `R`; below the top of the internal branch the pair of the quartet tree
stays apart with the least probability; and every configuration of an alternative is worth at most
a lone pair. Hudson's model, read through those four pieces, follows that chain
([`Caster.Hudson.hudson_laplace`](../../Caster/Hudson/PairUnitHudson.lean#L57), by Feynman-Kac identities in each population), and the result
extends from rates constant on segments to any rate field by approximation. With the linkage
equilibrium of two pairs ([`Caster.Hudson.hudson_equilibrium_pairs`](../../Caster/Hudson/PairsEquilibrium.lean#L46), a constant depending on the
species tree's branch lengths) and the reduction for units of different laws
([`Caster.consistent_of_linked_family`](../../Caster/Linkage.lean#L305)), CASTER-pair is consistent along a genome of pairs, with
any recombination inside the pairs and rates between pairs bounded below
([`Caster.Hudson.caster_pair_consistent_hudson_full`](../../Caster/Hudson/PairUnit/BridgeH3.lean#L1152)). The shared substitution process is needed
(Section 6).

### E6. CASTER-pair's switching rule (main text p. 8; pp. S11-S12)

The main text says: "CASTER-pair uses the weights for LM1 model for site pairs with high rates;
for site pairs with fewer than four unique nucleotide letters (indicating low mutation rates), it
sums the weights from LM1, LM2 and LM3 to better utilize the limited signal" (p. 8). The supplement:
"For large-scale alignments (`n ≥ 20`), we first divide sites into four groups: those that have 1,
2, 3, or 4 unique nucleotide letters. In each group, we pair neighboring sites" (p. S11); "For site
pairs with fewer than four unique nucleotide letters (indicating low mutation rates), we sum the
weights from LM1, LM2 and LM3. This reduces the statistical guarantees proved so far to a
4-parameter model F81 and a 3-parameter model K81", and "With additional counters, CASTER-pair is
still statistically consistent under simpler models such as F81 and K81" (p. S12).

The number of letters is that of the whole column, over all `n` species. So the weight of a quartet
tree reads the letters of the other species, the weights are not of the form of fig. S2, and
Proposition 2 does not apply to them. The claim is false, with or without the grouping, in
Theorem 1's model with one pair of sites per gene:

- **Without grouping** (`n < 20`): a pair of columns gets the LM1 weights when both columns have
  four letters, and the summed weights otherwise ([`Caster.nodropWeight`](../../Caster/Switching/Rules.lean#L45)). On the species tree
  `((((a,b),d),c),e)`, every branch of one coalescent unit, under JC69 (a case of both F81 and K81),
  with rates of `1000` substitutions per coalescent unit on the pendant branches of `b`, `c` and `e`
  and `10⁻⁶/(1 + h²)` at the height `h` elsewhere (positive, bounded and varying across the
  branches, as Remark 2 allows), the rival tree `((((a,d),b),c),e)` has a larger score than the
  species tree with probability tending to one ([`Caster.nodrop_not_consistent`](../../Caster/Switching.lean#L234),
  [`Caster.exists_nodrop_not_consistent`](../../Caster/Switching.lean#L267)). On one gene tree of topology `ab|cd` on `a, b, c, d`, the
  expected switching weight of `ad|bc` exceeds that of `ab|cd` ([`Caster.nodrop_tree_gap_neg`](../../Caster/Switching.lean#L293)): the
  structure of Proposition 2 fails for these weights.
- **With grouping** (`n ≥ 20`): a pair counts only when its two columns have the same number of
  letters, with the LM1 weights when that number is four and the summed weights otherwise
  ([`Caster.groupedWeight`](../../Caster/Switching/Rules.lean#L55)). On four species `((a,b),(c,d))`, with rates `1000` on the pendant
  branches of `c` and `d` and `10⁻⁶/(1 + h²)` elsewhere, the rival `((a,c),(b,d))` wins with
  probability tending to one ([`Caster.grouped_not_consistent`](../../Caster/Switching.lean#L530)); on one gene tree,
  [`Caster.grouped_tree_gap_neg`](../../Caster/Switching.lean#L348). The paper groups only for `n ≥ 20`: at four species this refutes
  the rule, not the claim. Replacing each species by a clade of nearly identical species carries
  the failure to more species numerically: on the four-leaf gene tree of the paragraph below with
  each species doubled at distance `10⁻³`, the grouped rule gives the species tree an expected score
  below its rival's by `0.904` over the 16 quartets on which they differ. The case of twenty
  species follows by continuity (not formalized).

The proofs: along the lineages of `a` and `d` (of `a` and `b` for the grouped rule) the rates are
small, and on the pendant branches of the other species they are large, so on every gene tree the
JC69 law of a site is within `10⁻⁴` in total variation of a degenerate law, under which the letters
of `a` and `d` agree and the other letters are independent and uniform
([`Caster.treePatternProb_close`](../../Caster/Switching/TreeLaw.lean#L710)). Under the degenerate law the summed weights give the three quartet
trees of each quartet the same expected weight (Proposition 2), while the switching weights give
`ad|bc` and `ad|be` each `1/256` more than `ab|cd` and `ab|de`, the quartet trees on which the two
trees differ ([`Caster.degExpect_nodrop`](../../Caster/Switching/Degenerate.lean#L205)), and the grouped weights give `ac|bd` `3/64` more than
`ab|cd` ([`Caster.degExpect_grouped`](../../Caster/Switching/Degenerate.lean#L227)), exact finite sums. So the expected difference of the scores
of the rival and of the species tree is positive on every gene tree, and the strong law of large
numbers concludes ([`Caster.switch_tendsto`](../../Caster/Switching/Core.lean#L104)).

The failure does not need extreme rates. On the JC69 gene tree `ab|cd` with `e^{-4ℓ/3} = 9/10` on
the pendant edges of `a` and `b` and on the internal edge, and `1/4` on those of `c` and `d`, the
grouped rule gives `E[w(ab|cd)] - E[w(ac|bd)] = -933431619/16384000000 ≈ -0.0570`, against
`4617/320000 ≈ 0.0144` for the summed weights. On the species tree `(((a,b):2, c):2, d)` with the
node of `a` and `b` at age `0.1` coalescent units, JC69 and a strict clock of `0.3` substitutions
per coalescent unit, the expected gap per gene of the grouped rule (one pair per gene, counted when
its columns have the same number of letters) is about `-0.0118`, against `+0.0128` for the summed
weights. On one five-leaf gene tree in Felsenstein's zone, the rule without grouping gives
`E[w(ab|cd)] - E[w(ad|bc)] ≈ -0.00324`. These values are computations for this audit, not in Lean.

The statement that holds is that of the summed weights `LM1 + LM2 + LM3` on every pair, consistent
under F81 and K81 ([`Caster.theorem1_pair_sum`](../../Caster/Consistency.lean#L2637)), beside the LM1 weights alone under LM1
([`Caster.theorem1_pair`](../../Caster/Consistency.lean#L2513)). ASTER's current implementation decides the weights by another rule, not
examined here.

### E7. The running time of the two-step search (pp. S10-S11)

"Because this time complexity can be problematic for large `n`, we further reduce the running time
for `n ≥ 200`, using weighted ASTRAL's divide-and-conquer (i.e., two-step) approach. … By making
subsets limited to size `O(√n)` in expectation, we guarantee that this approach terminates in
`O(n^{1.5+ε} k)` time" (p. S11). Weighted ASTRAL's bound is conditional: "Theorem 5. When the
inequality condition in Theorem 4 is satisfied, then the time complexity of the DAC algorithm is
`O(n^{1.5+ε} k H)` with arbitrarily high probability" (Zhang, Mirarab 2022). Its condition (6)
makes every placement agree with one tree, so that the clusters are sets of species hanging from
paths of that tree.

Without the condition the bound fails. With one column in which every species has the base `A`
and the JC69 weights, every weight is `0` and every placement is a tie; a run that places each
species above the root of the current tree puts all the species outside the subsample on one edge
of the guide tree, and grows one copy with all of them, at a cost of at least `n(n - 1)/4` when the
subsample has at most `n/2` species, which happens with probability tending to one
([`Caster.dac_cost_unconditional_false`](../../Caster/DAC.lean#L983)). Under condition (6) for the summed quartet weights, for all
`ε, δ > 0`, every run costs at most `C n^{1.5+ε} (k + 1)` with probability at least `1 - δ` over the
subsample ([`Caster.dac_cost`](../../Caster/DAC.lean#L842)), by the proof of weighted ASTRAL's Theorem 5 with CASTER's
placements. Condition (6) for the species tree is the event on which the proof of Theorem 1
concludes, so under the model of Theorem 1 the bound applies with probability tending to one as
the alignment grows (not stated in Lean). How ASTER breaks ties was not examined.

### E8. Eq. S30, the JC69 gap (p. S36)

After eq. S27 the proof says "it is sufficient to prove Eq. S21 correct under the JC69 model with
the following patterns and weights", lists representative patterns (eq. S28-S29), and states:
"`E[w_i(ab|cd) - w_i(ac|bd) | G_i] = (1/8) e^{-4/3 (l_a + l_b + l_c + l_d)} (1 - e^{-4/3 l_x})`"
(eq. S30). That is the gap of the representative patterns, written with the notation of the
weights. Each representative stands for six terms of the weights of Fig. 1C, and their gap is
`(3/4) e^{-4/3 (l_a + l_b + l_c + l_d)} (1 - e^{-4/3 l_x})`, six times eq. S30 ([`Caster.eq_S30`](../../Caster/Prop2.lean#L867),
[`Caster.prop2_jc69`](../../Caster/Prop2.lean#L919)). Proposition 2 asserts only some `α, β, γ > 0`, so it stands, with `γ = 3/4`
for JC69; the constant matters to any use of the gap, such as a bound on the number of sites.

### E9. Eq. S33, the F84 gap (p. S37)

"By symmetry, it is also sufficient to prove Eq. S21 correct under the F84 model with the following
patterns and weights (allowing double counting), where `χ = a` and `ψ = c`", and eq. S33 gives
`2 π_A π_C π_G π_T π_R π_Y e^{-λ(1+κ)(l_a + l_b + l_c + l_d)} (1 - e^{-λ l_x})`. That is the gap of
the representative weights. The weights of eq. S9 and S31 are the sum of four pieces, one for each
`χ ∈ {a, g}` and `ψ ∈ {c, t}`; relabelling the bases and the frequencies together maps each piece
to the representative one without changing eq. S33, so their gap is
`8 π_A π_C π_G π_T π_R π_Y e^{-λ(1+κ)(l_a + l_b + l_c + l_d)} (1 - e^{-λ l_x})`, four times eq. S33
([`Caster.eq_S33`](../../Caster/Prop2.lean#L1135), [`Caster.prop2_f84`](../../Caster/Prop2.lean#L1328)). Proposition 2 stands, as in E8.

### E10. The caption of fig. S1 (p. S41)

Fig. S1 compares, under JC69, the expected gaps `Felsenstein(x, r)` and `Farris(x, r)` between the
true quartet tree and an incorrect one, when the patterns `XX|YZ` and `YZ|XX` get the weight `x`;
"`1 ≤ r < 12` controls branch length ratios" (panel A). The caption ends: "Dashed line: `-1/2` is
the only weight `x` that leads to positive gap scores for both Felsenstein and Farris trees across
all `r` values." On `1 ≤ r < 12` this is false: the weights with positive gaps on both trees for
every such `r` form an interval, about `[-0.5159, -0.4784]`, and `x = -49/100` is one of them
([`Caster.figS1_unique_false`](../../Caster/FigS1.lean#L258), in the Challenge; its Felsenstein gap stays positive up to
`r ≈ 14.22`). Over all `r ≥ 1` the claim holds ([`Caster.figS1_unique`](../../Caster/FigS1.lean#L294), in the Challenge): as `r`
grows the two gaps tend to `-(3/16)(2x + 1)E³` and `(3/16)(2x + 1)E²`, `E = e^{-2/15}`, of opposite
signs unless `x = -1/2`. The main text's conclusion, "leaving us with `-1/2` as a viable weight"
(p. 8), stands: `-1/2` gives both trees a positive gap for every `r` ([`Caster.figS1_half`](../../Caster/FigS1.lean#L251)). Panel
B is plotted from `r = 0`, outside the range of panel A.

### E11. Typos

- Eq. S16 (p. S27): "`E[w_i(ab|cd)] > E[w_i(ac|bd)] = E[w_i(ac|bd)]`"; the last term is
  `E[w_i(ad|bc)]`, as in premise 3 on the same page.
- Eq. S31 and S32 (p. S37): in the third line of eq. S31 the mirrored term is printed
  `P(c+t, c+t, ψ, ψ)` where `P(c+t, c+t, χ, χ)` is meant, and in eq. S32 `P(c+t, ψ, c+t, ψ)` where
  `P(c+t, χ, c+t, χ)` is meant. Read literally, the two lines break Proposition 2. Also
  "short-hard" for "shorthand" (p. S37).
- The supplement's citations of the entries 44 to 76 of the reference list are one below their
  numbers: "(43)" for Kemeny and Snell (44; pp. S4, S26), "(45)" for Hudson (46; pp. S5, S13),
  "(75)" for Vera-Ruiz et al. (76; p. S4), and "(57)", "(68)", "(70)", "(72)", "(73)", "(74)" for
  58, 69, 71, 73, 74, 75. "(weighted) ASTRAL (48, 50)" (p. S9) should be (34, 54): 49 and 51 are
  RAxML-NG and BPP. The citations (4), (8) and those of the supplement's own references (79)-(86)
  are right.
- p. S12: "MK1 model" and "MK2 and MK3" for LM1, LM2 and LM3; the paragraph on pairing within the
  groups is printed twice (pp. S11-S12).
- "CATER-pair" (p. S2) and "CATER scores" (main text p. 9) for CASTER; "their perspective" for
  "their respective" (p. S31).

## 4. Missing hypotheses

| Where | Missing hypothesis | Counterexample without it | In the formalization |
| --- | --- | --- | --- |
| Theorem 1, under the model of p. S2 (E3) | the parameters of the genes are identically distributed (Remark 2 read with one distribution), or the expected gaps of the genes are bounded below | rates scaled by `c_i` with `∑ c_i < ∞`: with positive probability no gene has a substitution and every tree ties (on paper) | the genes are independent and identically distributed in [`Caster.theorem1_site`](../../Caster/Consistency.lean#L2501) and [`Caster.theorem1_pair`](../../Caster/Consistency.lean#L2513) |
| The running time of the two-step search (E7) | condition (6) of weighted ASTRAL's Theorem 5 | one constant column: every placement ties, and a run costs `Θ(n² k)` | hypothesis [`Wastral.Condition6`](https://github.com/formal-phylogenetics/lean4-wastral/blob/bf764bfe380c513e14a6f19ede50a3a1b4129a08/Wastral/Score/Condition6.lean#L29) of [`Caster.dac_cost`](../../Caster/DAC.lean#L842); [`Caster.dac_cost_unconditional_false`](../../Caster/DAC.lean#L983) |

## 5. Redundant hypotheses

| Result | Hypothesis that is not needed | Lean |
| --- | --- | --- |
| Proposition 2 under F84, and eq. S33 | `κ ≥ 0`: the identity holds for every real `κ`; `κ ≥ 0` keeps the denominator of eq. S35 positive, so that `λ > 0` and the constants `α = λ(1 + κ)` and `β = λ` of eq. S17 are positive | [`Caster.prop2_f84`](../../Caster/Prop2.lean#L1328) and [`Caster.eq_S33`](../../Caster/Prop2.lean#L1135) take any `κ`; [`Caster.prop2_site`](../../Caster/Prop2.lean#L2103), [`Caster.eq_S35`](../../Caster/Prop2.lean#L1391) and the Challenge keep `0 ≤ κ` |
| Theorem 1, Remark 2 (1) | "uniformly bounded": the weights are bounded by `2` for every positive frequency vector (premise 2, [`Caster.weights_bounded`](../../Caster/Prop2.lean#L2161)), and the lengths in substitution units need only locally integrable rates | [`Caster.IsRateLaw`](../../Caster/Consistency.lean#L1592) asks for positive, measurable, locally integrable rates, with no bound |
| Fig. S1 (`figS1:equal`, `figS1:half`) | `1 ≤ r < 12`: `Felsenstein(-1/2, r) = Farris(-1/2, r) > 0` for every real `r` | [`Caster.figS1_equal`](../../Caster/FigS1.lean#L245), [`Caster.figS1_half`](../../Caster/FigS1.lean#L251) take any `r` |
| Eq. S8-S10 | that `P₁, P₂, P₃` form a tripartition: the closed forms hold for any three sets of species | [`Caster.eq_S8`](../../Caster/Scoring.lean#L359), [`Caster.eq_S9`](../../Caster/Scoring.lean#L395), [`Caster.eq_S10`](../../Caster/Scoring.lean#L496) |

The facts that the proofs use without citation are proved in their general form: the pattern law
summed over the leaves outside a set is the law on the induced tree for any lengths of the edges
([`Phylogenetics.treePatternProb_marginal`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Models/SiteLaw.lean#L156)), and the pulley principle needs only a matrix reversible
for `π`, neither a rate matrix nor a stationary `π` ([`Phylogenetics.treePatternProb_quartet`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Models/SiteLaw.lean#L555)).

## 6. How the formalization reads the paper

- **The species tree** is a binary `Phylogenetics.SpeciesTree X` with its branch lengths in
  coalescent units (CU). The paper's population sizes `N_e(t)` and rates `μ_e^i(t)` in absolute time
  enter only through the CU lengths `∫ 1/N_e` and the lengths in substitution units (SU) `∫ μ_e^i`;
  [`Caster/Model.lean`](../../Caster/Model.lean) proves that the two descriptions agree
  ([`Caster.su_length_eq`](../../Caster/Model.lean#L49), [`Caster.transition_eq`](../../Caster/Model.lean#L78), [`Caster.pair_survival`](../../Caster/Model.lean#L88)).
- **Gene trees** are drawn from lean4-phylogenetics' multispecies coalescent with coalescence
  times (Section 2). The rates of a gene form a rate field `ρ` ([`Wastral.MSCRateField`](https://github.com/formal-phylogenetics/lean4-wastral/blob/bf764bfe380c513e14a6f19ede50a3a1b4129a08/Wastral/Length/MSCTimes/Variable.lean#L51): substitutions per
  coalescent unit on the branch above each species node, at each height), and the SU length of an
  edge of the gene tree is the integral of `ρ` along its lineage.
- **Sites and pairs.** A site evolves on the gene tree from the gene's equilibrium frequencies
  with its rate matrix ([`Caster.sitePatternProb`](../../Caster/Consistency.lean#L97), eq. S24); for CASTER-pair, two sites evolve
  independently on the same gene tree, with one substitution process ("the two sites mutate
  independently but under an identical model (i.e., the same evolutionary history, equilibrium
  frequencies, and substitution rate matrix)", p. 2; "the same substitution rate matrix
  `μ_e(t) Q_i`", p. S2). That hypothesis is needed for premise 3, already on one genealogy: with
  independent rate multipliers for the two sites, on the JC69 gene tree `ab|cd` with pendant
  lengths `0, 3/4, 0, 3/4` and internal edge `3/40` and multipliers of law `Exp(1)`,
  `E[w(ab|cd)] - E[w(ac|bd)] = -59/2728`, against `+1/96` with one multiplier for the pair; under the
  rate law of table S1 with `γ = 1`, a balanced species tree with an internal path of `0.002` and
  pendants `0.02, 2, 0.02, 2` substitutions gives about `-6.8 · 10⁻⁴`, against `+6.7 · 10⁻⁴` with a
  multiplier shared by the pair, a tree beyond those of the simulations (table S2) (computations for
  this audit, checked independently). Rates may vary across sites for CASTER-site, and across pairs
  only for CASTER-pair.
- **The data and Remark 2.** Gene `i` brings its sources of the coalescent, its parameters (the
  frequencies, the rate matrix and the weights, which depend on the frequencies, and the rate
  field) and its pattern; the genes are independent and identically distributed, their parameters
  drawn from a law `ν` (E3). The rates are positive, measurable and locally integrable; each scheme
  is a CASTER scheme: JC69 with Fig. 1C, F84 with positive frequencies, `κ ≥ 0` and eq. S31, or
  LM1, LM2 or LM3 with fig. S2.
- **"Statistically consistent estimator"** is read as: the probability that the unrooted species
  tree is the only binary tree of largest score tends to one as the number of genes grows. Ties
  count as failures.
- **The F84 weights** are those of eq. S9 and S31 ([`Caster.f84Weight`](../../Caster/Weights.lean#L69)); the printed table is
  [`Caster.f84PrintedWeight`](../../Caster/Weights.lean#L109) (E1).
- **Proposition 1** is stated on lean4-wastral's four-species trees, the caterpillar
  `(((a,b),c),d)` and the balanced tree `((a,b),(c,d))`, the two cases of the proof up to
  relabelling, with a positive internal branch.
- **Proposition 2** is stated for any real lengths `ℓ_a, …, ℓ_x` and with the constants of each
  model: `(α, β, γ) = (4/3, 4/3, 3/4)` for JC69, `(λ(1 + κ), λ, 8 π_A π_C π_G π_T π_R π_Y)` for F84,
  and `(λ, 2λ, 8 π_R² π_Y²)` for LM1, `λ` the rate of the chain of Lemma 1.
- **Lemma 1** reads "lumping a CTMC ... creates a 2-state CTMC" as: for every branch length `t`
  the transition matrix `exp (t Q)` is lumpable in Kemeny and Snell's sense, its lumped matrix is
  `exp (t Q*)`, and `Π*` is stationary for `Q*`.
- **"Seven-parameter"** is read as the injectivity of the map from `(π_A, π_C, π_G, α, β, γ, δ)`
  to the rate matrix, with the overall rate removing one parameter ([`Caster.lm1_params`](../../Caster/Models.lean#L381),
  [`Caster.lm23_params`](../../Caster/Models.lean#L467)).
- **"With deep coalescence, the expected scores of all three topologies are the same"** (p. 8) holds
  for the expectations over the event of deep coalescence, not for each coalescent history: the
  histories cancel in pairs ([`Caster.deep_coalescence_site`](../../Caster/Consistency.lean#L1498), [`Caster.deep_coalescence_pair`](../../Caster/Consistency.lean#L1521)).
- **"Sites with exactly two distinct nucleotide bases for a quartet clearly support one of the
  topologies"** (p. 2) holds for the patterns `XX|YY`; the patterns with three copies of one base
  and one of another get the weight `0` for every topology ([`Caster.jcWeight_informative`](../../Caster/Weights.lean#L192)).
- **Algorithms 1 and 2** are relations over every rule for breaking ties ([`Caster.IsGreedyRun`](../../Caster/Search.lean#L98),
  [`Caster.IsCasterOutput`](../../Caster/Search.lean#L124), with lean4-wastral's [`Wastral.IsDPTraceback`](https://github.com/formal-phylogenetics/lean4-wastral/blob/bf764bfe380c513e14a6f19ede50a3a1b4129a08/Wastral/Algorithm/DP.lean#L83)); Algorithm 2 is rooted at
  a leaf, as its line 2 says. **Theorem 2** reads "the result of the greedy search" as every tree
  that Algorithm 1 can build in each order of a finite family, and every tree that the search
  returns from them: each is the species tree with probability tending to one
  ([`Caster.theorem2_site`](../../Caster/Search.lean#L650), [`Caster.theorem2_pair`](../../Caster/Search.lean#L682)). "With a finite number of sites, different
  orders can produce different suboptimal topologies" is an explicit alignment of four columns on
  five species ([`Caster.order_matters`](../../Caster/Search.lean#L484)).
- **The running times** count operations: one unit per site for each operation on the `k × 4`
  counter matrices and for each evaluation of eq. S8-S10, and one unit per table entry of the
  dynamic program; the stack is counted in matrices. `Θ(n⁴)` for the naive evaluation of Eq. 1 is
  `C(n, 4) k` weight evaluations, between `(n - 3)⁴ k / 24` and `n⁴ k / 24` for `n ≥ 3`.
- **The two-step search** follows CASTER's description (p. S11): one subsample, keeping each
  species with probability `1/√n` as line 4 of weighted ASTRAL's Algorithm S3 does, one guide tree
  built by Algorithm 1, and clusters grown on copies of it, merged at no cost. Weighted ASTRAL's
  Algorithm S3 makes several rounds and ends with a dynamic program; the formalization follows
  CASTER's text.
- **Several sites per gene** (p. S5): the number of sites of a gene is drawn independently of its
  gene tree and parameters ("not adversarially designed"), with a finite mean, and some gene has a
  site ([`Caster.theorem_multiSite`](../../Caster/MultiSite.lean#L726)).
- **The Hudson coalescent** is the multispecies coalescent with recombination on `k` sites, with
  one lineage sampled per species: in each population every pair of lineages coalesces at rate
  one, and a lineage recombines at each breakpoint inside the span of its ancestral material at
  that breakpoint's rate, following ancestral material only (Hudson 1983); the populations of the
  species tree are joined at its nodes. It is built from independent exponential and uniform
  sources for each population ([`Caster.Hudson.hudsonLaw`](../../Caster/Hudson/Model.lean#L302)). The data of a genome give each site its
  genealogy and its parameters, drawn independently and identically and independent of the
  genealogies (a single set of parameters for the whole genome is the case of a Dirac law), and the
  recombination rates between adjacent sites are bounded below by some `r₀ > 0`. The claim is
  formalized for CASTER-site, each site a unit of the score.
- **CASTER-pair's switching rule** has two readings, both formalized as weights of a pair of columns
  of all `n` species: without grouping ([`Caster.nodropWeight`](../../Caster/Switching/Rules.lean#L45), the rule for `n < 20`) and with
  grouping ([`Caster.groupedWeight`](../../Caster/Switching/Rules.lean#L55), the rule for `n ≥ 20`, where a pair counts only when its two
  columns have the same number of letters).
- **Fig. S1.** The paper reads its claims off plots; the formalization derives them from a closed
  form of the JC69 gap with the weight `x` ([`Caster.figS1_gap`](../../Caster/FigS1.lean#L79)). "As we decrease the
  three-nucleotide vote from 0 toward `-1/2` we start to favor the right topology for Felsenstein's
  zone while retaining positive scores for Farris'" (p. 8) is read as: for `x ∈ [-1/2, 0]` the
  Farris tree keeps a positive gap, and a weight that recovers the Felsenstein tree keeps recovering
  it down to `-1/2` ([`Caster.figS1_toward_half`](../../Caster/FigS1.lean#L215)); Felsenstein's gap is not monotone in `x` at
  `r = 1`. The same theorem gives "letting three-nucleotide sites favor combining taxa with a shared
  letter ... would make this worse": a weight `x > 0` recovers the Felsenstein tree only where
  `x = 0` does.

The statements that had to change:

- the F84 weights are those of eq. S9 and S31, not those of Fig. 1D (E1);
- Theorem 1 is stated with independent, identically distributed genes (E3);
- the bounds of the stack and of the memory-saving variant are refuted with the height order of
  line 17, and proved with the order by size (E4);
- CASTER-pair's switching rule is refuted, and the summed weights are proved consistent (E6);
- the two-step bound is proved under condition (6), and refuted without it (E7);
- the uniqueness of `-1/2` in fig. S1 is refuted on `1 ≤ r < 12`, and proved over `r ≥ 1` (E10).

## 7. Departures from the paper's proofs

| Result | The paper's argument | The formalization's | Why it is necessary | E-item |
| --- | --- | --- | --- | --- |
| Consistency under the Hudson coalescent ([`Caster.consistent_of_linked_weights`](../../Caster/Linkage.lean#L371), [`Caster.Hudson.caster_consistent_hudson`](../../Caster/Hudson/Consistency.lean#L61)) | round-robin bins of `⌊√k⌋` sites, at linkage equilibrium within a bin; consistency on each bin, then on all bins (pp. S5-S6) | for each quartet tree `q` of the species tree and each alternative `r`, the difference `X_j` of their weights at site `j` is bounded (premise 2) with a positive mean (premise 3), and the covariance of `X_i` and `X_j` is at most a constant times `δ(\|i - j\|)` (linkage equilibrium); the variance of `∑ X_j` is `o(k²)` (Cesàro's lemma), so `∑ X_j > 0` with probability tending to one (Chebyshev's inequality), and the finitely many pairs `(q, r)` give the unique maximum | the paper's step has a gap that cannot be repaired along its lines: combining a growing number of bins needs a rate for each bin, which consistency on one bin does not give; the bins miss sites; the sites of a bin are independent only in the limit | E5 |

The other proofs follow the paper's. Where the paper leaves a step out, the formal proof supplies
it along the paper's route:

- Theorem 1: premise 3 on `n` species through the two marginalizations (E2), and the law of large
  numbers for identically distributed genes (E3), then eq. S14-S15: on the event that every quartet
  tree of the species tree outweighs its alternatives, the species tree is the unique maximum.
- Proposition 1: the pulley principle and Proposition 2 make the excesses of the expected weights
  functions of the cherry lengths of the three quartet trees ([`Caster.cons_givenTree_gaps`](../../Caster/Consistency.lean#L484)). The
  paper's sets of coalescent histories "with the same coalescent times ... but different unrooted
  topologies" (cases a-e, pp. S30-S33) are the orbits of measure-preserving involutions of the
  sources that exchange `b` and `c` in the choices of the coalescing pairs, and exchange the cherry
  lengths of `ab|cd` and `ac|bd`; exchanging `a` and `b` gives the equality of the alternatives.
- Proposition 2 follows the supplement: JC69 by the symmetry of eq. S27 and the representative
  patterns of eq. S28-S30; F84 by the four pieces of eq. S31, each mapped to the representative of
  eq. S33 by relabelling the bases and the frequencies; LM1 through the lumped chain of Lemma 1 and
  the independence of the two sites (eq. S36-S46); eq. S48 through the coupled chain of eq. S47; LM2
  and LM3 by relabelling. The computations that the paper leaves to Mathematica ("It can be
  mechanically verified") or omits ("We omit the proof for F84 model") are carried out. The proofs
  differ from the supplement only in the factors of E8 and E9.
- Theorem 2: the paper's induction, with Theorem 1 on the species of every step, which holds on
  all of them at once with probability tending to one.
- Several sites per gene (p. S5, a sketch): the expected weight of a gene is the mean number of its
  sites times that of one site, and the strong law of large numbers applies to the integrable, not
  bounded, weights of the genes.

These claims have no proof in the paper, and the formalization proves them by arguments of its own:

- the claims of fig. S1, from the closed form of the gap;
- the running times and the memory of the search, from the cost model;
- the two-step bound under condition (6), by the proof of weighted ASTRAL's Theorem 5;
- the inclusions between the models and their parameter counts, from the rate matrices, and the
  analogues of Lemma 1 for LM2 and LM3, by a general statement for strongly 2-lumpable models
  ([`Caster.lumpable_of_strongly`](../../Caster/Models.lean#L239));
- the law of one site under the coalescent with recombination, by comparing the first steps of the
  forest of the site and of Kingman's coalescent against the total rate of the process, population
  by population ([`Caster.Hudson.hudson_marginal`](../../Caster/Hudson/Marginal.lean#L190));
- linkage equilibrium, which the sketch takes for granted: in each population, the forests of the
  two sites differ from two independent Kingman coalescents only through coalescences of two
  lineages that both carry both sites, a potential `(2|X| ℓ + 2|X|³ (mᵢ + mⱼ))/R` bounds the
  accumulated difference (`ℓ` the lineages carrying both sites, `mᵢ`, `mⱼ` the trees of the two
  sites), and the bounds of the populations add up over the species tree
  ([`Caster.Hudson.hudson_equilibrium`](../../Caster/Hudson/Equilibrium.lean#L62)).
- CASTER-pair under recombination, of which the paper says nothing beyond the claim: premise 3 for
  a pair of sites at any recombination rate between them, on the chain of the relevant ancestral
  material of a quartet, linked to Hudson's model by Feynman-Kac identities in each population and
  extended to any rate field by approximation; the linkage equilibrium of two pairs; and the
  reduction for units of different laws (Section 3, E5).

[`Caster.prop2_jc69_of_lumpings`](../../Caster/Prop2.lean#L1077) proves the JC69 gap by another argument, outside the chain of
Theorem 1 (Section 11).

The route check records, with their reasons, the uses of results that the paper's proofs take for
granted ([`route_differences.tsv`](route_differences.tsv)): Lemma 1 as an instance of the statement
for strongly 2-lumpable models; the models' reversibility, through their inclusion in GTR and TN93,
for the pulley principle in Propositions 1 and 2, premise 3, Theorems 1 and 2 and the Hudson claim;
the product form of the F84 weights (eq. S9) for their symmetry and their bound; the bound on the
weights for the integrability in Proposition 1; the optimality of Algorithm 2 for the tree that the
search returns, in Theorem 2; `λ` of eq. S35 as the definition of the F84 matrix; and the departure
above.

## 8. What each result depends on

Every result below depends only on the axioms [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound), and so
does every declaration of the library; [`scripts/Audit.lean`](../../scripts/Audit.lean) checks both
and prints this table.

<!-- generated: lake env lean scripts/Audit.lean -->
| Result | Lean | Results from prior work used |
| --- | --- | --- |
| eq:1 | [`Caster.eq1`](../../Caster/Weights.lean#L382) | none |
| eq:1, unique | [`Phylogenetics.IsBinaryTree.existsUnique_displays`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Tree/Splits.lean#L922) | none |
| main:jc69-informative | [`Caster.jcWeight_informative`](../../Caster/Weights.lean#L192) | none |
| main:f84-signs | [`Caster.f84Weight_signs`](../../Caster/Weights.lean#L205) | none |
| fig1c:example | [`Caster.fig1c`](../../Caster/Examples.lean#L37) | none |
| fig1b:example | [`Caster.fig1b`](../../Caster/Examples.lean#L188) | none |
| fig1b:ae-cd | [`Caster.fig1b_caption`](../../Caster/Examples.lean#L237) | none |
| rem1 | [`Caster.remark1`](../../Caster/Models.lean#L192) | none |
| main:lm1-tn93 | [`Caster.isLM1_of_isTN93`](../../Caster/Models.lean#L511) | none |
| main:lm1-tn93, strict | [`Caster.exists_isLM1_not_isTN93`](../../Caster/Models.lean#L519) | none |
| main:lm1-tn93, F84 | [`Caster.isTN93_of_isF84`](../../Caster/Models.lean#L562) | none |
| main:lm-seven | [`Caster.lm23_params`](../../Caster/Models.lean#L467) | none |
| main:lm-seven, GTR 1 | [`Caster.isGTR_of_isLM1`](../../Caster/Models.lean#L494) | none |
| main:lm-seven, GTR 2 | [`Caster.isGTR_of_isLM2`](../../Caster/Models.lean#L500) | none |
| main:f81-k81, F81 | [`Caster.isLMi_of_isF81`](../../Caster/Models.lean#L583) | none |
| main:f81-k81, K81 | [`Caster.isLMi_of_isK81`](../../Caster/Models.lean#L604) | none |
| lem1 | [`Caster.lemma1`](../../Caster/Models.lean#L284) | [`External.KemenySnell1976.theorem_6_3_2`](../../Caster/External/KemenySnell1976/Lumpability.lean#L139) |
| supp:lm23-lumpable | [`Caster.lm23_lumpable`](../../Caster/Models.lean#L317) | [`External.KemenySnell1976.theorem_6_3_2`](../../Caster/External/KemenySnell1976/Lumpability.lean#L139) |
| supp:lm23-lumpable, strong | [`Caster.lumpable_of_strongly`](../../Caster/Models.lean#L239) | [`External.KemenySnell1976.theorem_6_3_2`](../../Caster/External/KemenySnell1976/Lumpability.lean#L139) |
| supp:lm1-params | [`Caster.lm1_params`](../../Caster/Models.lean#L381) | none |
| main:msc-quartet | [`Caster.main_msc_quartet`](../../Caster/Consistency.lean#L1544) | [`External.Astral.quartet_prob_lt`](../../Caster/External/Astral/Quartet.lean#L26) |
| main:no-ils-same, site | [`Caster.deep_coalescence_site`](../../Caster/Consistency.lean#L1498) | none |
| main:no-ils-same, pair | [`Caster.deep_coalescence_pair`](../../Caster/Consistency.lean#L1521) | [`External.KemenySnell1976.theorem_6_3_2`](../../Caster/External/KemenySnell1976/Lumpability.lean#L139) |
| eq:S22 | [`Caster.eq_S22`](../../Caster/Prop2.lean#L613) | none |
| eq:S30 | [`Caster.eq_S30`](../../Caster/Prop2.lean#L867) | none |
| eq:S35 | [`Caster.eq_S35`](../../Caster/Prop2.lean#L1391) | none |
| eq:S33 | [`Caster.eq_S33`](../../Caster/Prop2.lean#L1135) | none |
| eq:S44 | [`Caster.eq_S44`](../../Caster/Prop2.lean#L1850) | [`External.KemenySnell1976.theorem_6_3_2`](../../Caster/External/KemenySnell1976/Lumpability.lean#L139) |
| eq:S45 | [`Caster.eq_S45`](../../Caster/Prop2.lean#L1860) | [`External.KemenySnell1976.theorem_6_3_2`](../../Caster/External/KemenySnell1976/Lumpability.lean#L139) |
| eq:S47 | [`Caster.lumpedPair_eq_coupled`](../../Caster/Prop2.lean#L1948) | [`External.KemenySnell1976.theorem_6_3_2`](../../Caster/External/KemenySnell1976/Lumpability.lean#L139) |
| eq:S48 | [`Caster.prop2_lm1_coupled`](../../Caster/Prop2.lean#L1985) | [`External.KemenySnell1976.theorem_6_3_2`](../../Caster/External/KemenySnell1976/Lumpability.lean#L139) |
| prop2, JC69 | [`Caster.prop2_jc69`](../../Caster/Prop2.lean#L919) | none |
| prop2, F84 | [`Caster.prop2_f84`](../../Caster/Prop2.lean#L1328) | none |
| prop2, LM1 | [`Caster.prop2_lm1`](../../Caster/Prop2.lean#L1875) | [`External.KemenySnell1976.theorem_6_3_2`](../../Caster/External/KemenySnell1976/Lumpability.lean#L139) |
| prop2, LM2 | [`Caster.prop2_lm2`](../../Caster/Prop2.lean#L2061) | [`External.KemenySnell1976.theorem_6_3_2`](../../Caster/External/KemenySnell1976/Lumpability.lean#L139) |
| prop2, LM3 | [`Caster.prop2_lm3`](../../Caster/Prop2.lean#L2081) | [`External.KemenySnell1976.theorem_6_3_2`](../../Caster/External/KemenySnell1976/Lumpability.lean#L139) |
| prop2, site | [`Caster.prop2_site`](../../Caster/Prop2.lean#L2103) | none |
| prop2, pair | [`Caster.prop2_pair`](../../Caster/Prop2.lean#L2124) | [`External.KemenySnell1976.theorem_6_3_2`](../../Caster/External/KemenySnell1976/Lumpability.lean#L139) |
| prop1, site | [`Caster.prop1_site`](../../Caster/Consistency.lean#L1554) | none |
| prop1, pair | [`Caster.prop1_pair`](../../Caster/Consistency.lean#L1571) | [`External.KemenySnell1976.theorem_6_3_2`](../../Caster/External/KemenySnell1976/Lumpability.lean#L139) |
| thm1:premises | [`Caster.weights_bounded`](../../Caster/Prop2.lean#L2161) | none |
| thm1:premises, site | [`Caster.premise3_site`](../../Caster/Consistency.lean#L2434) | none |
| thm1:premises, pair | [`Caster.premise3_pair`](../../Caster/Consistency.lean#L2449) | [`External.KemenySnell1976.theorem_6_3_2`](../../Caster/External/KemenySnell1976/Lumpability.lean#L139) |
| thm1, on a species set | [`Caster.consistent_of_quartetGaps`](../../Caster/ConsistencyAux.lean#L182) | none |
| thm1, site | [`Caster.theorem1_site`](../../Caster/Consistency.lean#L2501) | none |
| thm1, pair | [`Caster.theorem1_pair`](../../Caster/Consistency.lean#L2513) | [`External.KemenySnell1976.theorem_6_3_2`](../../Caster/External/KemenySnell1976/Lumpability.lean#L139) |
| main:pair-sum | [`Caster.theorem1_pair_sum`](../../Caster/Consistency.lean#L2637) | [`External.KemenySnell1976.theorem_6_3_2`](../../Caster/External/KemenySnell1976/Lumpability.lean#L139) |
| supp:multi-site | [`Caster.theorem_multiSite`](../../Caster/MultiSite.lean#L726) | none |
| supp:hudson | [`Caster.consistent_of_linked_weights`](../../Caster/Linkage.lean#L371) | none |
| supp:hudson, Theorem 1's data | [`Caster.consistent_of_linked`](../../Caster/Linkage.lean#L389) | none |
| supp:hudson, one site | [`Caster.Hudson.hudson_marginal`](../../Caster/Hudson/Marginal.lean#L190) | none |
| supp:hudson, two sites | [`Caster.Hudson.hudson_equilibrium`](../../Caster/Hudson/Equilibrium.lean#L62) | none |
| supp:hudson, genome data | [`Caster.Hudson.hudsonGenomeLaw_map_eval`](../../Caster/Hudson/Genome.lean#L349) | none |
| supp:hudson, CASTER-site | [`Caster.Hudson.caster_consistent_hudson`](../../Caster/Hudson/Consistency.lean#L61) | none |
| supp:S7 | [`Caster.eq_S7`](../../Caster/Scoring.lean#L231) | none |
| supp:S8 | [`Caster.eq_S8`](../../Caster/Scoring.lean#L359) | none |
| supp:S9 | [`Caster.eq_S9`](../../Caster/Scoring.lean#L395) | none |
| supp:S9, weights | [`Caster.f84Weight_eq_phi`](../../Caster/Weights.lean#L95) | none |
| supp:S10 | [`Caster.eq_S10`](../../Caster/Scoring.lean#L496) | none |
| supp:S10, LM2-3 | [`Caster.eq_S10_lm23`](../../Caster/Scoring.lean#L515) | none |
| supp:alg1 | [`Caster.greedy_placement`](../../Caster/Search.lean#L171) | none |
| supp:alg1, tripartitions | [`Caster.placement_tripartitions`](../../Caster/Search.lean#L296) | none |
| supp:alg1, entries | [`Caster.wrEntries_eq`](../../Caster/Cost.lean#L437) | none |
| supp:alg1, cost | [`Caster.wrCost_le`](../../Caster/Cost.lean#L772) | none |
| thm2, site | [`Caster.theorem2_site`](../../Caster/Search.lean#L650) | none |
| thm2, pair | [`Caster.theorem2_pair`](../../Caster/Search.lean#L682) | [`External.KemenySnell1976.theorem_6_3_2`](../../Caster/External/KemenySnell1976/Lumpability.lean#L139) |
| main:alg2 | [`Caster.alg2_optimal`](../../Caster/Search.lean#L250) | none |
| main:alg2, runs | [`Caster.exists_alg2_output`](../../Caster/Search.lean#L280) | none |
| main:greedy-infinite | [`Caster.order_matters`](../../Caster/Search.lean#L484) | none |
| main:complexity, scoring | [`Caster.naive_score_cost`](../../Caster/Cost.lean#L137) | none |
| main:complexity, search | [`Caster.greedyCost_le`](../../Caster/Cost.lean#L783) | none |
| supp:stack | [`Caster.wrHeld_not_log`](../../Caster/Cost.lean#L910) | none |
| supp:stack, bound | [`Caster.wrHeld_le_sqrt`](../../Caster/Cost.lean#L976) | none |
| supp:switch | [`Caster.nodrop_not_consistent`](../../Caster/Switching.lean#L234) | none |
| supp:switch, grouped | [`Caster.grouped_not_consistent`](../../Caster/Switching.lean#L530) | none |
| supp:switch, one tree | [`Caster.nodrop_tree_gap_neg`](../../Caster/Switching.lean#L293) | none |
| supp:switch, one tree, grouped | [`Caster.grouped_tree_gap_neg`](../../Caster/Switching.lean#L348) | none |
| supp:dac | [`Caster.dac_cost`](../../Caster/DAC.lean#L842) | none |
| supp:dac, without condition (6) | [`Caster.dac_cost_unconditional_false`](../../Caster/DAC.lean#L983) | none |
| supp:lowmem | [`Caster.lowMemCost_not_nlogn`](../../Caster/Cost.lean#L986) | none |
| supp:lowmem, bound | [`Caster.lowMemCost_le`](../../Caster/Cost.lean#L1086) | none |
| supp:lowmem, by size | [`Caster.sizeOrder_held_le`](../../Caster/Cost.lean#L1115) | none |
| figS1:zero | [`Caster.figS1_zero`](../../Caster/FigS1.lean#L193) | none |
| figS1:zero, interval | [`Caster.figS1_toward_half`](../../Caster/FigS1.lean#L215) | none |
| figS1:minus-one | [`Caster.figS1_minus_one`](../../Caster/FigS1.lean#L233) | none |
| figS1:equal | [`Caster.figS1_equal`](../../Caster/FigS1.lean#L245) | none |
| figS1:half | [`Caster.figS1_half`](../../Caster/FigS1.lean#L251) | none |
| figS1:unique | [`Caster.figS1_unique_false`](../../Caster/FigS1.lean#L258) | none |
| figS1:unique, r ≥ 1 | [`Caster.figS1_unique`](../../Caster/FigS1.lean#L294) | none |
<!-- end generated -->

The route check ([`scripts/route_check.py`](../../scripts/route_check.py)) confirms that every proof
uses the results that the paper's proof cites, except the differences recorded, each with its
reason, in [`route_differences.tsv`](route_differences.tsv).

## 9. Not formalized

Not mathematical claims:

- the simulations, their running times and scalability, and the analyses of the mammalian, avian
  and other data sets, with the statements about them;
- the observation that per-site scores match the expected gene tree frequencies (Fig. 2C), the
  normalized scores and the tests of windows (eq. S11-S13, with their empirically fitted
  distributions);
- the procedures of practice: base frequencies estimated in windows of 10,000 bp, pairs of sites
  less than 20 bp apart, several haplotypes summed in Eq. 1, unphased genomes, SNP input, and
  branch support by local block bootstrapping. On SNP input the supplement says: "CASTER-site can
  also take concatenated SNPs as inputs, with a caveat. Since invariable sites are not observed,
  CASTER assumes that equilibrium frequencies do not change dramatically across SNPs" (p. S12). If
  the SNP set keeps only biallelic columns, the input is selected by the letters of whole columns:
  on four taxa the JC69 score of the kept columns is that of fig. S1's weight `x = 0`, which
  recovers Felsenstein's zone tree incorrectly ([`Caster.figS1_zero`](../../Caster/FigS1.lean#L193)), the F84 weights keep only
  the patterns `R₁R₁|Y₁Y₁`, with the same sign of the gap, and on five taxa a species tree in
  Felsenstein's zone can be ranked below a wrong tree (computations for this audit, checked
  independently); dropping constant columns, which have weight `0`, changes nothing;
- "LM1 is the most biologically realistic model as shown in a study by Vera-Ruiz et al." (p. S4),
  an empirical finding of another work;
- "We were unable to find a single-site weighting scheme with provable guarantees under the General
  Time Reversible (GTR) model" (p. 2), a report of the authors' search, and "Further
  generalizations beyond LM models may require more than two sites" (p. 2), with no precise
  statement; the question is in Section 11.

Every claim of the paper is formalized.

The questions of the paper's Discussion on which this audit bears are in Section 11; the others
(amino acids, binary characters and allele frequencies, models beyond the multispecies coalescent
with stationary, time-reversible and neutral evolution, separating introgression from errors of
alignment and assembly) are open problems that the paper poses without a mathematical claim.

## 10. The paper in the literature

The search was made on 2026-12-06. It used Crossref (the paper's record, its relations and the
filter `updates` for corrections), the bioRxiv API, PubMed and Europe PMC (the citations of PMID
39847611, its corrections, the full texts of open-access citing works), OpenAlex and Semantic
Scholar (the works that cite the paper and its preprint), the arXiv API, GitHub (the ASTER
repository's source, commits and issues; code search for Lean, Coq and Isabelle), web search, and
the slides of S. Mirarab's talk at ICERM on 2024-11-19. Google Scholar, the article page at
science.org (and so its eLetters) and the pages of biorxiv.org could not be read by an automated
client; the preprint was read from a copy of its PDF. The works that cite the paper were screened
by title and abstract, and kept when they extend, restate or analyze CASTER's theory, or bear on a
finding of this audit or on an open question of the paper; works that only run CASTER were
dropped. Each statement below comes from the work's abstract, or from its text where marked "(text
read)". Preprints are reported as claimed.

The paper: Science 387(6737), eadk9688; submitted 2023-09-25, resubmitted 2024-08-05, accepted
2024-12-04, First Release 2025-01-23, issue of 2025-02-28; PubMed 39847611, PMC12038793 (author
manuscript). The bioRxiv preprint has one version, posted 2023-10-06. Software:
<https://github.com/chaoszhang/ASTER>; data: Dryad <https://doi.org/10.5061/dryad.bg79cnph0>.

### Before the paper

- **Evolutionary parsimony.** J. A. Lake, "A rate-independent technique for analysis of nucleic
  acid sequences: evolutionary parsimony", Mol. Biol. Evol. 4: 167-191, 1987,
  <https://doi.org/10.1093/oxfordjournals.molbev.a040433>. Published. For four taxa, three linear
  "operator invariants" correspond to the three quartet topologies; under balanced transversions
  (a transversion equally likely to reach either base of the other class) the invariants of the two
  incorrect topologies vanish, whatever the rates (text read). The paper does not cite it, and it
  bears on Proposition 2. Under F84 with balanced frequencies (`π_A = π_G`, `π_C = π_T`), the F84
  weights of eq. S9 are `4 π_A π_G π_C π_T` times Lake's invariant weights, and the JC69 weights of
  Fig. 1C are half the sum of Lake's weights over the three ways of splitting the four bases into
  two pairs, minus `1/2` on the patterns with four distinct bases, a term that is the same for the
  three topologies (checked over all 256 patterns). So for JC69 and for F84 with balanced
  frequencies, the equality of the expected weights of the two alternatives in Proposition 2
  follows from Lake's invariants (under JC69 both equal `-1/2` times the probability of four
  distinct bases, not zero). Lake gives neither the form `P(L_T) Q(L_I)` of the gap, which the
  pairing of histories in Proposition 1 needs, nor the case of unbalanced frequencies, where his
  unweighted invariant does not vanish on the alternatives and the weights of eq. S9 do. Lake's
  invariants were extended to Cavender's unbalanced transversion model (J. A. Cavender, Mol. Biol.
  Evol. 6: 301-316, 1989, <https://doi.org/10.1093/oxfordjournals.molbev.a040551>; all its linear
  invariants: T. B. Nguyen, T. P. Speed, J. Mol. Evol. 35: 60-76, 1992,
  <https://doi.org/10.1007/BF00160261>), and, with weights divided by the frequencies, to the
  equal-input model with a fixed stationary distribution, F81 among its cases (M. Casanellas, M.
  Steel, J. Math. Biol. 74: 1107-1138, 2017, <https://doi.org/10.1007/s00285-016-1055-8>; text
  read). A nucleotide model has linear invariants only if it is a submodel of one of three
  six-parameter models, one for each way of splitting the bases into two pairs (Y.-X. Fu, W.-H. Li,
  Math. Biosci. 108: 203-218, 1992, <https://doi.org/10.1016/0025-5564(92)90056-3>; text read);
  the Kimura 3ST model has no linear topology invariants (B. Sturmfels, S. Sullivant, J. Comput.
  Biol. 12: 204-228, 2005, <https://doi.org/10.1089/cmb.2005.12.204>; M. Casanellas, J.
  Fernández-Sánchez, J. Math. Pures Appl. 96: 207-229, 2011,
  <https://doi.org/10.1016/j.matpur.2010.11.002>). All are published, and the paper cites none of
  them. The weight of an alternative in eq. S9 is not among the Lake-type invariants that
  Casanellas and Steel write out; the invariants of Cavender and of Nguyen and Speed were not read.
- **Linear invariants and the question on GTR.** With the same weight function for every quartet
  tree, the equality of Proposition 2 makes the difference of the weights of the two alternatives
  a linear topology invariant: its expectation vanishes on the gene tree `ab|cd` and not on
  `ac|bd`. The Kimura 3ST model, which is GTR at equal frequencies, has none (above), so single-site
  weights of Proposition 2's form do not exist under K81 or GTR, and the paper's question on GTR
  (Discussion) has a negative answer for single sites, from these earlier results. With a fixed
  generic GTR rate matrix and free branch lengths, the pattern laws of the three topologies on four
  taxa span the same space, while for JC69, F81, F84 and TN93 they do not (a rank computation for
  this audit).
- **Site-pattern methods under the coalescent.** J. Chifman, L. Kubatko, "Quartet inference from SNP
  data under the coalescent model" (SVDQuartets), Bioinformatics 30: 3317-3324, 2014,
  <https://doi.org/10.1093/bioinformatics/btu530>. Published; the paper's ref. 25. It infers the
  quartet topology from site-pattern frequencies by the rank of flattenings. The same authors show
  that the unrooted species tree is generically identifiable from site data under the coalescent
  with GTR, rate variation across sites and invariable sites (J. Theor. Biol. 374: 35-47, 2015,
  <https://doi.org/10.1016/j.jtbi.2015.03.006>, arXiv:1406.4811; published; not cited), so that
  under GTR the question of the paper's Discussion concerns weights, not identifiability. M.
  Wascher, L. S. Kubatko, Syst. Biol., 2021 (online 2020), <https://doi.org/10.1093/sysbio/syaa039>,
  published, not cited: SVDQuartets is consistent on four taxa for coalescent independent sites and
  for multilocus data, with a rate of convergence: the consistency of a quartet method on site
  patterns, for four taxa. For `n` species, earlier consistency results for site-based methods with
  several sites per locus are for distances: METAL (below), with rates that vary across branches
  under JC69, and the log-det distance (E. S. Allman, C. Long, J. A. Rhodes, SIAM J. Appl. Algebra
  Geom. 3: 107-127, 2019, <https://doi.org/10.1137/18M1194134>; ref. 30; published), with
  time-reversible processes that vary across loci on an ultrametric species tree.
- **Quartet scores.** E. S. Allman, J. H. Degnan, J. A. Rhodes, J. Math. Biol. 62: 833-862, 2011,
  <https://doi.org/10.1007/s00285-010-0355-7> (ref. 38; published): the four-taxon theorem
  (Section 2). S. Mirarab et al., "ASTRAL: genome-scale coalescent-based species tree estimation",
  Bioinformatics 30: i541-i548, 2014, <https://doi.org/10.1093/bioinformatics/btu462> (ref. 34;
  published): the maximum quartet support species tree by a dynamic program over tripartitions,
  consistent under the multispecies coalescent; CASTER's score is ASTRAL's with site weights in
  place of the quartet trees of gene trees. C. Zhang, S. Mirarab, "Weighting by gene tree
  uncertainty improves accuracy of quartet-based species trees", Mol. Biol. Evol. 39(12): msac215,
  2022, <https://doi.org/10.1093/molbev/msac215> (ref. 54; published): the placement-based search
  and the two-step approach that CASTER reuses. Its Theorem 5 bounds the running time of the
  two-step approach under its condition (6), "with arbitrarily high probability" (text read; E7),
  and its placement recolours "the larger child of each node less often than the smaller child", by
  size (text read; E4). The reason for the order by size is classical: recursing on the smaller
  part first keeps the stack at `O(log n)` (R. Sedgewick, Commun. ACM 21(10), 1978,
  <https://doi.org/10.1145/359619.359631>), and a root-to-leaf path has `O(log n)` light edges when
  the heavy children are chosen by size (D. D. Sleator, R. E. Tarjan, J. Comput. Syst. Sci. 26(3),
  1983, <https://doi.org/10.1016/0022-0000(83)90006-5>). E. K. Molloy, J. Gatesy, M. S. Springer,
  "Theoretical and practical considerations when using retroelement insertions to estimate species
  trees in the anomaly zone", Syst. Biol. 71(3): 721-740, 2022,
  <https://doi.org/10.1093/sysbio/syab086> (published; not cited): quartet scores of binary
  characters summed over all quartets (SDPquartets, ASTRAL_BP) are statistically consistent for
  the unrooted species tree on `n` species under the multispecies coalescent with a neutral
  infinite-sites model and a rate constant across the species tree, and the internal branch lengths
  in coalescent units have maximum likelihood estimates from such characters.
- **Data requirements.** G. Dasarathy, R. Nowak, S. Roch, "Data requirement for phylogenetic
  inference from multiple loci: a new distance method" (METAL), IEEE/ACM TCBB 12(2): 422-432,
  2015, <https://doi.org/10.1109/TCBB.2014.2361685>, arXiv:1404.7055 (ref. 29; published): a
  distance method with a full analysis of the number of loci, including gene-level estimation
  error. E. Mossel, S. Roch, Ann. Appl. Probab. 27, 2017, <https://doi.org/10.1214/16-AAP1273>
  (published): under a molecular clock, a branch of length `f` needs `Θ(1/(f² √k))` genes of length
  `k`. G. Dasarathy, E. Mossel, R. Nowak, S. Roch, J. Math. Biol., 2022,
  <https://doi.org/10.1007/s00285-022-01731-5>, arXiv:1707.04300 (published): the same trade-off,
  as a sufficient number of loci, without a molecular clock. The Discussion asks how CASTER's sample complexity
  compares with METAL's.
- **Lumpability.** J. G. Kemeny, J. L. Snell, *Finite Markov Chains* (1960; 1976), Theorem 6.3.2,
  and C. J. Burke, M. Rosenblatt, Ann. Math. Stat. 29, 1958,
  <https://doi.org/10.1214/aoms/1177706444> (refs. 44 and 43): Section 2.
- **Recombination.** R. R. Hudson, "Properties of a neutral allele model with intragenic
  recombination", Theor. Popul. Biol. 23: 183-201, 1983,
  <https://doi.org/10.1016/0040-5809(83)90013-8> (ref. 46; published): the coalescent with
  recombination. Two results that a proof of the Hudson claim can use, neither cited: P. Fearnhead,
  Theor. Popul. Biol. 64: 67-79, 2003, <https://doi.org/10.1016/S0040-5809(03)00041-8>
  (published): "the dependence between the data from two regions of a chromosome decays inversely
  with the amount of recombination between the two regions", the decay that the second-moment
  argument of Section 7 needs and that [`Caster.Hudson.hudson_equilibrium`](../../Caster/Hudson/Equilibrium.lean#L62) proves for the
  multispecies coalescent; C. Wiuf, J. Math. Biol. 53: 821-841, 2006,
  <https://doi.org/10.1007/s00285-006-0031-0> (published): under neutral coalescent models with
  recombination, data from consecutive regions form a stationary ergodic process, and composite
  likelihood estimators are consistent. Wiuf's models include demes that merge and split ("demes
  represent different species"), and the ergodicity of consecutive segments is proved by a
  second-moment argument under stationarity along the chromosome and recombination rates bounded
  below (text read). So the consistency of a score that is a continuous function of the
  frequencies of site patterns, CASTER-site's among them, along a recombining genome with species
  divergences follows in substance from Wiuf's results; the formalization proves it with the
  explicit bound `C/R` of linkage equilibrium on the multispecies coalescent. M. Hill, S. Roch, "Inconsistency of triplet-based and
  quartet-based species tree estimation under intralocus recombination", J. Comput. Biol., 2022,
  <https://doi.org/10.1089/cmb.2022.0265> (RECOMB 2022; published; not cited): with gene trees
  inferred per locus, recombination within loci makes R* and a quartet method inconsistent in a
  zone of parameters. It concerns summary methods on loci; a method on single sites escapes that
  mechanism, but the result shows that consistency under recombination is not automatic for
  quartet methods.
- **Concatenation.** S. Roch, M. Steel, Theor. Popul. Biol. 100: 56-62, 2015,
  <https://doi.org/10.1016/j.tpb.2014.12.005> (ref. 5; published): maximum likelihood on
  concatenated data can be inconsistent under the multispecies coalescent, the motivation for a
  site-based estimator that is consistent.

Earlier proofs of the paper's results: the equality of the alternatives in Proposition 2 for JC69
and for F84 with balanced frequencies follows from Lake (1987), as above. For F81 with unbalanced
frequencies, the difference of the weights of the alternatives is a linear topology invariant of
the equal-input model with fixed frequencies, whose space Casanellas and Steel (2017) describe,
though not one they write out. The consistency of a site-based quartet score summed over all the
quartets of `n` species was proved for binary characters under the multispecies coalescent with a
neutral infinite-sites model and a rate constant across the species tree (Molloy, Gatesy, Springer
2022, above). No earlier statement was found of Proposition 2 for unbalanced F84 or for the LM
models, of Proposition 1, of Theorem 1, or of the consistency of a site-based quartet score under a
finite-sites substitution model or with rates that vary across genes and branches.

### Concurrent work

These works were first posted within about a year of the preprint (2023-10-06); neither cites the
paper, and the paper cites neither.

- E. S. Allman, C. Long, J. A. Rhodes, "Phylogenomic models from tree symmetries",
  arXiv:2303.07383 (2023-03-13); SIAM J. Appl. Algebra Geom., 2024,
  <https://doi.org/10.1137/23M1558872>. Published. Models defined only by the symmetries that an
  ultrametric species tree induces on the distribution of site patterns, with their invariants and
  the identifiability of the species tree topology: a class of models larger than the coalescent
  models behind SVDQuartets, under a clock, where CASTER allows the rates to vary.
- I. Rivas-González, M. H. Schierup, J. Wakeley, A. Hobolth, "TRAILS: tree reconstruction of
  ancestry using incomplete lineage sorting", bioRxiv 2023.06.22.546039 (2023-06-22); PLoS Genet.,
  2024, <https://doi.org/10.1371/journal.pgen.1010836>. Published. A coalescent hidden Markov model
  along an alignment of three species and an outgroup that models recombination explicitly; on a
  given species tree it infers speciation times, ancestral population sizes and the genealogies
  along the genome, not the species tree topology.

### Since the paper

**Corrections.** No erratum, correction or later version of the paper was found: Crossref records
no update to the DOI, PubMed and Europe PMC list no correction, and the ASTER repository's issues
contain no report on the weights; the article page at science.org could not be checked. No later
work found analyzes CASTER's proofs, bounds its sample complexity, proves the Hudson claim, or
corrects any of its statements; outside this collection, the findings of Section 3 appear in no
source found (lean4-aster, below, records E1). The preprint
differs from the published paper on points that bear on the audit (preprint text read):

- it calls the second method "CASTER-pair for the GTR model" and claims that the pair weights
  extend "the algorithm and its theoretical guarantees (34) to the GTR model"; the published paper
  restricts the guarantees to the LM models and asks whether weights for GTR exist;
- its Fig. 1D prints the same exchanged F84 weights (E1);
- its Fig. 1C has the JC69 weights `+2, -1, -1`, twice those of the published paper;
- its main text makes no claim of consistency under the Hudson coalescent.

**Restatements and extensions.**

- C. Zhang, R. Nielsen, S. Mirarab, "ASTER: a package for large-scale phylogenomic
  reconstructions", Mol. Biol. Evol. 42(8): msaf172, 2025, <https://doi.org/10.1093/molbev/msaf172>.
  Published. It restates CASTER within the ASTRAL family ("defining a way to weight site patterns
  for each quartet to enable a statistically consistent estimator"), describes CASTER-pair as
  assuming one of three "6-parameter" lumpable sub-models of GTR, and describes a search with a
  step of nearest-neighbour interchanges that CASTER's paper does not have (text read).
- C. Zhang, R. Nielsen, "WASTER: practical de novo phylogenomics from low-coverage short reads",
  bioRxiv <https://doi.org/10.1101/2025.01.20.633983> (2025-01-24); Mol. Biol. Evol., 2026,
  <https://doi.org/10.1093/molbev/msag073>. Published. It calls variable sites from the k-mers of
  raw reads and runs CASTER-site under T92, F84 with strand-symmetric frequencies, where the two
  tables of E1 agree; no theorem.
- C. Zhang, R. Nielsen, "Beyond infinite sites: generalized ABBA-BABA statistic for deeper
  phylogenies", bioRxiv <https://doi.org/10.64898/2026.07.06.736715> (2026-07-08). Preprint. It
  claims two extensions of Patterson's D that use patterns with more than two letters to reduce the
  bias of saturation under JC and F84. It bears on the paper's question of separating introgression
  from errors.
- D. A. Rickert, W.-T. L. Fan, M. W. Hahn, "Inconsistency of parsimony under the multispecies
  coalescent", arXiv:2407.02634 (2024-07-02); Theor. Popul. Biol., 2025,
  <https://doi.org/10.1016/j.tpb.2025.09.004>. Published. Concatenated parsimony under the
  multispecies coalescent with infinite sites is consistent for unrooted five-taxon trees and has
  zones of inconsistency for rooted trees on five or more taxa and unrooted trees on six or more. It describes CASTER as "closely related to
  parsimony, but involves a negative weighting of some parsimony-uninformative sites" (text read);
  its results concern parsimony on whole trees, not sums over quartets, and say nothing about
  CASTER's consistency.
- M. Hill, S. Roch, "Lower bounds on the sample complexity of species tree estimation when
  substitution rates vary across loci", bioRxiv <https://doi.org/10.1101/2025.01.28.635331>
  (2025-02-01); Bull. Math. Biol. 87: 152, 2025, <https://doi.org/10.1007/s11538-025-01533-y>.
  Published. Under the multispecies coalescent with independent random rates for each locus, when
  the rates satisfy a growth condition, `Ω(f⁻²)` loci are needed to distinguish two distances that differ by `f`, and so for a
  three-species tree with gamma rates: more than under a clock. CASTER allows such rates (Remark 2),
  so this bound bears on the question of its sample complexity.

**The software.** ASTER's repository (read on 2026-12-06) orders the children by their numbers of
leaves in the placement (E4), uses the product form of the F84 weights (E1), and decides
CASTER-pair's weights by a rule other than that of the supplement (E6). Its tutorial says that
CASTER-pair "is statistically consistent under MSC+LM model under further assumptions", and an
issue of 2025-04-13 calls CASTER's branch lengths "very rough estimations in substitution units
upto scaling". The slides of the ICERM talk (2024-11-19) state the JC69 result on one gene tree with
unspecified constants `α, β, γ > 0`, and the running time as "Roughly `O(kn² log(n))`".

### Formalizations

- **In this collection.** lean4-aster, the formalization of the ASTER paper above, restates CASTER's
  models and its expected weights on one gene tree, proves the passage from expected gaps on every
  gene to consistency, and records the exchange of E1 with a Lean counterexample; it leaves the
  average over the coalescent (Proposition 1) to this formalization, which adapts its closed forms
  and computations of expected weights (Section 2). This formalization requires lean4-astral
  (ASTRAL, ref. 34) and lean4-wastral (weighted ASTRAL, ref. 54), and through them
  lean4-allman2011 (ref. 38).
- **Elsewhere**, found by GitHub code search and web search and described from their
  documentation; they were not consulted for this work, and whether they build without `sorry`
  was not checked:
  - [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers) (Lean 4):
    Kemeny and Snell's strong lumpability for stochastic matrices and for generators of chains in
    continuous time, Burke and Rosenblatt's lumpability, product generators of independent chains,
    and coalescent partition processes: the facts behind Lemma 1 and the independent pair of sites.
    Its README says that some results of the literature are stated as "megatheorems" backed by
    axioms; whether the results named rest on them was not checked.
  - [facebookresearch/atlas-lean](https://github.com/facebookresearch/atlas-lean) (Lean 4): the
    multispecies coalescent on three and four species (gene tree probabilities, the anomaly zone of
    four-taxon caterpillars, the four-taxon unrooted result of Allman, Degnan and Rhodes), strict
    plurality on every quartet making the species tree the unique maximizer of quartet support, the
    pulley principle and Felsenstein's zone, GTR and its special cases (no F84), Kingman's
    coalescent, and the two-locus coalescent of one population with recombination, whose
    covariance of coalescence times at the two loci tends to zero as recombination grows.
  - [cenozoic-works/rhone-theory](https://github.com/cenozoic-works/rhone-theory) (Lean 4): the
    ancestral recombination graph of one population at finitely many loci, the lumping of the
    two-locus chain, and the covariance of coalescence times at two loci: with ATLAS's two-locus
    coalescent, the nearest formal material for the Hudson claim. No multispecies coalescent with recombination was found.
  - In Isabelle, the Archive of Formal Proofs has Markov chains in discrete and continuous time
    (Markov_Models); nothing relevant was found in Coq.

No formalization of CASTER, of Lake's invariants, of the multispecies coalescent with
recombination, or of the consistency of a site-based species tree method was found outside this
collection.

## 11. What's next

### Open directions

- **A consistent rule for CASTER-pair's weights.** The summed weights are consistent under F81 and
  K81, and the LM1 weights alone under LM1; switching between them pair by pair, on the letters of
  whole columns, is not (E6). The aim is a rule that uses the extra counters where the rates are
  low and keeps Proposition 2's structure: equal expected weights for the alternatives, and a gap
  `P(L_T) Q(L_I)`. Two routes: a switch decided once for the alignment, or for blocks of many genes,
  from a statistic that converges, so that one of the two consistent choices applies in the limit;
  or weights recalibrated within each group of columns, replacing the frequency term of the weights
  of fig. S2 by one conditional on the group. Conditioning on the letters of a whole column destroys
  the multiplicativity along paths on which Proposition 2 rests, and that is what a recalibration
  has to restore.
- **Rates across the sites of a pair.** CASTER-pair under recombination needs the two sites of a
  pair to share their substitution process (Section 6). Weights for pairs whose sites have
  independent rate multipliers, with Proposition 2's form, are open.
- **Weights for GTR** (the paper's Discussion: "Are there ways to assign weights to sites or
  site-pairs for GTR without lumping characters ... or is there a fundamental limit that makes such
  assignments impossible?"; the collection's catalogue of open questions records it as
  `caster.4`). Single-site weights of Proposition 2's form are ruled out under GTR, by the absence
  of linear topology invariants (Section 10). Open: weights on pairs, or larger groups, of sites
  under GTR without lumping, with Proposition 2's form; and single-site weights for TN93 and
  Cavender's unbalanced transversion model, which have linear topology invariants (Nguyen and Speed
  1992 describe those of the latter).
- **Sample complexity** (the Discussion: "Is the theoretical sample complexity better or worse than
  current best methods such as METAL?"). The constants of E8 and E9 and of the LM models give the
  gap on one gene tree, of order `f` in the internal branch; a bound on the number of genes needs the
  variance of the score and a concentration inequality, and the comparison is with METAL and with
  the lower bound `Ω(f⁻²)` of Hill and Roch (2025) for rates that vary across loci.
- **Branch lengths** (the Discussion: "providing a topology but no branch lengths"). The expected
  weights of Proposition 2 depend on the lengths in substitution units, and their average over the
  coalescent on the lengths in coalescent units; an estimator of the internal branch lengths of the
  species tree from the scores, consistent under the model of Theorem 1, is open. Related work:
  speciation times from site patterns with a constant population size (Y. Peng, D. L. Swofford,
  L. Kubatko, Bioinformatics 38(23): 5182-5190, 2022,
  <https://doi.org/10.1093/bioinformatics/btac679>), the branch lengths of three- and four-taxon
  species trees (L. Kubatko, A. Leonard, J. Chifman, J. Theor. Biol. 595: 111927, 2024,
  <https://doi.org/10.1016/j.jtbi.2024.111927>), lengths in coalescent units from binary characters
  (Molloy, Gatesy, Springer 2022), and lengths from gene trees (CASTLES: Y. Tabatabaee, C. Zhang,
  T. Warnow, S. Mirarab, Bioinformatics 39(Suppl 1): i185-i193, 2023,
  <https://doi.org/10.1093/bioinformatics/btad221>); all published.

### Simpler proofs

- **Proposition 2 under JC69, by lumping.** The weights of Fig. 1C are, up to the patterns with four
  distinct bases, a sum of weights of the form of eq. S9 at equal frequencies, one for each way of
  lumping the bases into two pairs; relabelling the bases leaves JC69 unchanged and carries each
  lumping to that of purines and pyrimidines, so the gap is that of F84 at equal frequencies with
  `κ = 0`, without the representative patterns and the computer algebra of eq. S25-S30. Checked in Lean ([`Caster.prop2_jc69_of_lumpings`](../../Caster/Prop2.lean#L1077), lean4-aster's argument).
- **The equality of the alternatives.** For JC69 and for F84 with balanced frequencies, the equality
  `E[w(ac|bd)] = E[w(ad|bc)]` of Proposition 2 is that of Lake's invariants (Section 10), with no
  computation; the identities of the weights were checked over all 256 patterns, by script.
- **The F84 gap.** In the product form of eq. S9 the expectation factors through the states of the
  two internal nodes of the gene tree, where `φ_R` and `φ_Y` have mean zero under `π ⊗ π`; this
  gives each expected weight, not only the gap, in a few lines. The formal proof of eq. S33 computes
  through the two internal nodes this way.
- **Linked sites.** The second-moment argument of Section 7 replaces the bins of the sketch, and
  needs only that the covariances of the weights at two sites tend to zero with their distance
  (Cesàro's lemma then makes the variance of the score `o(k²)`); checked in Lean under the
  hypothesis that the joint law of two units at distance `d` is within `δ(d) → 0` of the product of
  their laws ([`Caster.IsLinkedFamily`](../../Caster/Linkage.lean#L63), [`Caster.consistent_of_linked_family`](../../Caster/Linkage.lean#L305)).

### The formalization

- The modules of [`Caster/Foundations/`](../../Caster/Foundations) and
  [`Caster/Basic/MatrixExp.lean`](../../Caster/Basic/MatrixExp.lean) are deprecated: each imports the module of lean4-phylogenetics
  that holds its declarations under the same names ([`Phylogenetics.Models.Substitution`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Models/Substitution.lean),
  [`Phylogenetics.Models.SiteLaw`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Models/SiteLaw.lean), [`Phylogenetics.Models.Pruning`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Models/Pruning.lean),
  [`Phylogenetics.ForMathlib.Analysis.MatrixExponential`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/ForMathlib/Analysis/MatrixExponential.lean)), where `IsDistribution` is [`IsDist`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Models/Distribution.lean#L42) and
  [`IsPosDistribution`](../../palomar/Caster/Challenge.lean#L142) is [`IsPosDist`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Models/Distribution.lean#L45).
- [`Caster/Hudson/`](../../Caster/Hudson) holds the multispecies coalescent with recombination, its
  one-site marginal and the linkage equilibrium of two sites: general phylogenetics, built on the
  root library's coalescent with coalescence times, and for the root library.
- [`Caster/External/KemenySnell1976/`](../../Caster/External/KemenySnell1976) holds Kemeny and
  Snell's lumpability theorem, which other formalizations citing it can reuse, and which belongs in
  Mathlib's theory of Markov chains or in the root library.
- [`Caster/Models.lean`](../../Caster/Models.lean) holds the LM models and the inclusions between
  the models; lean4-aster restates the same models, so they belong in the hub
  lean4-phylo-species-tree, or with the substitution models of lean4-phylogenetics
  (`Phylogenetics/Models/`).
- [`Caster/Switching/`](../../Caster/Switching) holds bounds in total variation for JC69 laws with
  saturated and glued edges, reusable for other counterexamples in the limit of extreme rates.
