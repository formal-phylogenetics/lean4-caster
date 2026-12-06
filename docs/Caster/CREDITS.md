# Credits

How this formalization was made, from the run log and the session transcripts.

## Who

- Author and maintainer: The-Anh Vu-Le, who asked for the formalization and decided its scope:
  where the missing theory goes (this repository first, under the root's namespaces), to attempt
  the Hudson claim, a full cost model of the search, both readings of fig. S1's uniqueness claim,
  to settle CASTER-pair's switching rule (then to refute it in full under the multispecies
  coalescent), and to settle CASTER-pair under recombination for general rate fields.
- Formalization: Claude Code (VS Code extension, Claude Agent SDK) with Claude Opus 5.5
  (`claude-opus-5-5`) as the main session and as the sub-agents, and a few calls to Claude Haiku
  5.5; one session.
- Procedure: the [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill, with
  the conventions of the collection rooted at
  [lean4-phylogenetics](https://github.com/formal-phylogenetics/lean4-phylogenetics).
- Review: no person has reviewed the proofs. Sub-agents other than the writers reviewed the
  statements against the paper before the proofs, checked every finding of the audit against the
  paper's text and page images with every number recomputed, checked the report's account of the
  literature and of what comes next against the sources, and checked the numerical findings on
  CASTER-pair; Comparator compares the Challenge with the Solution.

## First formalization (2026-12-06)

How it was made:

- Setup and inventory: the main session read the paper and its supplement (no TeX source exists),
  listed every claim with a label of its own ([`docs/Caster/paper_routes.tsv`](paper_routes.tsv)), and asked the
  maintainer the open questions of scope.
- Statements: the main session wrote every definition and statement with `sorry`, the Challenge
  and its definitions in Mathlib's vocabulary; a sub-agent reviewed them against the paper, and the
  baseline was committed before any proof.
- Proofs: sub-agents proved the parts of the paper in parallel, one area each: the substitution
  models and Lemma 1, the matrix exponential, the site law (pruning, marginalization, pulley),
  Proposition 2, Proposition 1 and Theorem 1, the weights and tripartition scoring, the search and
  Theorem 2, the cost model, the two-step search, fig. S1, the model in absolute time and several
  sites per gene, the bridge between the Challenge and the library. The main session compared each
  result with the baseline's statements and with the paper's route, and sent proofs back when they
  departed from the paper's argument without a reason the procedure allows (Theorem 2, the JC69
  and F84 cases of Proposition 2, LM2 and LM3, premise 3).
- The questions the paper leaves open: research sub-agents settled CASTER-pair's switching rule
  (false, refuted in Lean) and CASTER-pair under recombination (true, with the two sites of a pair
  sharing their substitution process), by exact computation, simulation and proof; further
  sub-agents formalized the outcomes and the multispecies coalescent with recombination (the
  model, the law of one site, the law of two sites, linkage equilibrium of sites and of pairs).
- Audit: a sub-agent surveyed the literature, another drafted the report and the README from the
  code, the audit's tables and the checked findings; independent sub-agents checked the findings
  and the account of the literature, and the main session revised the report.
- Integration and checks: the main session committed each part after its checks, ran the axiom
  audit, the route check, Comparator and the cleanup rounds, and wrote the Palomar files.

Figures, from the session transcript, from the start (2026-12-06 07:33 UTC-6) to the commit that
completed the formalization and its report (6d933f0, 2026-12-06 15:54 UTC-6):

- elapsed time: 8.3 hours, in one session, with the maintainer's answers to the questions of
  scope along the way;
- sub-agents: 28, at most 8 running at once, with 23.5 hours of working time in all and 4,089 tool
  calls; tokens: 8.48 M output, 21.32 M input, 1,434 M cache reads;
- main session: 545 tool calls; tokens: 0.84 M output, 1.72 M input, 282 M cache reads;
- model calls: Claude Opus 5.5, 570 in the main session and 3,911 in the sub-agents; Claude Haiku
  5.5, 5 in the sub-agents.

The figures count only the work recorded in the transcript; the maintainer's time is not counted.
