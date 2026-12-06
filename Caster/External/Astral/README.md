# lean4-astral

The four-taxon theorem of the multispecies coalescent, which Zhang, Nielsen, Mirarab (2025) state as
the fact CASTER is built on ("for any four species (a quartet), the most likely gene tree is the
species tree under the multi-species coalescent", refs. 35-38). The repository lean4-astral
(Mirarab et al. 2014, Bioinformatics 30, i541-i548) proves it as [`Astral.quartet_prob_lt`](https://github.com/formal-phylogenetics/lean4-astral/blob/c11115348625d6d5ef6ddac4ccaf24526cc93424/Astral/Approach/Coalescent.lean#L288) (its row
`thm2:quartet`), from Degnan's four-taxon computation and Lemma 5 of Allman, Degnan, Rhodes 2011.

| Lean | Statement | Proof |
| --- | --- | --- |
| [`External.Astral.quartet_prob_lt`](Quartet.lean) | each quartet tree of a binary species tree is strictly more probable than its alternatives, as the quartet tree of a gene tree | lean4-astral's theorem |
