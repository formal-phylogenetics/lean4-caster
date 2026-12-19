# Kemeny, Snell 1976

J. G. Kemeny, J. L. Snell, *Finite Markov Chains*, Springer-Verlag (1976), the reprint of the first
edition (Van Nostrand, 1960), Section 6.3, "Lumpability". Zhang, Nielsen, Mirarab (2025) cite it
(their reference 44, "(43)" in the supplement, whose reference numbers are one below those of the
main text) for Lemma 1: "we conclude this CTMC lumpable into two states `R` and `Y` using
Theorem 6.3.2".

| Lean | Statement | Proof |
| --- | --- | --- |
| [`External.KemenySnell1976.IsLumpable`](Lumpability.lean) | Definition 6.3.1: for every starting vector, the lumped process is a Markov chain with a transition matrix that does not depend on the starting vector | definition |
| [`External.KemenySnell1976.theorem_6_3_2`](Lumpability.lean) | Theorem 6.3.2: a chain is lumpable if and only if, for every pair of blocks, the probability of moving into the second from a state of the first is the same for every such state | Kemeny and Snell's proof: sufficiency by induction on the length of the path, necessity by starting the chain at one state |
| [`External.KemenySnell1976.lumped_eq_toBlock`](Lumpability.lean) | the lumped transition matrix is given by these common probabilities | from the necessity argument |

The paper applies the theorem to a chain in continuous time: Lemma 1 checks its condition for the
rate matrix of LM1, and the formalization transports it to the transition matrix
`exp (t Q)` of every branch length `t` ([`Matrix.exp_smul_mul_eq_mul_exp_smul`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/ForMathlib/Analysis/MatrixExponential.lean#L109), in lean4-phylogenetics), which is a chain in
discrete time to which the theorem applies.
