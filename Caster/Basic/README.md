# General mathematics

Lemmas that say nothing about phylogenetics, filed by field as Mathlib files them
(`Combinatorics/`, `Probability/`, … in `Caster/Basic/`) and named as Mathlib would name
them, so that they can be contributed to Mathlib. They import only Mathlib.

Before adding one, search Mathlib and lean4-phylogenetics (`Phylogenetics/ForMathlib/`): a lemma
that a second repository of the collection needs moves up the tree, to the lowest hub above both
(lean4-phylogenetics, docs/CONVENTIONS.md, Section 4).

## Contents

- [`MeasureTheory/CloseLaws.lean`](MeasureTheory/CloseLaws.lean): two laws within `ε` on every measurable set give expectations
  within `2 ‖f‖ ε` of a bounded function
  ([`MeasureTheory.abs_integral_sub_le_of_abs_measureReal_sub_le`](MeasureTheory/CloseLaws.lean#L37)), and the closeness passes through
  a kernel ([`MeasureTheory.Measure.abs_bind_real_sub_le`](MeasureTheory/CloseLaws.lean#L157)); measurability of finite products of
  measurable kernels.

The module [`MatrixExp.lean`](MatrixExp.lean) is deprecated: it imports
[`Phylogenetics.ForMathlib.Analysis.MatrixExponential`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/ForMathlib/Analysis/MatrixExponential.lean) of lean4-phylogenetics, which holds its lemmas
under the same names: the matrix exponential `exp (t • Q)` as the unique solution of the forward
equation ([`Matrix.exp_smul_eq_of_hasDerivAt`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/ForMathlib/Analysis/MatrixExponential.lean#L79)), its transport along an intertwining matrix
([`Matrix.exp_smul_mul_eq_mul_exp_smul`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/ForMathlib/Analysis/MatrixExponential.lean#L109)), the semigroup law ([`Matrix.exp_add_smul`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/ForMathlib/Analysis/MatrixExponential.lean#L128)), the passage of
stationarity and detailed balance from `Q` to `exp (t • Q)`, and the nonnegativity of its entries
for a rate matrix ([`Matrix.exp_smul_nonneg`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/ForMathlib/Analysis/MatrixExponential.lean#L181)).
