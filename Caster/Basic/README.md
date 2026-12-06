# General mathematics

Lemmas that say nothing about phylogenetics, filed by field as Mathlib files them
(`Combinatorics/`, `Probability/`, … in `Caster/Basic/`) and named as Mathlib would name
them, so that they can be contributed to Mathlib. They import only Mathlib.

Before adding one, search Mathlib and lean4-phylogenetics (`Phylogenetics/ForMathlib/`): a lemma
that a second repository of the collection needs moves up the tree, to the lowest hub above both
(lean4-phylogenetics, docs/CONVENTIONS.md, Section 4).

## Contents

- [`MatrixExp.lean`](MatrixExp.lean): the matrix exponential `exp (t • Q)` as the unique solution of the forward
  equation ([`Matrix.exp_smul_eq_of_hasDerivAt`](MatrixExp.lean#L43)), its transport along an intertwining matrix, the
  passage of stationarity and detailed balance from `Q` to `exp (t • Q)`, and the nonnegativity
  of its entries for a rate matrix.
- [`MeasureTheory/CloseLaws.lean`](MeasureTheory/CloseLaws.lean): two laws within `ε` on every measurable set give expectations
  within `2 ‖f‖ ε` of a bounded function
  ([`MeasureTheory.abs_integral_sub_le_of_abs_measureReal_sub_le`](MeasureTheory/CloseLaws.lean#L37)), and the closeness passes through
  a kernel ([`MeasureTheory.Measure.abs_bind_real_sub_le`](MeasureTheory/CloseLaws.lean#L157)); measurability of finite products of
  measurable kernels.
