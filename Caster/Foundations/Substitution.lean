module

public import Phylogenetics.Models.Substitution

/-!
# `Caster.Foundations.Substitution`, deprecated

Its content is the module `Phylogenetics.Models.Substitution` of the library `Phylogenetics` of
lean4-phylogenetics, with the same names (`Nucleotide`, `IsRateMatrix`, `transition`,
`transition_of_rate`, `IsStationary`, `IsReversible`, `f84Rate`, `IsF84`, `IsTN93`, `IsGTR`, …),
but `IsDistribution` and `IsPosDistribution`, which are `IsDist` and `IsPosDist` there (module
`Phylogenetics.Models.Distribution`). Import that module instead.
-/

deprecated_module "use Phylogenetics.Models.Substitution"
  (since := "2026-12-14")
