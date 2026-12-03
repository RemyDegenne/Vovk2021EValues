/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Vovk2021EValues.ForLMLExplore.EValues.Merging.Independent

/-!
# Proposition 4.1: exact merging functions are admissible

An increasing Borel function `F` such that `E[F(E)] = 1` for every vector `E` of e-variables with
expectations `1` (resp. of independent ones) is an admissible e-merging function (resp. an
admissible ie-merging function) [VW21, Proposition 4.1]. It gives the admissibility of the
arithmetic mean, of the product and of the U-statistics.

The vectors of e-variables enter through their joint laws: the probability measures `μ` on
`ι → ℝ≥0∞` whose coordinates have expectation `1`, and for independent e-variables the products
`Measure.pi μ` of laws `μ i` on `ℝ≥0∞` with expectation `1`. The paper's functions are defined on
`[0, ∞)^K` and increasing there, so that monotonicity is asked at finite arguments only.

Both statements are specializations of the library-shaped
`ProbabilityTheory.isAdmissibleEMerging_of_monotone_of_lintegral_eq_one` and
`ProbabilityTheory.isAdmissibleIEMerging_of_monotone_of_lintegral_pi_eq_one`: shifting coordinates
with means `m i ≤ 1` up by `1 - m i` gives the merging property, and a product of laws with
means `1` charging any given finite point gives admissibility.

## Main statements

* `Vovk2021EValues.proposition_4_1`: Proposition 4.1 for e-merging functions
  [VW21, Proposition 4.1].
* `Vovk2021EValues.proposition_4_1_ie`: Proposition 4.1 for ie-merging functions
  [VW21, Proposition 4.1].

## References

* [VW21] V. Vovk and R. Wang, *E-values: calibration, combination and applications*, Ann. Statist.
  49 (2021), 1736–1754, arXiv:1912.06116v4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Vovk2021EValues

variable {ι : Type*} {F : (ι → ℝ≥0∞) → ℝ≥0∞}

/-- **Proposition 4.1** [VW21, Proposition 4.1]. A measurable `F`, increasing at finite arguments,
whose integral is `1` against every probability measure on `ι → ℝ≥0∞` with coordinates of
expectation `1` is an admissible e-merging function. -/
theorem proposition_4_1 [Finite ι] (hF : Measurable F)
    (hmono : ∀ e e' : ι → ℝ≥0, e ≤ e' → F (fun i ↦ e i) ≤ F (fun i ↦ e' i))
    (h : ∀ (μ : Measure (ι → ℝ≥0∞)) [IsProbabilityMeasure μ], (∀ i, ∫⁻ e, e i ∂μ = 1) →
      ∫⁻ e, F e ∂μ = 1) :
    IsAdmissibleEMerging F :=
  isAdmissibleEMerging_of_monotone_of_lintegral_eq_one hF hmono h

/-- **Proposition 4.1, independent e-values** [VW21, Proposition 4.1]. A measurable `F`, increasing
at finite arguments, whose integral is `1` against every product of probability measures on `ℝ≥0∞`
with expectation `1` is an admissible ie-merging function. -/
theorem proposition_4_1_ie [Fintype ι] (hF : Measurable F)
    (hmono : ∀ e e' : ι → ℝ≥0, e ≤ e' → F (fun i ↦ e i) ≤ F (fun i ↦ e' i))
    (h : ∀ (μ : ι → Measure ℝ≥0∞) [∀ i, IsProbabilityMeasure (μ i)], (∀ i, ∫⁻ x, x ∂μ i = 1) →
      ∫⁻ e, F e ∂Measure.pi μ = 1) :
    IsAdmissibleIEMerging F :=
  isAdmissibleIEMerging_of_monotone_of_lintegral_pi_eq_one hF hmono h

end Vovk2021EValues
