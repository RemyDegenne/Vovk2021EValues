/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import LMLExplore.EValues.Merging.Independent

/-!
# Proposition C.1: infinite e-values

Infinite e-values can be disposed of when merging [VW21, Proposition C.1]: replacing the values of
an e-merging function at the points with an infinite coordinate by `∞` gives an e-merging function
that dominates it, and neither takes the value `∞` at finite arguments. The same holds for
ie-merging functions [VW21, Appendix C]. Sections 3 and 4 of [VW21] use it to identify the
e-merging functions on `[0, ∞)^K` with those on `[0, ∞]^K`.

E-merging and ie-merging functions are LMLExplore's `ProbabilityTheory.IsEMerging` and
`ProbabilityTheory.IsIEMerging`, defined through laws and not required to be monotone.

## Main statements

* `Vovk2021EValues.proposition_C_1`: Proposition C.1 for e-merging functions
  [VW21, Proposition C.1].
* `Vovk2021EValues.proposition_C_1_ie`: Proposition C.1 for ie-merging functions
  [VW21, Proposition C.1].

## References

* [VW21] V. Vovk and R. Wang, *E-values: calibration, combination and applications*, Ann. Statist.
  49 (2021), 1736–1754, arXiv:1912.06116v4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Vovk2021EValues

variable {ι : Type*} [Fintype ι] {F : (ι → ℝ≥0∞) → ℝ≥0∞}

/-- **Proposition C.1** [VW21, Proposition C.1]. For an e-merging function `F`, the function `F'`
equal to `F` at the points with finite coordinates and to `∞` elsewhere is an e-merging function
that dominates `F`, and neither `F` nor `F'` takes the value `∞` at finite arguments. -/
theorem proposition_C_1 (hF : IsEMerging F) :
    IsEMerging (fun e ↦ if ∀ i, e i ≠ ∞ then F e else ∞) ∧
      F ≤ (fun e ↦ if ∀ i, e i ≠ ∞ then F e else ∞) ∧
      ∀ e : ι → ℝ≥0, F (fun i ↦ e i) ≠ ∞ ∧
        (fun e ↦ if ∀ i, e i ≠ ∞ then F e else ∞) (fun i ↦ (e i : ℝ≥0∞)) ≠ ∞ := by
  sorry

/-- **Proposition C.1, independent e-values** [VW21, Proposition C.1]. For an ie-merging function
`F`, the function `F'` equal to `F` at the points with finite coordinates and to `∞` elsewhere is an
ie-merging function that dominates `F`, and neither `F` nor `F'` takes the value `∞` at finite
arguments. -/
theorem proposition_C_1_ie (hF : IsIEMerging F) :
    IsIEMerging (fun e ↦ if ∀ i, e i ≠ ∞ then F e else ∞) ∧
      F ≤ (fun e ↦ if ∀ i, e i ≠ ∞ then F e else ∞) ∧
      ∀ e : ι → ℝ≥0, F (fun i ↦ e i) ≠ ∞ ∧
        (fun e ↦ if ∀ i, e i ≠ ∞ then F e else ∞) (fun i ↦ (e i : ℝ≥0∞)) ≠ ∞ := by
  sorry

end Vovk2021EValues
