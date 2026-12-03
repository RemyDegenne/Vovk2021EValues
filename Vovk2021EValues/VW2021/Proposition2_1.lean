/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import LMLExplore.EValues.Calibrator

/-!
# Proposition 2.1: calibrators

A calibrator [VW21, §2] is a decreasing function `f : [0, 1] → [0, ∞]` that turns every p-variable,
on every probability space, into an e-variable. Proposition 2.1 of [VW21] says that these are the
decreasing functions with `∫₀¹ f ≤ 1`, and that the admissible ones are those that are upper
semicontinuous, with `f 0 = ∞` and `∫₀¹ f = 1`.

LMLExplore takes the integral condition as the definition of a calibrator
(`ProbabilityTheory.IsPToECalibrator`, for functions on `ℝ≥0∞` that vanish on `(1, ∞]`), and
admissibility as maximality among them (`ProbabilityTheory.IsAdmissiblePToECalibrator`). The first
statement below is the paper's definition, for p-variables with values in `[0, 1]`; only the values
of `f` on `[0, 1]` matter.

## Main statements

* `Vovk2021EValues.proposition_2_1_iff`: a decreasing function on `[0, 1]` is a calibrator
  iff its integral is at most `1` [VW21, Proposition 2.1].
* `Vovk2021EValues.proposition_2_1_admissible_iff`: the characterization of admissible
  calibrators [VW21, Proposition 2.1].

## References

* [VW21] V. Vovk and R. Wang, *E-values: calibration, combination and applications*, Ann. Statist.
  49 (2021), 1736–1754, arXiv:1912.06116v4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Vovk2021EValues

/-- **Proposition 2.1, calibrators** [VW21, Proposition 2.1]. A function `f` decreasing on `[0, 1]`
turns every p-variable with values in `[0, 1]`, on every probability space, into an e-variable
exactly when `∫₀¹ f ≤ 1`. -/
theorem proposition_2_1_iff {f : ℝ≥0∞ → ℝ≥0∞} (hf : AntitoneOn f (Icc 0 1)) :
    (∀ (Ω : Type) [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q] (P : Ω → ℝ≥0∞),
      (∀ ω, P ω ≤ 1) → IsPVar P {Q} → IsEVar (f ∘ P) {Q}) ↔
      ∫⁻ x in Icc (0 : ℝ) 1, f (ENNReal.ofReal x) ≤ 1 := by
  sorry

/-- **Proposition 2.1, admissible calibrators** [VW21, Proposition 2.1]. A calibrator is admissible,
not strictly dominated by another calibrator, exactly when it is upper semicontinuous, `f 0 = ∞`
and `∫₀¹ f = 1`. -/
theorem proposition_2_1_admissible_iff {f : ℝ≥0∞ → ℝ≥0∞} :
    IsAdmissiblePToECalibrator f ↔ IsPToECalibrator f ∧ UpperSemicontinuous f ∧ f 0 = ∞ ∧
      ∫⁻ x in Icc (0 : ℝ) 1, f (ENNReal.ofReal x) = 1 :=
  isAdmissiblePToECalibrator_iff

end Vovk2021EValues
