/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import LMLExplore.EValues.PVariable

/-!
# E-to-p calibrators

An e-to-p calibrator [VW21, §2] is a decreasing function `g : [0, ∞] → [0, 1]` that turns every
e-variable, on every probability space, into a p-variable. Proposition 2.2 of [VW21] shows that
`t ↦ min 1 t⁻¹` is one and that it is below every other one.

E-variables are Statlib's `ProbabilityTheory.IsEVar E {Q}` and p-variables LMLExplore's
`ProbabilityTheory.IsPVar p {Q}`, both `ℝ≥0∞`-valued. The probability spaces of the definition
are those of `Type`, the sets of the paper.

## Main definitions

* `Vovk2021EValues.IsEToPCalibrator g`: `g` is an e-to-p calibrator [VW21, §2].

## References

* [VW21] V. Vovk and R. Wang, *E-values: calibration, combination and applications*, Ann. Statist.
  49 (2021), 1736–1754, arXiv:1912.06116v4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Vovk2021EValues

/-- An **e-to-p calibrator** [VW21, §2]: an antitone `g : ℝ≥0∞ → ℝ≥0∞` with values in `[0, 1]`
such that `g ∘ E` is a p-variable for every e-variable `E` on every probability space. -/
def IsEToPCalibrator (g : ℝ≥0∞ → ℝ≥0∞) : Prop :=
  Antitone g ∧ (∀ t, g t ≤ 1) ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q] (E : Ω → ℝ≥0∞),
      IsEVar E {Q} → IsPVar (g ∘ E) {Q}

end Vovk2021EValues
