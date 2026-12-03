/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Vovk2021EValues.VW2021.EToP

/-!
# Proposition 2.2: e-to-p calibrators

The function `t ↦ min 1 t⁻¹` is an e-to-p calibrator, by Markov's inequality; it is below every
e-to-p calibrator, since the e-variables taking two values `0` and `t` force `g t ≥ min 1 t⁻¹`; so
it is the only admissible one [VW21, Proposition 2.2]. For p-values, smaller dominates: an
admissible e-to-p calibrator is a minimal one (`Minimal`).

## Main statements

* `Vovk2021EValues.proposition_2_2_isEToPCalibrator`: `t ↦ min 1 t⁻¹` is an e-to-p
  calibrator [VW21, Proposition 2.2].
* `Vovk2021EValues.proposition_2_2_le`: it is below every e-to-p calibrator
  [VW21, Proposition 2.2].
* `Vovk2021EValues.proposition_2_2_minimal_iff`: it is the only admissible e-to-p
  calibrator [VW21, Proposition 2.2].

## References

* [VW21] V. Vovk and R. Wang, *E-values: calibration, combination and applications*, Ann. Statist.
  49 (2021), 1736–1754, arXiv:1912.06116v4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Vovk2021EValues

/-- **Proposition 2.2, validity** [VW21, Proposition 2.2]. The function `t ↦ min 1 t⁻¹` is an e-to-p
calibrator. -/
theorem proposition_2_2_isEToPCalibrator : IsEToPCalibrator fun t ↦ min 1 t⁻¹ :=
  isEToPCalibrator_iff.2 ⟨fun _ _ hst ↦ min_le_min_left _ (ENNReal.inv_le_inv.2 hst),
    fun _ ↦ min_le_left _ _, fun _ ↦ le_rfl⟩

/-- **Proposition 2.2, domination** [VW21, Proposition 2.2]. Every e-to-p calibrator `g` satisfies
`min 1 t⁻¹ ≤ g t`. -/
theorem proposition_2_2_le {g : ℝ≥0∞ → ℝ≥0∞} (hg : IsEToPCalibrator g) (t : ℝ≥0∞) :
    min 1 t⁻¹ ≤ g t :=
  hg.min_one_inv_le t

/-- **Proposition 2.2, admissibility** [VW21, Proposition 2.2]. The only admissible e-to-p
calibrator is `t ↦ min 1 t⁻¹`. -/
theorem proposition_2_2_minimal_iff {g : ℝ≥0∞ → ℝ≥0∞} :
    Minimal IsEToPCalibrator g ↔ g = fun t ↦ min 1 t⁻¹ := by
  refine ⟨fun hg ↦ ?_, ?_⟩
  · exact le_antisymm (hg.2 proposition_2_2_isEToPCalibrator hg.1.min_one_inv_le)
      hg.1.min_one_inv_le
  · rintro rfl
    exact ⟨proposition_2_2_isEToPCalibrator, fun h hh _ ↦ hh.min_one_inv_le⟩

end Vovk2021EValues
