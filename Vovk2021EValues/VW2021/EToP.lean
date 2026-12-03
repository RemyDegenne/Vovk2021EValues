/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Vovk2021EValues.ForLMLExplore.EValues.Calibrator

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

## Main statements

* `Vovk2021EValues.isEToPCalibrator_iff`: the e-to-p calibrators are the antitone functions with
  values in `[0, 1]` that are at least `t ↦ min 1 t⁻¹` [VW21, Proposition 2.2]. It is enough that
  `g ∘ E` be a p-variable for the e-variables `E` on `[0, 1]` with the Lebesgue measure
  (`Vovk2021EValues.isEToPCalibrator_iff_isPVar_comp`).

## References

* [VW21] V. Vovk and R. Wang, *E-values: calibration, combination and applications*, Ann. Statist.
  49 (2021), 1736–1754, arXiv:1912.06116v4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Vovk2021EValues

/-- An **e-to-p calibrator** [VW21, §2]: an antitone `g : ℝ≥0∞ → ℝ≥0∞` with values in `[0, 1]`
such that `g ∘ E` is a p-variable for every e-variable `E` on every probability space. -/
def IsEToPCalibrator (g : ℝ≥0∞ → ℝ≥0∞) : Prop :=
  Antitone g ∧ (∀ t, g t ≤ 1) ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q] (E : Ω → ℝ≥0∞),
      IsEVar E {Q} → IsPVar (g ∘ E) {Q}

namespace IsEToPCalibrator

variable {g : ℝ≥0∞ → ℝ≥0∞}

lemma antitone (hg : IsEToPCalibrator g) : Antitone g := hg.1

lemma le_one (hg : IsEToPCalibrator g) (t : ℝ≥0∞) : g t ≤ 1 := hg.2.1 t

lemma measurable (hg : IsEToPCalibrator g) : Measurable g := hg.antitone.measurable

/-- An e-to-p calibrator turns every e-variable of a probability space into a p-variable. -/
lemma isPVar_comp (hg : IsEToPCalibrator g) {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {E : Ω → ℝ≥0∞} (hE : IsEVar E {Q}) : IsPVar (g ∘ E) {Q} :=
  hg.2.2 Ω Q E hE

/-- An e-to-p calibrator is at least `t ↦ min 1 t⁻¹` [VW21, Proposition 2.2]. -/
lemma min_one_inv_le (hg : IsEToPCalibrator g) (t : ℝ≥0∞) : min 1 t⁻¹ ≤ g t :=
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  min_one_inv_le_of_isPVar_comp (fun _ hE ↦ hg.isPVar_comp hE) t

end IsEToPCalibrator

/-- **The e-to-p calibrators** [VW21, Proposition 2.2]: an antitone function `g` with values in
`[0, 1]` is an e-to-p calibrator exactly when `min 1 t⁻¹ ≤ g t` for every `t`. -/
lemma isEToPCalibrator_iff {g : ℝ≥0∞ → ℝ≥0∞} :
    IsEToPCalibrator g ↔ Antitone g ∧ (∀ t, g t ≤ 1) ∧ ∀ t, min 1 t⁻¹ ≤ g t := by
  refine ⟨fun hg ↦ ⟨hg.antitone, hg.le_one, hg.min_one_inv_le⟩,
    fun ⟨hanti, hle, hmin⟩ ↦ ⟨hanti, hle, fun Ω _ Q _ E hE ↦ ?_⟩⟩
  exact (hE.isPVar_min_one_inv (by simp)).mono (hanti.measurable.comp hE.measurable)
    (Filter.Eventually.of_forall fun ω ↦ hmin (E ω))

/-- It is enough to test an e-to-p calibrator on the unit interval: an antitone function `g` with
values in `[0, 1]` is an e-to-p calibrator exactly when `g ∘ E` is a p-variable for every
e-variable `E` on `[0, 1]` with the Lebesgue measure. -/
lemma isEToPCalibrator_iff_isPVar_comp {g : ℝ≥0∞ → ℝ≥0∞} :
    IsEToPCalibrator g ↔ Antitone g ∧ (∀ t, g t ≤ 1) ∧
      ∀ E : ℝ → ℝ≥0∞, IsEVar E {volume.restrict (Icc 0 1)} →
        IsPVar (g ∘ E) {volume.restrict (Icc 0 1)} := by
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  refine ⟨fun hg ↦ ⟨hg.antitone, hg.le_one, fun _ hE ↦ hg.isPVar_comp hE⟩,
    fun ⟨hanti, hle, h⟩ ↦ isEToPCalibrator_iff.2 ⟨hanti, hle, min_one_inv_le_of_isPVar_comp h⟩⟩

end Vovk2021EValues
