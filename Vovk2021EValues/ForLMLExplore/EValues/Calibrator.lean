/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import LMLExplore.EValues.Calibrator

/-!
# E-to-p calibration, and the calibrators that attain `x⁻¹`

An e-to-p calibrator turns e-variables into p-variables. The function `t ↦ min 1 t⁻¹` does so on
every space, by Markov's inequality (`ProbabilityTheory.IsEVar.isPVar_inv` and
`ProbabilityTheory.IsPVar.min_one`), and it is below every function `g` that does so on the unit
interval with the Lebesgue measure: the e-variable equal to `t` on a set of measure `min 1 t⁻¹`
and to `0` elsewhere forces `min 1 t⁻¹ ≤ g t` [RW, Proposition 2.4; VW21, Proposition 2.2]. So
`t ↦ min 1 t⁻¹` is the only admissible e-to-p calibrator.

In the other direction, a p-to-e calibrator `f` is at most `x ↦ x⁻¹`, and it attains this bound
at a point `p ∈ (0, 1]` only when it is `p⁻¹ 𝟙[0, p]` away from `0` [VW21, Remark 2.3].

## Main statements

* `ProbabilityTheory.IsEVar.isPVar_min_one_inv`: `min 1 E⁻¹` is a p-variable for every
  e-variable `E` of a null of measures of mass at most one.
* `ProbabilityTheory.min_one_inv_le_of_isPVar_comp`: a function `g` such that `g ∘ E` is a
  p-variable for every e-variable `E` on `[0, 1]` with the Lebesgue measure satisfies
  `min 1 t⁻¹ ≤ g t` [RW, Proposition 2.4; VW21, Proposition 2.2].
* `ProbabilityTheory.IsPToECalibrator.eq_indicator_of_eq_inv`: a p-to-e calibrator `f` with
  `f p = p⁻¹` for some `p ∈ (0, 1]` is `p⁻¹ 𝟙[0, p]` on `(0, ∞]` [VW21, Remark 2.3].

## References

* A. Ramdas and R. Wang, *Hypothesis Testing with E-values*, Foundations and Trends in
  Statistics 1 (2025), arXiv:2410.23614v6 [RW]: Proposition 2.4.
* V. Vovk and R. Wang, *E-values: calibration, combination and applications*, Ann. Statist. 49
  (2021), arXiv:1912.06116v4 [VW21]: Proposition 2.2, Remark 2.3.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {S : Set (Measure Ω)} {E : Ω → ℝ≥0∞}

/-- **E-to-p calibration by `t ↦ min 1 t⁻¹`** [RW, Proposition 2.4; VW21, Proposition 2.2]: for a
null of measures of mass at most one, `min 1 E⁻¹` is a p-variable for every e-variable `E`, by
Markov's inequality. -/
lemma IsEVar.isPVar_min_one_inv (hE : IsEVar E S) (hS : ∀ P ∈ S, P univ ≤ 1) :
    IsPVar (fun ω ↦ min 1 (E ω)⁻¹) S := by
  simpa only [min_comm (1 : ℝ≥0∞)] using hE.isPVar_inv.min_one hS

/-- **`t ↦ min 1 t⁻¹` is below every e-to-p calibrator** [RW, Proposition 2.4;
VW21, Proposition 2.2]: if `g ∘ E` is a p-variable for every e-variable `E` on `[0, 1]` with the
Lebesgue measure, then `min 1 t⁻¹ ≤ g t`. The e-variable equal to `t` on `{x ≤ t⁻¹}`, a set of
measure `min 1 t⁻¹`, and to `0` elsewhere gives `min 1 t⁻¹ ≤ P {g ∘ E ≤ g t} ≤ g t`.

The function `g` need not be antitone, as the e-to-p calibrators of [VW21] are. -/
lemma min_one_inv_le_of_isPVar_comp {g : ℝ≥0∞ → ℝ≥0∞}
    (hg : ∀ E : ℝ → ℝ≥0∞, IsEVar E {volume.restrict (Icc 0 1)} →
      IsPVar (g ∘ E) {volume.restrict (Icc 0 1)}) (t : ℝ≥0∞) :
    min 1 t⁻¹ ≤ g t := by
  set A : Set ℝ := {x | ENNReal.ofReal x ≤ t⁻¹} with hA_def
  have hA : MeasurableSet A := measurableSet_le ENNReal.measurable_ofReal measurable_const
  have hQA : volume.restrict (Icc (0 : ℝ) 1) A = min 1 t⁻¹ := by
    rw [hA_def, volume_restrict_Icc_ofReal_le, min_comm]
  have hE : IsEVar (A.indicator fun _ ↦ t) {volume.restrict (Icc 0 1)} := by
    refine ⟨measurable_const.indicator hA, fun μ hμ ↦ ?_⟩
    rw [mem_singleton_iff.1 hμ, lintegral_indicator_const hA, hQA]
    calc t * min 1 t⁻¹ ≤ t * t⁻¹ := by gcongr; exact min_le_right _ _
      _ ≤ 1 := ENNReal.mul_inv_le_one t
  calc min 1 t⁻¹ = volume.restrict (Icc (0 : ℝ) 1) A := hQA.symm
    _ ≤ volume.restrict (Icc (0 : ℝ) 1) {x | (g ∘ A.indicator fun _ ↦ t) x ≤ g t} :=
        measure_mono fun x hx ↦ by simp [indicator_of_mem hx]
    _ ≤ g t := (hg _ hE).measure_le_le _ rfl _

/-! ### Calibrators that attain `x ↦ x⁻¹` -/

variable {f : ℝ≥0∞ → ℝ≥0∞}

/-- For `a ≤ b ≤ 1`, a calibrator satisfies `a f a + (b - a) f b ≤ ∫₀¹ f ≤ 1`, as `f ≥ f a` on
`[0, a]` and `f ≥ f b` on `(a, b]`. -/
lemma IsPToECalibrator.mul_add_tsub_mul_le_one (hf : IsPToECalibrator f) {a b : ℝ≥0∞}
    (hab : a ≤ b) (hb : b ≤ 1) :
    a * f a + (b - a) * f b ≤ 1 := by
  have hb' : b ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hb
  have ha' : a ≠ ∞ := ne_top_of_le_ne_top hb' hab
  have hab' : a.toReal ≤ b.toReal := ENNReal.toReal_mono hb' hab
  have hmeas := hf.measurable.comp ENNReal.measurable_ofReal
  have h1 : ∫⁻ _ in Icc (0 : ℝ) a.toReal, f a = a * f a := by
    rw [setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_toReal ha', mul_comm]
  have h2 : ∫⁻ _ in Ioc a.toReal b.toReal, f b = (b - a) * f b := by
    rw [setLIntegral_const, Real.volume_Ioc, ← ENNReal.toReal_sub_of_le hab hb',
      ENNReal.ofReal_toReal (ENNReal.sub_ne_top hb'), mul_comm]
  have h_disj : Disjoint (Icc (0 : ℝ) a.toReal) (Ioc a.toReal b.toReal) :=
    disjoint_left.2 fun _ hu hu' ↦ (not_le.2 hu'.1) hu.2
  calc a * f a + (b - a) * f b
      = (∫⁻ _ in Icc (0 : ℝ) a.toReal, f a) + ∫⁻ _ in Ioc a.toReal b.toReal, f b := by
        rw [h1, h2]
    _ ≤ (∫⁻ u in Icc (0 : ℝ) a.toReal, f (ENNReal.ofReal u)) +
        ∫⁻ u in Ioc a.toReal b.toReal, f (ENNReal.ofReal u) :=
        add_le_add
          (setLIntegral_mono hmeas fun u hu ↦ hf.antitone (ENNReal.ofReal_le_of_le_toReal hu.2))
          (setLIntegral_mono hmeas fun u hu ↦ hf.antitone (ENNReal.ofReal_le_of_le_toReal hu.2))
    _ = ∫⁻ u in Icc (0 : ℝ) b.toReal, f (ENNReal.ofReal u) := by
        rw [← lintegral_union measurableSet_Ioc h_disj,
          Icc_union_Ioc_eq_Icc ENNReal.toReal_nonneg hab']
    _ ≤ ∫⁻ u in Icc (0 : ℝ) 1, f (ENNReal.ofReal u) :=
        lintegral_mono_set (Icc_subset_Icc_right (ENNReal.toReal_le_of_le_ofReal zero_le_one
          (by simpa using hb)))
    _ ≤ 1 := hf.lintegral_le_one

/-- **The calibrators that attain `x⁻¹`** [VW21, Remark 2.3]: a calibrator `f` is at most
`x ↦ x⁻¹` (`ProbabilityTheory.IsPToECalibrator.le_inv`), and if `f p = p⁻¹` for some
`p ∈ (0, 1]`, then `f` is `p⁻¹ 𝟙[0, p]` away from `0`: `∫₀¹ f ≥ p f p = 1` leaves no room for `f`
above `p⁻¹` on `(0, p]`, nor above `0` on `(p, 1]`. -/
lemma IsPToECalibrator.eq_indicator_of_eq_inv (hf : IsPToECalibrator f) {p : ℝ≥0∞} (hp0 : p ≠ 0)
    (hp1 : p ≤ 1) (hfp : f p = p⁻¹) {x : ℝ≥0∞} (hx : x ≠ 0) :
    f x = (Iic p).indicator (fun _ ↦ p⁻¹) x := by
  have hp' : p ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hp1
  rcases le_or_gt x p with hxp | hpx
  · rw [indicator_of_mem (show x ∈ Iic p from hxp)]
    refine le_antisymm ?_ (hfp ▸ hf.antitone hxp)
    have hx' : x ≠ ∞ := ne_top_of_le_ne_top hp' hxp
    have h := hf.mul_add_tsub_mul_le_one hxp hp1
    have h1 : x * p⁻¹ + (p - x) * p⁻¹ = 1 := by
      rw [← add_mul, add_tsub_cancel_of_le hxp, ENNReal.mul_inv_cancel hp0 hp']
    rw [hfp, ← h1] at h
    exact (ENNReal.mul_le_mul_iff_right hx hx').1
      ((ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top (ENNReal.sub_ne_top hp')
        (ENNReal.inv_ne_top.2 hp0))).1 h)
  · rw [indicator_of_notMem (show x ∉ Iic p from not_le.2 hpx)]
    rcases le_or_gt x 1 with hx1 | hx1
    · have h := hf.mul_add_tsub_mul_le_one hpx.le hx1
      rw [hfp, ENNReal.mul_inv_cancel hp0 hp'] at h
      have h0 : (x - p) * f x = 0 :=
        nonpos_iff_eq_zero.1 ((ENNReal.add_le_add_iff_left ENNReal.one_ne_top).1
          (by simpa using h))
      exact (mul_eq_zero.1 h0).resolve_left (tsub_pos_of_lt hpx).ne'
    · exact hf.eq_zero_of_one_lt x hx1

end ProbabilityTheory
