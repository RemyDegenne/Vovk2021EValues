/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import LMLExplore.EValues.Merging.Independent
public import Vovk2021EValues.ForLMLExplore.EValues.Merging

/-!
# Exact merging functions for independent e-values are admissible

A function `F` of e-values that is nondecreasing at finite arguments and whose integral is `1`
against every product of probability measures on `ℝ≥0∞` with expectation `1` is a precise, hence
admissible, merging function for independent e-values [VW21, Proposition 4.1]: shifting factors
with expectations `m i ≤ 1` up by `1 - m i` gives factors with means `1`, and does not decrease
the integral of `F`, by monotonicity.

## Main statements

* `ProbabilityTheory.isIEMerging_of_monotone_of_lintegral_pi_le_one`: a measurable function,
  nondecreasing at finite arguments, with integral at most `1` under the products of laws with
  means `1` is a merging function for independent e-values.
* `ProbabilityTheory.isPreciseIEMerging_of_monotone_of_lintegral_pi_eq_one`: it is precise.
* `ProbabilityTheory.isAdmissibleIEMerging_of_monotone_of_lintegral_pi_eq_one`: it is admissible
  [VW21, Proposition 4.1].

## References

* V. Vovk and R. Wang, *E-values: calibration, combination and applications*, Ann. Statist. 49
  (2021), arXiv:1912.06116v4 [VW21]: Proposition 4.1.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] {F : (ι → ℝ≥0∞) → ℝ≥0∞}

/-- **Functions nondecreasing at finite arguments merge independent e-values when they do so for
the laws with means `1`** [VW21, proof of Proposition 4.1]: a measurable function, nondecreasing
at finite arguments, whose integral is at most `1` against every product of probability measures
on `ℝ≥0∞` with expectation `1` is a merging function for independent e-values. Shifting factors of
expectations `m i ≤ 1` up by `1 - m i` gives factors with means `1`, and does not decrease the
integral. -/
lemma isIEMerging_of_monotone_of_lintegral_pi_le_one (hF : Measurable F)
    (hmono : Monotone fun e : ι → ℝ≥0 ↦ F fun i ↦ e i)
    (h : ∀ (μ : ι → Measure ℝ≥0∞) [∀ i, IsProbabilityMeasure (μ i)], (∀ i, ∫⁻ x, x ∂μ i = 1) →
      ∫⁻ e, F e ∂Measure.pi μ ≤ 1) :
    IsIEMerging F := by
  refine ⟨hF, fun μ _ hμ ↦ ?_⟩
  set c : ι → ℝ≥0∞ := fun i ↦ 1 - ∫⁻ x, x ∂μ i
  have hc (i : ι) : c i ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have hS : Measure.pi μ ∈ mergingNull productLaws :=
    (pi_mem_mergingNull_productLaws_iff μ).2 hμ
  have hfin : ∀ᵐ e ∂Measure.pi μ, ∀ i, e i ≠ ∞ := ae_all_iff.2 fun i ↦
    (isEVar_eval_mergingNull productLaws i).ae_ne_top hS
  have hpi : (Measure.pi μ).map (fun e i ↦ e i + c i) =
      Measure.pi fun i ↦ (μ i).map (· + c i) :=
    Measure.pi_map_pi fun i ↦ (measurable_add_const (c i)).aemeasurable
  refine (lintegral_le_lintegral_map_add hF hmono hfin hc).trans ?_
  rw [hpi]
  refine h _ fun i ↦ ?_
  rw [lintegral_map measurable_id' (by fun_prop : Measurable fun x : ℝ≥0∞ ↦ x + c i),
    lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  exact add_tsub_cancel_of_le (hμ i)

/-- **Exact functions nondecreasing at finite arguments are precise merging functions for
independent e-values** [VW21, Proposition 4.1]. -/
lemma isPreciseIEMerging_of_monotone_of_lintegral_pi_eq_one (hF : Measurable F)
    (hmono : Monotone fun e : ι → ℝ≥0 ↦ F fun i ↦ e i)
    (h : ∀ (μ : ι → Measure ℝ≥0∞) [∀ i, IsProbabilityMeasure (μ i)], (∀ i, ∫⁻ x, x ∂μ i = 1) →
      ∫⁻ e, F e ∂Measure.pi μ = 1) :
    IsPreciseIEMerging F :=
  ⟨isIEMerging_of_monotone_of_lintegral_pi_le_one hF hmono fun μ _ hμ ↦ (h μ hμ).le, h⟩

/-- **Proposition 4.1 of [VW21], independent e-values** [VW21, Proposition 4.1]: a measurable
function, nondecreasing at finite arguments, whose integral is `1` against every product of
probability measures on `ℝ≥0∞` with expectation `1` is an admissible merging function for
independent e-values. -/
lemma isAdmissibleIEMerging_of_monotone_of_lintegral_pi_eq_one (hF : Measurable F)
    (hmono : Monotone fun e : ι → ℝ≥0 ↦ F fun i ↦ e i)
    (h : ∀ (μ : ι → Measure ℝ≥0∞) [∀ i, IsProbabilityMeasure (μ i)], (∀ i, ∫⁻ x, x ∂μ i = 1) →
      ∫⁻ e, F e ∂Measure.pi μ = 1) :
    IsAdmissibleIEMerging F :=
  (isPreciseIEMerging_of_monotone_of_lintegral_pi_eq_one hF hmono h).isAdmissibleIEMerging

end ProbabilityTheory
