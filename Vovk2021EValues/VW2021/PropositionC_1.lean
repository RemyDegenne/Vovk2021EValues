/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import LMLExplore.EValues.Merging.Independent.TwoPoint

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

/-- The function equal to a measurable `F` at the points with finite coordinates and to `∞`
elsewhere is measurable. -/
private lemma measurable_ite_forall_ne_top (hF : Measurable F) :
    Measurable fun e : ι → ℝ≥0∞ ↦ if ∀ i, e i ≠ ∞ then F e else ∞ := by
  refine Measurable.ite ?_ hF measurable_const
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i ↦
    (measurableSet_singleton ∞).compl.preimage (measurable_pi_apply i)

/-- The function equal to `F` at the points with finite coordinates and to `∞` elsewhere
dominates `F`. -/
private lemma le_ite_forall_ne_top (F : (ι → ℝ≥0∞) → ℝ≥0∞) :
    F ≤ fun e ↦ if ∀ i, e i ≠ ∞ then F e else ∞ := fun e ↦ by
  dsimp only
  split_ifs <;> simp

/-- **Proposition C.1** [VW21, Proposition C.1]. For an e-merging function `F`, the function `F'`
equal to `F` at the points with finite coordinates and to `∞` elsewhere is an e-merging function
that dominates `F`, and neither `F` nor `F'` takes the value `∞` at finite arguments. -/
theorem proposition_C_1 (hF : IsEMerging F) :
    IsEMerging (fun e ↦ if ∀ i, e i ≠ ∞ then F e else ∞) ∧
      F ≤ (fun e ↦ if ∀ i, e i ≠ ∞ then F e else ∞) ∧
      ∀ e : ι → ℝ≥0, F (fun i ↦ e i) ≠ ∞ ∧
        (fun e ↦ if ∀ i, e i ≠ ∞ then F e else ∞) (fun i ↦ (e i : ℝ≥0∞)) ≠ ∞ := by
  have hfin (e : ι → ℝ≥0) : ∀ i, (e i : ℝ≥0∞) ≠ ∞ := fun _ ↦ ENNReal.coe_ne_top
  -- `F'` agrees with `F` at finite arguments, where `F` is finite (LMLExplore's
  -- `IsEMerging.lt_top`), and the values at infinite arguments do not matter
  -- (`IsEMerging.of_le`).
  refine ⟨hF.of_le (measurable_ite_forall_ne_top hF.measurable) fun e ↦ by simp [hfin e],
    le_ite_forall_ne_top F, fun e ↦ ⟨(hF.lt_top e).ne, ?_⟩⟩
  simpa [hfin e] using (hF.lt_top e).ne

/-- **Proposition C.1, independent e-values** [VW21, Proposition C.1]. For an ie-merging function
`F`, the function `F'` equal to `F` at the points with finite coordinates and to `∞` elsewhere is an
ie-merging function that dominates `F`, and neither `F` nor `F'` takes the value `∞` at finite
arguments. -/
theorem proposition_C_1_ie (hF : IsIEMerging F) :
    IsIEMerging (fun e ↦ if ∀ i, e i ≠ ∞ then F e else ∞) ∧
      F ≤ (fun e ↦ if ∀ i, e i ≠ ∞ then F e else ∞) ∧
      ∀ e : ι → ℝ≥0, F (fun i ↦ e i) ≠ ∞ ∧
        (fun e ↦ if ∀ i, e i ≠ ∞ then F e else ∞) (fun i ↦ (e i : ℝ≥0∞)) ≠ ∞ := by
  have hfin (e : ι → ℝ≥0) : ∀ i, (e i : ℝ≥0∞) ≠ ∞ := fun _ ↦ ENNReal.coe_ne_top
  -- `F` is at most `∏ i, max 1 (e i)` (LMLExplore's `IsIEMerging.le_prod_max_one`), which is
  -- finite at finite arguments.
  have hlt (e : ι → ℝ≥0) : F (fun i ↦ e i) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.prod_ne_top fun i _ ↦ max_ne_top ENNReal.one_ne_top (hfin e i))
      (hF.le_prod_max_one _)
  refine ⟨hF.of_le (measurable_ite_forall_ne_top hF.measurable) fun e ↦ by simp [hfin e],
    le_ite_forall_ne_top F, fun e ↦ ⟨hlt e, ?_⟩⟩
  simpa [hfin e] using hlt e

end Vovk2021EValues
