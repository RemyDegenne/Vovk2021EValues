/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import LMLExplore.EValues.Merging

/-!
# Proposition E.5: every e-merging function is dominated by an admissible one

[VW21, §3] calls this "a fundamental fact about admissibility" and proves it in Appendix E
[VW21, Proposition E.5]. The dominating function is an increasing e-merging function, as the paper's
e-merging functions are.

E-merging functions are LMLExplore's `ProbabilityTheory.IsEMerging`, defined through laws and not
required to be monotone; domination compares values at finite arguments.

## Main statements

* `Vovk2021EValues.proposition_E_5`: every e-merging function is dominated by an increasing
  admissible e-merging function [VW21, Proposition E.5].

## References

* [VW21] V. Vovk and R. Wang, *E-values: calibration, combination and applications*, Ann. Statist.
  49 (2021), 1736–1754, arXiv:1912.06116v4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Vovk2021EValues

variable {ι : Type*} [Finite ι] {F : (ι → ℝ≥0∞) → ℝ≥0∞}

/-- **Proposition E.5** [VW21, Proposition E.5]. Every e-merging function is dominated, at finite
arguments, by an increasing admissible e-merging function. -/
theorem proposition_E_5 (hF : IsEMerging F) :
    ∃ G, IsAdmissibleEMerging G ∧ Monotone G ∧
      ∀ e : ι → ℝ≥0, F (fun i ↦ e i) ≤ G (fun i ↦ e i) := by
  have := Fintype.ofFinite ι
  -- A weighted mean `w₀ + ∑ i, w i * e i` dominating `F`, with weights summing to `1`, is
  -- admissible and increasing.
  obtain ⟨w₀, w, hw, hle⟩ := hF.exists_le_add_sum_mul
  refine ⟨fun e ↦ (w₀ : ℝ≥0∞) + ∑ i, (w i : ℝ≥0∞) * e i,
    isAdmissibleEMerging_iff.2 ⟨by fun_prop, w₀, w, hw, fun e ↦ rfl⟩, fun e e' he ↦ ?_, hle⟩
  dsimp only
  gcongr with i
  exact he i

end Vovk2021EValues
