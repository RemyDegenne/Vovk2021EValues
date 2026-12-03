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
  sorry

end Vovk2021EValues
