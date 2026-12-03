/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import LMLExplore.EValues.Merging

/-!
# Proposition 3.1: the arithmetic mean essentially dominates symmetric e-merging functions

An e-merging function `F` essentially dominates `G` when `F e ≥ G e` wherever `G e > 1`
[VW21, §3]. The arithmetic mean `M_K` essentially dominates every symmetric e-merging function
[VW21, Proposition 3.1]: `G e ≤ M_K e` wherever `G e > 1`.

E-merging functions are LMLExplore's `ProbabilityTheory.IsEMerging`, defined through the joint laws
of the e-values and not required to be monotone; symmetry and the comparison are at finite
arguments.

## Main statements

* `Vovk2021EValues.proposition_3_1`: the arithmetic mean essentially dominates every
  symmetric e-merging function [VW21, Proposition 3.1].

## References

* [VW21] V. Vovk and R. Wang, *E-values: calibration, combination and applications*, Ann. Statist.
  49 (2021), 1736–1754, arXiv:1912.06116v4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Vovk2021EValues

variable {ι : Type*} [Fintype ι] {F : (ι → ℝ≥0∞) → ℝ≥0∞}

/-- **Proposition 3.1** [VW21, Proposition 3.1]. The arithmetic mean essentially dominates every
symmetric e-merging function `F`: at every finite `e` with `1 < F e`, `F e ≤ (∑ i, e i) / K`. -/
theorem proposition_3_1 (hF : IsEMerging F)
    (hsymm : ∀ (σ : Equiv.Perm ι) (e : ι → ℝ≥0), F (fun i ↦ e (σ i)) = F (fun i ↦ e i))
    (e : ι → ℝ≥0) (he : 1 < F (fun i ↦ e i)) :
    F (fun i ↦ e i) ≤ (∑ i, (e i : ℝ≥0∞)) / Fintype.card ι :=
  hF.le_sum_div_card_of_symmetric hsymm he

end Vovk2021EValues
