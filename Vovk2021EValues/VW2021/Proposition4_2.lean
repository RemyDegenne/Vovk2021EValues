/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import LMLExplore.EValues.Merging.Independent.TwoPoint

/-!
# Proposition 4.2: the product weakly dominates every ie-merging function

An ie-merging function `F` weakly dominates `G` when `F e ≥ G e` for every `e ∈ [1, ∞)^K`
[VW21, §4]. The product `e ↦ e₁ ⋯ e_K` weakly dominates every ie-merging function
[VW21, Proposition 4.2]; the comparison holds on `[1, ∞]^K`.

ie-merging functions are LMLExplore's `ProbabilityTheory.IsIEMerging`, defined through products of
laws and not required to be monotone.

## Main statements

* `Vovk2021EValues.proposition_4_2`: the product weakly dominates every ie-merging function
  [VW21, Proposition 4.2].

## References

* [VW21] V. Vovk and R. Wang, *E-values: calibration, combination and applications*, Ann. Statist.
  49 (2021), 1736–1754, arXiv:1912.06116v4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Vovk2021EValues

variable {ι : Type*} [Fintype ι] {F : (ι → ℝ≥0∞) → ℝ≥0∞}

/-- **Proposition 4.2** [VW21, Proposition 4.2]. The product weakly dominates every ie-merging
function `F`: `F e ≤ ∏ i, e i` whenever every `e i` is at least `1`. -/
theorem proposition_4_2 (hF : IsIEMerging F) (e : ι → ℝ≥0∞) (he : ∀ i, 1 ≤ e i) :
    F e ≤ ∏ i, e i :=
  hF.le_prod he

end Vovk2021EValues
