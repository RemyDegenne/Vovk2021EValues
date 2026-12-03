/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Vovk2021EValues.VW2021.PMerging

/-!
# Proposition 6.1: the Bonferroni p-merging function is admissible

The Bonferroni function `p ↦ min (K * min_i p i) 1` is a p-merging function, by the union bound,
and no p-merging function strictly dominates it [VW21, Proposition 6.1]. Here p-merging functions
need not be increasing (`Vovk2021EValues.IsPMerging`), so that the statement is stronger
than the paper's, which compares with increasing p-merging functions only.

## Main statements

* `Vovk2021EValues.proposition_6_1`: the Bonferroni p-merging function is admissible
  [VW21, Proposition 6.1].

## References

* [VW21] V. Vovk and R. Wang, *E-values: calibration, combination and applications*, Ann. Statist.
  49 (2021), 1736–1754, arXiv:1912.06116v4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Vovk2021EValues

/-- **Proposition 6.1** [VW21, Proposition 6.1]. The Bonferroni p-merging function is admissible. -/
theorem proposition_6_1 {ι : Type*} [Fintype ι] [Nonempty ι] :
    IsAdmissiblePMerging (bonferroni (ι := ι)) := by
  sorry

end Vovk2021EValues
