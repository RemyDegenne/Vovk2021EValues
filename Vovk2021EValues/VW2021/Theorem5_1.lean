/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import LMLExplore.EValues.MultipleTesting.ClosedTesting
public import Vovk2021EValues.ForLMLExplore.EValues.MultipleTesting.ClosedTesting
public import Vovk2021EValues.VW2021.Algorithms

/-!
# Theorem 5.1: the algorithms of Section 5 are family-wise valid

Hypotheses `H k`, `k < K`, are sets of probability measures on a measurable space `Ω`, and `E k` is
an e-variable for `H k`. Outputs `E* k` are family-wise valid [VW21, §5] when some conditional
e-variable `(E_Q)_Q` dominates `E* k` under every `Q ∈ H k`; equivalently, under every probability
measure `Q`, the largest `E* k` over the true hypotheses of `Q` has expectation at most `1`. This is
LMLExplore's `ProbabilityTheory.IsFamilyWiseValid`, and the form with `(E_Q)_Q` is
`ProbabilityTheory.isFamilyWiseValid_iff_exists_le`.

Theorem 5.1 of [VW21] says that Algorithm 1 and Algorithm 2 are family-wise valid; Algorithm 2 under
the assumption that, under every `Q`, the e-variables `E k` of the true hypotheses of `Q` are
sequential in the order of the indices: `E[E_k | E_j, j < k, Q ∈ H j] ≤ 1` for `Q ∈ H k`.

## Main statements

* `Vovk2021EValues.theorem_5_1_algorithm1`: Algorithm 1 is family-wise valid
  [VW21, Theorem 5.1].
* `Vovk2021EValues.theorem_5_1_algorithm2`: Algorithm 2 is family-wise valid for sequential
  e-variables [VW21, Theorem 5.1].

## References

* [VW21] V. Vovk and R. Wang, *E-values: calibration, combination and applications*, Ann. Statist.
  49 (2021), 1736–1754, arXiv:1912.06116v4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Vovk2021EValues

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {K : ℕ} {H : Fin K → Set (Measure Ω)}
  {E : Fin K → Ω → ℝ≥0∞}

/-- **Theorem 5.1, Algorithm 1** [VW21, Theorem 5.1]. For e-variables `E k` for the hypotheses
`H k`, the outputs of Algorithm 1 are family-wise valid. -/
theorem theorem_5_1_algorithm1 (hE : ∀ k, IsEVar (E k) (H k)) :
    IsFamilyWiseValid (fun k ω ↦ algorithm1 (fun i ↦ E i ω) k) H := by
  simp_rw [algorithm1_eq_adjustedEValue]
  exact (isECollection_meanECollection hE).isFamilyWiseValid_adjustedEValue

/-- **Theorem 5.1, Algorithm 2** [VW21, Theorem 5.1]. For measurable `E k` that are, under every
probability measure `P`, sequential e-variables among the true hypotheses of `P` (each `E k` with
`P ∈ H k` is a conditional e-variable given the `E j` with `j < k` and `P ∈ H j`), the outputs of
Algorithm 2 are family-wise valid. -/
theorem theorem_5_1_algorithm2 (hE : ∀ k, Measurable (E k))
    (hseq : ∀ (P : Measure Ω) [IsProbabilityMeasure P], ∀ k ∈ trueNulls H P,
      IsCondEVar (E k)
        (⨆ j ∈ trueNulls H P, ⨆ (_ : j < k), MeasurableSpace.comap (E j) inferInstance) {P}) :
    IsFamilyWiseValid (fun k ω ↦ algorithm2 (fun i ↦ E i ω) k) H :=
  isFamilyWiseValid_prod_min_mul_of_isCondEVar hE hseq

end Vovk2021EValues
