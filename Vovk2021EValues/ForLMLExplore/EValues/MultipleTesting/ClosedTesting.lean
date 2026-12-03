/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.MultipleTesting.ClosedTesting
public import Vovk2021EValues.ForLMLExplore.Probability.Martingale.CondEVariable

/-!
# Family-wise validity of the products of sequential e-variables

Complements to LMLExplore's `EValues/MultipleTesting/ClosedTesting.lean`. LMLExplore's
`ProbabilityTheory.isFamilyWiseValid_prod_min_mul` shows that the outputs
`E k * ∏ j, min (E j) 1` of [VW21, Algorithm 2] are family-wise valid when, under every probability
measure, the e-variables of the true nulls are independent. Theorem 5.1 of [VW21] only asks them
to be **sequential**: for hypotheses indexed by a linear order, each e-variable of a true null is a
conditional e-variable given the e-variables of the earlier true nulls. Independent e-variables
are sequential (`ProbabilityTheory.isCondEVar_of_iIndepFun_trueNulls`), so that, for a linear
order on the indices, LMLExplore's result is the special case
`isFamilyWiseValid_prod_min_mul_of_isCondEVar (fun i ↦ (hE i).measurable)
  fun P _ _ hk ↦ isCondEVar_of_iIndepFun_trueNulls hE (hind P) hk`.

## Main statements

* `ProbabilityTheory.isFamilyWiseValid_prod_min_mul_of_isCondEVar`: the outputs of Algorithm 2
  are family-wise valid for sequential e-variables [VW21, Theorem 5.1].
* `ProbabilityTheory.isCondEVar_of_iIndepFun_trueNulls`: independent e-variables are sequential.

## References

* [VW21] V. Vovk and R. Wang, *E-values: calibration, combination and applications*, Ann. Statist.
  49 (2021), 1736–1754, arXiv:1912.06116v4.
-/

@[expose] public section

open MeasureTheory Finset
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] {H : ι → Set (Measure Ω)}
  {E : ι → Ω → ℝ≥0∞}

/-- **The output of [VW21, Algorithm 2] is family-wise valid for sequential e-variables**
[VW21, Theorem 5.1]: if, under every probability measure `P`, each `E k` of a true null of `P` is a
conditional e-variable given the `E j` of the true nulls `j < k`, the e-values `E k` multiplied by
the product `∏ j, min (E j) 1` of all the e-values below one are family-wise valid. Under `P`, the
output of a true null `k` is at most the product of the e-variables of the true nulls, whose
expectation is at most one by the tower property. -/
lemma isFamilyWiseValid_prod_min_mul_of_isCondEVar [LinearOrder ι] (hE : ∀ i, Measurable (E i))
    (hseq : ∀ (P : Measure Ω) [IsProbabilityMeasure P], ∀ k ∈ trueNulls H P,
      IsCondEVar (E k)
        (⨆ j ∈ trueNulls H P, ⨆ (_ : j < k), MeasurableSpace.comap (E j) inferInstance) {P}) :
    IsFamilyWiseValid (fun k ω ↦ (∏ j, min (E j ω) 1) * E k ω) H where
  measurable k := (Finset.measurable_prod _ fun j _ ↦ (hE j).min measurable_const).mul (hE k)
  lintegral_iSup_le_one P _ := by
    calc ∫⁻ ω, ⨆ k ∈ trueNulls H P, (∏ j, min (E j ω) 1) * E k ω ∂P
        ≤ ∫⁻ ω, ∏ j ∈ trueNulls H P, E j ω ∂P := lintegral_mono fun ω ↦ iSup₂_le fun k hk ↦ by
          rw [← prod_erase_mul _ _ hk]
          refine mul_le_mul' ?_ le_rfl
          calc ∏ j, min (E j ω) 1 ≤ ∏ j ∈ (trueNulls H P).erase k, min (E j ω) 1 :=
                prod_le_prod_of_subset_of_le_one (subset_univ _) fun _ _ _ ↦ min_le_right _ _
            _ ≤ ∏ j ∈ (trueNulls H P).erase k, E j ω := prod_le_prod fun _ _ ↦ min_le_left _ _
      _ ≤ P Set.univ := lintegral_finsetProd_le_of_isCondEVar
          (fun k _ ↦ iSup₂_le fun j _ ↦ iSup_le fun _ ↦ (hE j).comap_le) (hseq P)
          (fun i _ j hj hji ↦ (comap_measurable (E j)).mono
            (le_iSup₂_of_le j hj (le_iSup_of_le hji le_rfl)) le_rfl) (Set.mem_singleton P)
      _ = 1 := measure_univ

/-- **Independent e-variables are sequential**: if each `E i` is an e-variable for `H i` and the
e-variables of the true nulls of `P` are independent under `P`, then each of them is a conditional
e-variable under `P` given those of the earlier true nulls. -/
lemma isCondEVar_of_iIndepFun_trueNulls [LinearOrder ι] (hE : ∀ i, IsEVar (E i) (H i))
    {P : Measure Ω} (hind : iIndepFun (fun i : trueNulls H P ↦ E i) P) {k : ι}
    (hk : k ∈ trueNulls H P) :
    IsCondEVar (E k)
      (⨆ j ∈ trueNulls H P, ⨆ (_ : j < k), MeasurableSpace.comap (E j) inferInstance) {P} := by
  have hle (i : trueNulls H P) : MeasurableSpace.comap (E i) inferInstance ≤ mΩ :=
    (hE i).measurable.comap_le
  -- `E k` is independent of the e-variables of the true nulls before `k`
  have h := indep_iSup_of_disjoint hle hind.iIndep
    (S := {⟨k, hk⟩}) (T := {j | (j : ι) < k}) (by simp)
  refine ((hE k).anti_set (Set.singleton_subset_iff.2 (mem_trueNulls.1 hk))).isCondEVar_of_indep
    (iSup₂_le fun j _ ↦ iSup_le fun _ ↦ (hE j).measurable.comap_le)
    (indep_of_indep_of_le_right (indep_of_indep_of_le_left h ?_) ?_)
  · exact le_iSup₂_of_le (⟨k, hk⟩ : trueNulls H P) (Set.mem_singleton _) le_rfl
  · exact iSup₂_le fun j hj ↦ iSup_le fun hjk ↦
      le_iSup₂_of_le (⟨j, hj⟩ : trueNulls H P) (Set.mem_ofPred.2 hjk) le_rfl

end ProbabilityTheory
