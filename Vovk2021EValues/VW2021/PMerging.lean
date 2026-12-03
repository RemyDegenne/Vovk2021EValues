/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import LMLExplore.EValues.Null.SuperUniform

/-!
# P-merging functions

A p-merging function of `K` p-values [VW21, §6] is a function `F : [0, 1]^K → [0, 1]` such that
`F (P₁, …, P_K)` is a p-variable whenever `P₁, …, P_K` are p-variables, with no assumption on
their dependence. As LMLExplore does for e-merging functions (`ProbabilityTheory.IsEMerging`), it
is defined here through laws: `F` is a p-variable for the null `pMergingNull ι` of the probability
measures on `[0, 1]^ι` whose marginals are super-uniform (`ProbabilityTheory.superUniformNull`),
the joint laws of `[0, 1]`-valued p-variables. Monotonicity is not required: the paper asks for
increasing functions, so that admissibility here, among all p-merging functions, is the stronger
property. Domination and admissibility compare values on `[0, 1]^ι` only.

## Main definitions

* `Vovk2021EValues.pMergingNull ι`: the joint laws of `[0, 1]`-valued p-values.
* `Vovk2021EValues.IsPMerging F`: `F` is a p-merging function [VW21, §6].
* `Vovk2021EValues.IsAdmissiblePMerging F`: `F` is a p-merging function that no p-merging
  function strictly dominates on `[0, 1]^ι` [VW21, §6].
* `Vovk2021EValues.bonferroni`: the Bonferroni p-merging function
  `p ↦ min (K * min_i p i) 1` [VW21, (17)].

## Main statements

* `Vovk2021EValues.isPVar_apply_pMergingNull`: the coordinates are p-variables for the joint laws
  of p-values.
* `Vovk2021EValues.isPVar_card_mul_iInf`: Bonferroni's inequality, `K` times the smallest of `K`
  p-variables is a p-variable, whatever their dependence.

## References

* [VW21] V. Vovk and R. Wang, *E-values: calibration, combination and applications*, Ann. Statist.
  49 (2021), 1736–1754, arXiv:1912.06116v4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Vovk2021EValues

variable (ι : Type*)

/-- The **null of the joint laws of p-values** indexed by `ι`: the probability measures on
`ι → ℝ≥0∞`, concentrated on `[0, 1]^ι`, whose marginals are super-uniform. -/
def pMergingNull : Set (Measure (ι → ℝ≥0∞)) :=
  {μ | IsProbabilityMeasure μ ∧ (∀ᵐ p ∂μ, ∀ i, p i ≤ 1) ∧
    ∀ i, μ.map (fun p ↦ p i) ∈ superUniformNull}

variable {ι}

/-- The coordinates are p-variables for the joint laws of p-values. -/
lemma isPVar_apply_pMergingNull (i : ι) :
    IsPVar (fun p : ι → ℝ≥0∞ ↦ p i) (pMergingNull ι) where
  measurable := measurable_pi_apply i
  measure_le_le μ hμ α := by
    have h := measure_Iic_le_of_mem_superUniformNull (hμ.2.2 i) α
    rwa [Measure.map_apply (measurable_pi_apply i) measurableSet_Iic] at h

/-- A **p-merging function** [VW21, §6]: a measurable `F` that is a p-variable for the joint laws of
`[0, 1]`-valued p-values, so that `F (P₁, …, P_K)` is a p-variable for all p-variables `P i`. -/
def IsPMerging (F : (ι → ℝ≥0∞) → ℝ≥0∞) : Prop :=
  IsPVar F (pMergingNull ι)

/-- An **admissible p-merging function** [VW21, §6]: a p-merging function `F` such that every
p-merging function `G ≤ F` on `[0, 1]^ι` equals `F` there (for p-values, smaller dominates). -/
def IsAdmissiblePMerging (F : (ι → ℝ≥0∞) → ℝ≥0∞) : Prop :=
  IsPMerging F ∧ ∀ G : (ι → ℝ≥0∞) → ℝ≥0∞, IsPMerging G →
    (∀ p : ι → ℝ≥0∞, (∀ i, p i ≤ 1) → G p ≤ F p) → ∀ p : ι → ℝ≥0∞, (∀ i, p i ≤ 1) → G p = F p

variable [Fintype ι]

/-- The **Bonferroni p-merging function** [VW21, (17)]: `p ↦ min (K * min_i p i) 1`, with `K` the
number of p-values. -/
noncomputable def bonferroni (p : ι → ℝ≥0∞) : ℝ≥0∞ :=
  min ((Fintype.card ι : ℝ≥0∞) * ⨅ i, p i) 1

/-- **Bonferroni's inequality**: `K` times the smallest of `K` p-variables is a p-variable, whatever
their dependence, by the union bound. It extends `ProbabilityTheory.IsPVar.two_mul_min` from two
p-variables to finitely many. -/
lemma isPVar_card_mul_iInf [Nonempty ι] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {S : Set (Measure Ω)} {p : ι → Ω → ℝ≥0∞} (hp : ∀ i, IsPVar (p i) S) :
    IsPVar (fun ω ↦ (Fintype.card ι : ℝ≥0∞) * ⨅ i, p i ω) S where
  measurable := by
    have := fun i ↦ (hp i).measurable
    fun_prop
  measure_le_le P hP α := by
    have hK : (Fintype.card ι : ℝ≥0∞) ≠ 0 := by simp
    have h_sub : {ω | (Fintype.card ι : ℝ≥0∞) * ⨅ i, p i ω ≤ α} ⊆
        ⋃ i, {ω | p i ω ≤ α / Fintype.card ι} := by
      intro ω hω
      obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := fun i ↦ p i ω)
      refine Set.mem_iUnion.2 ⟨i, ?_⟩
      rw [Set.mem_ofPred_eq, hi, ENNReal.le_div_iff_mul_le (.inl hK) (.inl (by simp)), mul_comm]
      exact hω
    calc P {ω | (Fintype.card ι : ℝ≥0∞) * ⨅ i, p i ω ≤ α}
        ≤ ∑ i, P {ω | p i ω ≤ α / Fintype.card ι} :=
          (measure_mono h_sub).trans (measure_iUnion_fintype_le P _)
      _ ≤ ∑ _i : ι, α / Fintype.card ι :=
          Finset.sum_le_sum fun i _ ↦ (hp i).measure_le_le P hP _
      _ = α := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ENNReal.mul_div_cancel hK (by simp)]

end Vovk2021EValues
