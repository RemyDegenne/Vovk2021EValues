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

Let `G ≤ B` be a p-merging function, `B` the Bonferroni function, with `a = G v < B v` at a point
`v` of `[0, 1]^K` whose smallest coordinate is `m`. Then `a < 1` and `a < K m`. With `c = a / K`,
let `u k` be the point with coordinate `k` equal to `c` and the others equal to `1`, so that
`G (u k) ≤ B (u k) ≤ a`. The law with mass `c` at each `u k`, a small mass `ε > 0` at `v` and the
rest at `(1, …, 1)` has super-uniform marginals, as `c + ε ≤ m`, and gives mass `a + ε > a` to
`{G ≤ a}`: `G` is not a p-merging function. The paper puts the mass `ε` at `(m, …, m)` instead of
`v` and uses the monotonicity of `G`, in two cases (`B v < 1` and `B v = 1`); the point `v` itself
needs neither.

## Main statements

* `Vovk2021EValues.isPMerging_bonferroni`: the Bonferroni function is a p-merging function
  [VW21, Proposition 6.1].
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

/-- The Bonferroni function is a p-merging function [VW21, Proposition 6.1], by Bonferroni's
inequality (`Vovk2021EValues.isPVar_card_mul_iInf`) for the coordinates. -/
lemma isPMerging_bonferroni {ι : Type*} [Fintype ι] [Nonempty ι] :
    IsPMerging (bonferroni (ι := ι)) :=
  (isPVar_card_mul_iInf (isPVar_apply_pMergingNull (ι := ι))).min_one fun μ hμ ↦ by
    have := hμ.1
    exact prob_le_one

/-- The law of the admissibility argument [VW21, proof of Proposition 6.1]: mass `c` at each point
with coordinate `k` equal to `c` and the others equal to `1`, mass `ε` at `v`, and the rest at
`(1, …, 1)`. It is a joint law of p-values when `c + ε` is at most every coordinate of
`v ∈ [0, 1]^ι`. The paper puts the mass `ε` at the point `(m, …, m)`, with `m` the smallest
coordinate of `v`. -/
lemma sum_dirac_update_mem_pMergingNull {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {v : ι → ℝ≥0∞} (hv : ∀ i, v i ≤ 1) {c ε : ℝ≥0∞} (hcε : ∀ i, c + ε ≤ v i)
    (h_one : (Fintype.card ι : ℝ≥0∞) * c + ε ≤ 1) :
    ∑ k, c • Measure.dirac (Function.update (1 : ι → ℝ≥0∞) k c) + ε • Measure.dirac v +
      (1 - ((Fintype.card ι : ℝ≥0∞) * c + ε)) • Measure.dirac 1 ∈ pMergingNull ι := by
  set u : ι → ι → ℝ≥0∞ := fun k ↦ Function.update (1 : ι → ℝ≥0∞) k c
  have hcv : ∀ i, c ≤ v i := fun i ↦ le_self_add.trans (hcε i)
  have hu1 : ∀ k i, u k i ≤ 1 := by
    intro k i
    rcases eq_or_ne i k with rfl | hik
    · simpa [u] using (hcv i).trans (hv i)
    · simp [u, Function.update_of_ne hik]
  have h_prob : IsProbabilityMeasure (∑ k, c • Measure.dirac (u k) + ε • Measure.dirac v +
      (1 - ((Fintype.card ι : ℝ≥0∞) * c + ε)) • Measure.dirac 1) := by
    constructor
    simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, add_tsub_cancel_of_le h_one]
  refine ⟨h_prob, ?_, fun i ↦ mem_superUniformNull.2 ⟨inferInstance, fun α ↦ ?_⟩⟩
  · rw [ae_iff]
    simp [Measure.dirac_apply, hu1, hv, u]
  rw [Measure.map_apply (measurable_pi_apply i) measurableSet_Iic]
  rcases le_or_gt 1 α with hα | hα
  · exact prob_le_one.trans hα
  set s := (fun p : ι → ℝ≥0∞ ↦ p i) ⁻¹' Set.Iic α
  -- Below `1`, only the mass `c` at `u i` and the mass `ε` at `v` can lie in `s`.
  have h_one : Measure.dirac (1 : ι → ℝ≥0∞) s = 0 := by
    rw [Measure.dirac_apply, Set.indicator_of_notMem (by simpa [s] using hα)]
  have h_sum : ∑ k, c * Measure.dirac (u k) s = c * Measure.dirac (u i) s := by
    refine Finset.sum_eq_single i (fun k _ hki ↦ ?_) (by simp)
    rw [Measure.dirac_apply, Set.indicator_of_notMem, mul_zero]
    simpa [s, u, Function.update_of_ne hki.symm] using hα
  simp only [add_apply, smul_apply, smul_eq_mul, sum_apply, h_one, mul_zero, add_zero]
  rw [h_sum]
  by_cases hvα : v i ≤ α
  · calc c * Measure.dirac (u i) s + ε * Measure.dirac v s ≤ c * 1 + ε * 1 := by
          gcongr <;> exact prob_le_one
      _ ≤ α := by simpa using (hcε i).trans hvα
  rw [Measure.dirac_apply v, Set.indicator_of_notMem (by simpa [s] using hvα), mul_zero, add_zero]
  by_cases hcα : c ≤ α
  · exact (mul_le_of_le_one_right' prob_le_one).trans hcα
  · rw [Measure.dirac_apply, Set.indicator_of_notMem (by simpa [s, u] using hcα), mul_zero]
    exact zero_le

/-- **Proposition 6.1** [VW21, Proposition 6.1]. The Bonferroni p-merging function is admissible. -/
theorem proposition_6_1 {ι : Type*} [Fintype ι] [Nonempty ι] :
    IsAdmissiblePMerging (bonferroni (ι := ι)) := by
  classical
  refine ⟨isPMerging_bonferroni, fun G hG hGB v hv ↦ ?_⟩
  refine le_antisymm (hGB v hv) (not_lt.1 fun hlt ↦ ?_)
  set K : ℝ≥0∞ := (Fintype.card ι : ℝ≥0∞)
  set a := G v
  set m := ⨅ i, v i
  have hK0 : K ≠ 0 := by simp [K]
  have hKtop : K ≠ ∞ := by simp [K]
  have ha1 : a < 1 := hlt.trans_le (min_le_right _ _)
  set c := a / K with hc_def
  have hcm : c < m := by
    rw [hc_def, ENNReal.div_lt_iff (.inl hK0) (.inl hKtop), mul_comm]
    exact hlt.trans_le (min_le_left _ _)
  have hKc : K * c = a := ENNReal.mul_div_cancel hK0 hKtop
  set ε := min (m - c) (1 - a)
  have hε0 : ε ≠ 0 := (lt_min (tsub_pos_of_lt hcm) (tsub_pos_of_lt ha1)).ne'
  have hcε : ∀ i, c + ε ≤ v i := fun i ↦
    ((add_le_add le_rfl (min_le_left _ _)).trans (add_tsub_cancel_of_le hcm.le).le).trans
      (iInf_le _ i)
  have haε : K * c + ε ≤ 1 :=
    hKc ▸ (add_le_add le_rfl (min_le_right _ _)).trans (add_tsub_cancel_of_le ha1.le).le
  set u : ι → ι → ℝ≥0∞ := fun k ↦ Function.update 1 k c
  set μ : Measure (ι → ℝ≥0∞) := ∑ k, c • Measure.dirac (u k) + ε • Measure.dirac v +
    (1 - (K * c + ε)) • Measure.dirac 1
  have hμ : μ ∈ pMergingNull ι := sum_dirac_update_mem_pMergingNull hv hcε haε
  -- `G ≤ B ≤ K c = a` at the points `u k`, and `G v = a`: `μ` gives mass `a + ε` to `{G ≤ a}`.
  have hGu : ∀ k, G (u k) ≤ a := fun k ↦ by
    have hu1 : ∀ i, u k i ≤ 1 := fun i ↦ by
      rcases eq_or_ne i k with rfl | hik
      · simpa [u] using (le_self_add.trans (hcε i)).trans (hv i)
      · simp [u, Function.update_of_ne hik]
    refine (hGB _ hu1).trans <| (min_le_left _ _).trans ?_
    calc K * ⨅ i, u k i ≤ K * u k k := by gcongr; exact iInf_le _ k
      _ = a := by simpa [u] using hKc
  have h_ge : a + ε ≤ μ {p | G p ≤ a} := by
    have hs : ∀ k, Measure.dirac (u k) {p | G p ≤ a} = 1 :=
      fun k ↦ Measure.dirac_apply_of_mem (hGu k)
    have hsv : Measure.dirac v {p | G p ≤ a} = 1 :=
      Measure.dirac_apply_of_mem (show G v ≤ a from le_rfl)
    calc a + ε = ∑ k, c * Measure.dirac (u k) {p | G p ≤ a} +
          ε * Measure.dirac v {p | G p ≤ a} := by
          simp only [hs, hsv, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          exact congrArg (· + ε) hKc.symm
      _ ≤ μ {p | G p ≤ a} := by
        simp only [μ, add_apply, smul_apply, smul_eq_mul, sum_apply]
        exact le_self_add
  exact (ENNReal.lt_add_right (ha1.trans ENNReal.one_lt_top).ne hε0).not_ge
    (h_ge.trans (hG.measure_le_le μ hμ a))

end Vovk2021EValues
