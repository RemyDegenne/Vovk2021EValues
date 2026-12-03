/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import LMLExplore.EValues.Merging.Independent
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Remark 4.3: the mixtures of the U-statistics are not a complete class

The function `f(e₁, e₂) = ½ (e₁/(1 + e₁) + e₂/(1 + e₂)) (1 + e₁e₂)` is an admissible ie-merging
function that is not a convex mixture of the U-statistics, so these mixtures do not form a
complete class of ie-merging functions [VW21, Remark 4.3].

The paper derives the admissibility from Proposition 4.1: for independent `E₁, E₂` with means `1`,
`E[E₁/(1 + E₁) (1 + E₁E₂)] = E[E₁/(1 + E₁) (1 + E₁)] = 1`, and symmetrically. Here the integral of
`f` against a product of laws `ν₀ ⊗ ν₁` on `ℝ≥0∞` is computed for all laws
(`Vovk2021EValues.lintegral_remark43Merging_pi`): it is at most `1` when the means are at most `1`,
and `1` when they are `1`, so `f` is a precise merging function for independent e-values, hence
admissible. Monotonicity is not needed for this, though `f` is nondecreasing at finite arguments
(`Vovk2021EValues.monotone_remark43Merging`), as the paper's merging functions are.

Along the axis `e₂ = 0`, `f(x, 0) = x / (2 (1 + x))` is not affine in `x`, while every mixture
`w₀ + w₁ (e₁ + e₂)/2 + w₂ e₁e₂` of the U-statistics is: `f` differs from all of them, whatever the
weights, at one of the points `(0, 0)`, `(1, 0)` and `(2, 0)`. As `f` is admissible, no mixture of
the U-statistics with total weight at most `1` dominates it.

## Main definitions

* `Vovk2021EValues.remark43Merging`: the function `f` of [VW21, Remark 4.3].

## Main statements

* `Vovk2021EValues.isPreciseIEMerging_remark43Merging`,
  `Vovk2021EValues.isAdmissibleIEMerging_remark43Merging`: `f` is a precise, hence admissible,
  merging function for independent e-values [VW21, Remark 4.3].
* `Vovk2021EValues.remark43Merging_ne_sum_mul_uStatistic`: `f` is not a mixture of the
  U-statistics [VW21, Remark 4.3].
* `Vovk2021EValues.exists_isAdmissibleIEMerging_not_le_sum_mul_uStatistic`: the convex mixtures of
  the U-statistics do not form a complete class of ie-merging functions [VW21, Remark 4.3].

## References

* [VW21] V. Vovk and R. Wang, *E-values: calibration, combination and applications*, Ann. Statist.
  49 (2021), 1736–1754, arXiv:1912.06116v4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Vovk2021EValues

/-- The ie-merging function of [VW21, Remark 4.3]:
`f(e₁, e₂) = ½ (e₁/(1 + e₁) + e₂/(1 + e₂)) (1 + e₁e₂)`. It is a precise, hence admissible, merging
function for independent e-values (`Vovk2021EValues.isAdmissibleIEMerging_remark43Merging`), and not
a mixture of the U-statistics (`Vovk2021EValues.remark43Merging_ne_sum_mul_uStatistic`). -/
noncomputable def remark43Merging (e : Fin 2 → ℝ≥0∞) : ℝ≥0∞ :=
  2⁻¹ * (e 0 / (1 + e 0) + e 1 / (1 + e 1)) * (1 + e 0 * e 1)

@[fun_prop]
lemma measurable_remark43Merging : Measurable remark43Merging := by
  unfold remark43Merging
  fun_prop

/-- `x / (1 + x) * (1 + x) ≤ x`, with equality for finite `x`; at `x = ∞` the left side is `0`. -/
private lemma div_one_add_mul_le (x : ℝ≥0∞) : x / (1 + x) * (1 + x) ≤ x := by
  rcases eq_or_ne x ∞ with rfl | hx
  · exact le_top
  · rw [ENNReal.div_mul_cancel (by simp) (by simp [hx])]

private lemma div_one_add_mul_eq {x : ℝ≥0∞} (hx : x ≠ ∞) : x / (1 + x) * (1 + x) = x :=
  ENNReal.div_mul_cancel (by simp) (by simp [hx])

/-- For a measure `ν` on `ℝ≥0∞` and `m ≤ 1`,
`∫ x/(1+x) dν + m ∫ x²/(1+x) dν ≤ ∫ x dν`. -/
private lemma lintegral_add_mul_le (ν : Measure ℝ≥0∞) {m : ℝ≥0∞} (hm : m ≤ 1) :
    ∫⁻ x, x / (1 + x) ∂ν + (∫⁻ x, x / (1 + x) * x ∂ν) * m ≤ ∫⁻ x, x ∂ν :=
  calc ∫⁻ x, x / (1 + x) ∂ν + (∫⁻ x, x / (1 + x) * x ∂ν) * m
      ≤ ∫⁻ x, x / (1 + x) ∂ν + ∫⁻ x, x / (1 + x) * x ∂ν := by
        gcongr
        exact mul_le_of_le_one_right' hm
    _ = ∫⁻ x, x / (1 + x) * (1 + x) ∂ν := by
        rw [← lintegral_add_left (by fun_prop)]
        congr 1
        ext x
        ring
    _ ≤ ∫⁻ x, x ∂ν := lintegral_mono div_one_add_mul_le

/-- For a measure `ν` on `ℝ≥0∞` with finite mean, `∫ x/(1+x) dν + ∫ x²/(1+x) dν = ∫ x dν`. -/
private lemma lintegral_add_eq (ν : Measure ℝ≥0∞) (hν : ∫⁻ x, x ∂ν ≠ ∞) :
    ∫⁻ x, x / (1 + x) ∂ν + ∫⁻ x, x / (1 + x) * x ∂ν = ∫⁻ x, x ∂ν := by
  rw [← lintegral_add_left (by fun_prop)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_lt_top measurable_id hν] with x hx
  rw [← mul_one_add]
  exact div_one_add_mul_eq hx.ne

/-- The integral of `f (e 0) * g (e 1)` against a product of two probability measures. -/
private lemma lintegral_mul_pi (ν : Fin 2 → Measure ℝ≥0∞) [∀ i, IsProbabilityMeasure (ν i)]
    {f g : ℝ≥0∞ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ e, f (e 0) * g (e 1) ∂Measure.pi ν = (∫⁻ x, f x ∂ν 0) * ∫⁻ y, g y ∂ν 1 := by
  have h := TauCeti.lintegral_fintype_prod_eq_prod ν (f := ![f, g])
    fun i ↦ by fin_cases i <;> simpa
  simpa [Fin.prod_univ_two] using h

/-- **The integral of the function of Remark 4.3 against a product of laws**: for probability
measures `ν 0` and `ν 1` on `ℝ≥0∞` with means `m₀` and `m₁`, it is
`½ (∫ x/(1+x) dν₀ + m₁ ∫ x²/(1+x) dν₀ + ∫ y/(1+y) dν₁ + m₀ ∫ y²/(1+y) dν₁)`. -/
lemma lintegral_remark43Merging_pi (ν : Fin 2 → Measure ℝ≥0∞) [∀ i, IsProbabilityMeasure (ν i)] :
    ∫⁻ e, remark43Merging e ∂Measure.pi ν =
      2⁻¹ * ((∫⁻ x, x / (1 + x) ∂ν 0 + (∫⁻ x, x / (1 + x) * x ∂ν 0) * ∫⁻ y, y ∂ν 1) +
        (∫⁻ y, y / (1 + y) ∂ν 1 + (∫⁻ x, x ∂ν 0) * ∫⁻ y, y / (1 + y) * y ∂ν 1)) := by
  have hf : remark43Merging = fun e ↦ 2⁻¹ * ((e 0 / (1 + e 0) + (e 0 / (1 + e 0) * e 0) * e 1) +
      (e 1 / (1 + e 1) + e 0 * (e 1 / (1 + e 1) * e 1))) := by
    ext e
    rw [remark43Merging]
    ring
  have h0 (f : ℝ≥0∞ → ℝ≥0∞) (hf : Measurable f) :
      ∫⁻ e, f (e 0) ∂Measure.pi ν = ∫⁻ x, f x ∂ν 0 :=
    (measurePreserving_eval ν 0).lintegral_comp hf
  have h1 (f : ℝ≥0∞ → ℝ≥0∞) (hf : Measurable f) :
      ∫⁻ e, f (e 1) ∂Measure.pi ν = ∫⁻ x, f x ∂ν 1 :=
    (measurePreserving_eval ν 1).lintegral_comp hf
  rw [hf, lintegral_const_mul _ (by fun_prop), lintegral_add_left (by fun_prop),
    lintegral_add_left (by fun_prop), lintegral_add_left (by fun_prop),
    h0 (fun x ↦ x / (1 + x)) (by fun_prop), h1 (fun x ↦ x / (1 + x)) (by fun_prop),
    lintegral_mul_pi ν (f := fun x ↦ x / (1 + x) * x) (g := fun y ↦ y) (by fun_prop) measurable_id',
    lintegral_mul_pi ν (f := fun x ↦ x) (g := fun x ↦ x / (1 + x) * x) measurable_id'
      (by fun_prop)]

/-- **The function of Remark 4.3 merges independent e-values** [VW21, Remark 4.3]. -/
lemma isIEMerging_remark43Merging : IsIEMerging remark43Merging := by
  refine ⟨measurable_remark43Merging, fun ν _ hν ↦ ?_⟩
  rw [lintegral_remark43Merging_pi]
  calc _ ≤ 2⁻¹ * (∫⁻ x, x ∂ν 0 + ∫⁻ y, y ∂ν 1) := by
        gcongr
        · exact lintegral_add_mul_le (ν 0) (hν 1)
        · rw [mul_comm (∫⁻ x, x ∂ν 0)]
          exact lintegral_add_mul_le (ν 1) (hν 0)
    _ ≤ 2⁻¹ * (1 + 1) := by gcongr <;> exact hν _
    _ = 1 := by rw [one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

/-- **The function of Remark 4.3 is a precise merging function for independent e-values**
[VW21, Remark 4.3]: its integral against a product of laws with means `1` is `1`. -/
lemma isPreciseIEMerging_remark43Merging : IsPreciseIEMerging remark43Merging := by
  refine ⟨isIEMerging_remark43Merging, fun ν _ hν ↦ ?_⟩
  rw [lintegral_remark43Merging_pi, hν 0, hν 1, mul_one, one_mul,
    lintegral_add_eq (ν 0) (by simp [hν 0]), lintegral_add_eq (ν 1) (by simp [hν 1]), hν 0, hν 1,
    one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

/-- **The function of Remark 4.3 is an admissible merging function for independent e-values**
[VW21, Remark 4.3]: it is precise. -/
lemma isAdmissibleIEMerging_remark43Merging : IsAdmissibleIEMerging remark43Merging :=
  isPreciseIEMerging_remark43Merging.isAdmissibleIEMerging

/-- `x ↦ x / (1 + x)` is nondecreasing on the finite values. -/
private lemma div_one_add_le_div_one_add {x y : ℝ≥0} (h : x ≤ y) :
    (x : ℝ≥0∞) / (1 + x) ≤ (y : ℝ≥0∞) / (1 + y) := by
  have hx : (1 + x : ℝ≥0) ≠ 0 := by positivity
  have hy : (1 + y : ℝ≥0) ≠ 0 := by positivity
  rw [← ENNReal.coe_one, ← ENNReal.coe_add, ← ENNReal.coe_add, ← ENNReal.coe_div hx,
    ← ENNReal.coe_div hy, ENNReal.coe_le_coe, div_le_div_iff₀ (by positivity) (by positivity),
    mul_add, mul_add, mul_one, mul_one, mul_comm x y]
  gcongr

/-- The function of Remark 4.3 is nondecreasing at finite arguments, as the paper's merging
functions are. -/
lemma monotone_remark43Merging : Monotone fun e : Fin 2 → ℝ≥0 ↦ remark43Merging fun i ↦ e i := by
  intro e e' he
  simp only [remark43Merging]
  gcongr 2⁻¹ * (?_ + ?_) * (1 + ?_ * ?_)
  · exact div_one_add_le_div_one_add (he 0)
  · exact div_one_add_le_div_one_add (he 1)
  · exact ENNReal.coe_le_coe.2 (he 0)
  · exact ENNReal.coe_le_coe.2 (he 1)

/-- A mixture of the U-statistics of two e-values: `w₀ + w₁ (e₀ + e₁)/2 + w₂ e₀e₁`. -/
private lemma sum_mul_uStatistic_fin_two (w : Fin 3 → ℝ≥0∞) (e : Fin 2 → ℝ≥0∞) :
    ∑ n, w n * uStatistic n e = w 0 + w 1 * ((e 0 + e 1) / 2) + w 2 * (e 0 * e 1) := by
  have h2 : uStatistic 2 e = e 0 * e 1 := by
    simpa [Fin.prod_univ_two] using uStatistic_card e
  simp [Fin.sum_univ_three, uStatistic_one, Fin.sum_univ_two, h2]

/-- **The function of Remark 4.3 is not a mixture of the U-statistics** [VW21, Remark 4.3]: for
all weights `w n`, `n ≤ 2`, convex or not, it differs from `∑ n, w n * uStatistic n` at a point
with finite coordinates. -/
lemma remark43Merging_ne_sum_mul_uStatistic (w : Fin 3 → ℝ≥0∞) :
    ∃ e : Fin 2 → ℝ≥0,
      remark43Merging (fun i ↦ e i) ≠ ∑ n, w n * uStatistic n fun i ↦ (e i : ℝ≥0∞) := by
  by_contra! h
  -- along the axis `e 1 = 0`, the mixture is affine and `f` is not
  have hx (x : ℝ≥0) : 2⁻¹ * ((x : ℝ≥0∞) / (1 + x)) = w 0 + w 1 * (x / 2) := by
    have := h ![x, 0]
    simp only [remark43Merging, sum_mul_uStatistic_fin_two] at this
    simpa using this
  have hw0 : w 0 = 0 := by simpa using (hx 0).symm
  have h1 := hx 1
  have h2 := hx 2
  rw [hw0, zero_add] at h1 h2
  simp only [ENNReal.coe_one, one_add_one_eq_two, one_div] at h1
  have hw1 : w 1 = 2⁻¹ := (ENNReal.mul_left_inj (by simp) (by simp)).1 h1.symm
  rw [hw1, ENNReal.coe_ofNat] at h2
  have h3 : (2 : ℝ≥0∞) / (1 + 2) = 2 / 2 := (ENNReal.mul_right_inj (by simp) (by simp)).1 h2
  rw [ENNReal.div_self two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.div_eq_one_iff (by norm_num) (by norm_num)] at h3
  norm_num at h3

/-- **The convex mixtures of the U-statistics do not form a complete class of ie-merging
functions** [VW21, Remark 4.3]: the function of Remark 4.3 is an admissible merging function for
independent e-values that no mixture of the U-statistics with total weight at most `1` dominates
at finite arguments. -/
lemma exists_isAdmissibleIEMerging_not_le_sum_mul_uStatistic :
    ∃ F : (Fin 2 → ℝ≥0∞) → ℝ≥0∞, IsAdmissibleIEMerging F ∧
      ∀ w : Fin 3 → ℝ≥0∞, ∑ n, w n ≤ 1 →
        ¬ ∀ e : Fin 2 → ℝ≥0, F (fun i ↦ e i) ≤ ∑ n, w n * uStatistic n fun i ↦ (e i : ℝ≥0∞) := by
  refine ⟨remark43Merging, isAdmissibleIEMerging_remark43Merging, fun w hw hle ↦ ?_⟩
  obtain ⟨e, he⟩ := remark43Merging_ne_sum_mul_uStatistic w
  have hG := isIEMerging_tsum_mul (F := fun n : Fin 3 ↦ uStatistic (ι := Fin 2) n)
    (by rwa [tsum_fintype]) fun n ↦ isIEMerging_uStatistic n
  simp only [tsum_fintype] at hG
  exact he (isAdmissibleIEMerging_remark43Merging.eq_of_le hG hle e).symm

end Vovk2021EValues
