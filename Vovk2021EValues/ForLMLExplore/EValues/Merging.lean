/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import LMLExplore.EValues.Merging
public import LMLExplore.Order.Filter.Basic
public import LMLExplore.Probability.Distributions.Bernoulli

/-!
# Exact merging functions are admissible

A function `F` of e-values that is nondecreasing at finite arguments and whose integral is `1`
against every probability measure on `ι → ℝ≥0∞` whose coordinates have expectation `1` is an
admissible e-merging function [VW21, Proposition 4.1]. Two facts give it.

* Shifting coordinates with expectations `m i ≤ 1` up by `1 - m i` gives a law with means `1`,
  under which the integral of `F` is at least its integral before the shift, by monotonicity; so
  `F` is e-merging.
* An e-variable for a merging null whose integral is `1` under members of the null charging every
  point with finite coordinates is admissible: an e-variable `G ≥ F` for the null is equal to `F`
  almost surely under each of these members, hence at every finite point. A product of laws on
  `ℝ≥0∞` with means `1` charges any given finite point (`exists_pi_lintegral_id_eq_one`), so for
  e-merging functions the condition is the integral `1` under the laws with means `1`. This does
  not use monotonicity.

## Main statements

* `ProbabilityTheory.lintegral_le_lintegral_map_add`: shifting the coordinates up by finite amounts
  does not decrease the integral of a function nondecreasing at finite arguments.
* `ProbabilityTheory.IsEVar.isAdmissibleEVar_mergingNull`: an e-variable for a merging null that is
  exact under members charging every finite point is admissible.
* `ProbabilityTheory.isEMerging_of_monotone_of_lintegral_le_one`: a measurable function,
  nondecreasing at finite arguments, with integral at most `1` under the laws with means `1` is
  e-merging.
* `ProbabilityTheory.IsEMerging.isAdmissibleEMerging_of_lintegral_eq_one`: an e-merging function
  with integral `1` under the laws with means `1` is admissible.
* `ProbabilityTheory.isAdmissibleEMerging_of_monotone_of_lintegral_eq_one`: the two together
  [VW21, Proposition 4.1].

## References

* V. Vovk and R. Wang, *E-values: calibration, combination and applications*, Ann. Statist. 49
  (2021), arXiv:1912.06116v4 [VW21]: Proposition 4.1.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {ι : Type*} {F : (ι → ℝ≥0∞) → ℝ≥0∞}

/-- **Shifting the coordinates up** by finite amounts `c i` does not decrease the integral of a
measurable function that is nondecreasing at finite arguments, under a measure whose coordinates
are almost everywhere finite. -/
lemma lintegral_le_lintegral_map_add {μ : Measure (ι → ℝ≥0∞)} (hF : Measurable F)
    (hmono : Monotone fun e : ι → ℝ≥0 ↦ F fun i ↦ e i) (hfin : ∀ᵐ e ∂μ, ∀ i, e i ≠ ∞)
    {c : ι → ℝ≥0∞} (hc : ∀ i, c i ≠ ∞) :
    ∫⁻ e, F e ∂μ ≤ ∫⁻ e, F e ∂μ.map fun e i ↦ e i + c i := by
  rw [lintegral_map hF (by fun_prop)]
  refine lintegral_mono_ae ?_
  filter_upwards [hfin] with e he
  have h (i : ι) : e i = (e i).toNNReal := (ENNReal.coe_toNNReal (he i)).symm
  have hc' (i : ι) : c i = (c i).toNNReal := (ENNReal.coe_toNNReal (hc i)).symm
  have hshift : (fun i ↦ e i + c i) = fun i ↦ (((e i).toNNReal + (c i).toNNReal : ℝ≥0) : ℝ≥0∞) :=
    funext fun i ↦ by rw [ENNReal.coe_add, ← h, ← hc']
  rw [hshift]
  conv_lhs => rw [show e = fun i ↦ ((e i).toNNReal : ℝ≥0∞) from funext h]
  exact hmono fun i ↦ le_self_add

/-- **Exact e-variables for a merging null are admissible**: an e-variable for the merging null of
a set `𝒞` of measures on `ι → ℝ≥0∞`, for finite `ι`, whose integral is `1` under members of the
null that charge every point with finite coordinates is admissible. An e-variable `G ≥ F` is equal
to `F` almost surely under each of these members, hence at every finite point, and the quasi-sure
filter of the null is the principal filter of the finite points. -/
lemma IsEVar.isAdmissibleEVar_mergingNull [Finite ι] {𝒞 : Set (Measure (ι → ℝ≥0∞))}
    (hF : IsEVar F (mergingNull 𝒞))
    (h : ∀ e : ι → ℝ≥0, ∃ μ ∈ mergingNull 𝒞, ∫⁻ x, F x ∂μ = 1 ∧ μ {fun i ↦ (e i : ℝ≥0∞)} ≠ 0) :
    IsAdmissibleEVar F (mergingNull 𝒞) := by
  have hq := quasiSure_mergingNull_eq_principal fun e ↦
    let ⟨μ, hμ, _, hne⟩ := h e; ⟨μ, hμ, hne⟩
  refine ⟨hF, fun G hG hle ↦ ?_⟩
  have hG : IsEVar G (mergingNull 𝒞) := hG
  rw [hq] at hle ⊢
  replace hle := Filter.eventuallyLE_principal_range_iff.1 hle
  refine Filter.eventuallyLE_principal_range_iff.2 fun e ↦ ?_
  obtain ⟨μ, hμ, hμF, hne⟩ := h e
  have hfin : ∀ᵐ x ∂μ, ∀ i, x i ≠ ∞ := ae_all_iff.2 fun i ↦
    (isEVar_eval_mergingNull 𝒞 i).ae_ne_top hμ
  have h0 := hG.measure_lt_eq_zero_of_ae_le hμ (ae_le_of_forall_nnreal_le hfin hle) hμF
  exact not_lt.1 fun hlt ↦ hne (measure_mono_null (Set.singleton_subset_iff.2 hlt) h0)

/-- **Functions nondecreasing at finite arguments are e-merging when they are e-merging for the
laws with means `1`** [VW21, proof of Proposition 4.1]: a measurable function, nondecreasing at
finite arguments, whose integral is at most `1` against every probability measure on `ι → ℝ≥0∞`
with coordinates of expectation `1` is an e-merging function. Shifting coordinates of expectations
`m i ≤ 1` up by `1 - m i` gives such a measure, and does not decrease the integral. -/
lemma isEMerging_of_monotone_of_lintegral_le_one [Countable ι] (hF : Measurable F)
    (hmono : Monotone fun e : ι → ℝ≥0 ↦ F fun i ↦ e i)
    (h : ∀ (μ : Measure (ι → ℝ≥0∞)) [IsProbabilityMeasure μ], (∀ i, ∫⁻ e, e i ∂μ = 1) →
      ∫⁻ e, F e ∂μ ≤ 1) :
    IsEMerging F := by
  refine ⟨hF, fun μ _ hμ ↦ ?_⟩
  set c : ι → ℝ≥0∞ := fun i ↦ 1 - ∫⁻ e, e i ∂μ
  have hc (i : ι) : c i ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have hfin : ∀ᵐ e ∂μ, ∀ i, e i ≠ ∞ := ae_all_iff.2 fun i ↦
    (ae_lt_top (measurable_pi_apply i) ((hμ i).trans_lt ENNReal.one_lt_top).ne).mono
      fun _ ↦ LT.lt.ne
  have hmeas : Measurable fun (e : ι → ℝ≥0∞) i ↦ e i + c i := by fun_prop
  refine (lintegral_le_lintegral_map_add hF hmono hfin hc).trans (h _ fun i ↦ ?_)
  rw [lintegral_map (measurable_pi_apply i) hmeas, lintegral_add_right _ measurable_const,
    lintegral_const, measure_univ, mul_one]
  exact add_tsub_cancel_of_le (hμ i)

/-- **Exact e-merging functions are admissible** [VW21, Proposition 4.1]: an e-merging function
whose integral is `1` against every probability measure on `ι → ℝ≥0∞` with coordinates of
expectation `1` is admissible, as a product of laws with means `1` charges any given point with
finite coordinates. -/
lemma IsEMerging.isAdmissibleEMerging_of_lintegral_eq_one [Finite ι] (hF : IsEMerging F)
    (h : ∀ (μ : Measure (ι → ℝ≥0∞)) [IsProbabilityMeasure μ], (∀ i, ∫⁻ e, e i ∂μ = 1) →
      ∫⁻ e, F e ∂μ = 1) :
    IsAdmissibleEMerging F := by
  have := Fintype.ofFinite ι
  refine (isEMerging_iff_isEVar_mergingNull.1 hF).isAdmissibleEVar_mergingNull fun e ↦ ?_
  obtain ⟨μ, hμ, hmean, hne⟩ := exists_pi_lintegral_id_eq_one e
  have hmean' (i : ι) : ∫⁻ x, x i ∂Measure.pi μ = 1 :=
    ((measurePreserving_eval μ i).lintegral_comp measurable_id').trans (hmean i)
  exact ⟨Measure.pi μ, mem_mergingNull.2 ⟨Set.mem_univ _, inferInstance, fun i ↦ (hmean' i).le⟩,
    h _ hmean', hne⟩

/-- **Proposition 4.1 of [VW21], e-merging functions** [VW21, Proposition 4.1]: a measurable
function, nondecreasing at finite arguments, whose integral is `1` against every probability
measure on `ι → ℝ≥0∞` with coordinates of expectation `1` is an admissible e-merging function. -/
lemma isAdmissibleEMerging_of_monotone_of_lintegral_eq_one [Finite ι] (hF : Measurable F)
    (hmono : Monotone fun e : ι → ℝ≥0 ↦ F fun i ↦ e i)
    (h : ∀ (μ : Measure (ι → ℝ≥0∞)) [IsProbabilityMeasure μ], (∀ i, ∫⁻ e, e i ∂μ = 1) →
      ∫⁻ e, F e ∂μ = 1) :
    IsAdmissibleEMerging F :=
  (isEMerging_of_monotone_of_lintegral_le_one hF hmono fun μ _ hμ ↦ (h μ hμ).le
    ).isAdmissibleEMerging_of_lintegral_eq_one h

end ProbabilityTheory
