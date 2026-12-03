/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import LMLExplore.EValues.Merging

/-!
# Theorem 3.2: the symmetric e-merging functions

Every symmetric e-merging function is dominated by `λ + (1 - λ) M_K` for some `λ ∈ [0, 1]`, with
`M_K` the arithmetic mean, and the admissible ones are exactly these functions, with `λ = F 0`
[VW21, Theorem 3.2]: the mixtures of the constant `1` and of `M_K` form the minimal complete class
of symmetric e-merging functions.

E-merging functions are LMLExplore's `ProbabilityTheory.IsEMerging`, defined through laws and not
required to be monotone, and admissibility is `ProbabilityTheory.IsAdmissibleEMerging`, maximality
among them at finite arguments. For an increasing function, it is maximality among the increasing
e-merging functions, the paper's notion, since every e-merging function is dominated by a weighted
mean. The proof of [VW21] goes through Appendix E; LMLExplore's goes through the domination of
every e-merging function by a weighted mean [Wan25, Theorem 1].

## Main statements

* `Vovk2021EValues.theorem_3_2_exists_le`: a symmetric e-merging function is dominated by
  `λ + (1 - λ) M_K` for some `λ ≤ 1` [VW21, Theorem 3.2].
* `Vovk2021EValues.theorem_3_2_admissible_iff`: a symmetric e-merging function `F` is
  admissible exactly when it is `F 0 + (1 - F 0) M_K` [VW21, Theorem 3.2].

## References

* [VW21] V. Vovk and R. Wang, *E-values: calibration, combination and applications*, Ann. Statist.
  49 (2021), 1736–1754, arXiv:1912.06116v4.
* [Wan25] R. Wang, *The only admissible way of merging arbitrary e-values*, Biometrika (2025),
  arXiv:2409.19888v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Vovk2021EValues

variable {ι : Type*} [Fintype ι] {F : (ι → ℝ≥0∞) → ℝ≥0∞}

/-- **Theorem 3.2, domination** [VW21, Theorem 3.2]. A symmetric e-merging function is dominated, at
finite arguments, by `λ + (1 - λ) M_K` for some `λ ∈ [0, 1]`. -/
theorem theorem_3_2_exists_le (hF : IsEMerging F)
    (hsymm : ∀ (σ : Equiv.Perm ι) (e : ι → ℝ≥0), F (fun i ↦ e (σ i)) = F (fun i ↦ e i)) :
    ∃ lam ≤ (1 : ℝ≥0), ∀ e : ι → ℝ≥0,
      F (fun i ↦ e i) ≤ lam + (1 - lam) * ((∑ i, (e i : ℝ≥0∞)) / Fintype.card ι) :=
  hF.exists_le_add_mul_sum_div_card hsymm

/-- **Theorem 3.2, admissibility** [VW21, Theorem 3.2]. A symmetric e-merging function `F` is
admissible exactly when `F = λ + (1 - λ) M_K` at finite arguments, with `λ = F 0`. -/
theorem theorem_3_2_admissible_iff [Nonempty ι] (hF : IsEMerging F)
    (hsymm : ∀ (σ : Equiv.Perm ι) (e : ι → ℝ≥0), F (fun i ↦ e (σ i)) = F (fun i ↦ e i)) :
    IsAdmissibleEMerging F ↔ ∀ e : ι → ℝ≥0,
      F (fun i ↦ e i) = F 0 + (1 - F 0) * ((∑ i, (e i : ℝ≥0∞)) / Fintype.card ι) := by
  rw [isAdmissibleEMerging_iff_of_symmetric hsymm]
  -- At `e = 0`, the mixture `λ + (1 - λ) M_K` takes the value `λ`.
  refine ⟨fun ⟨_, lam, _, heq⟩ e ↦ ?_, fun heq ↦ ⟨hF.measurable, ?_⟩⟩
  · have hlam : F 0 = lam := by simpa [← Pi.zero_def] using heq 0
    rw [heq e, hlam]
  · -- `F 0` is finite and at most `1`, since `F` is dominated by some `λ + (1 - λ) M_K`.
    obtain ⟨lam, hlam, hle⟩ := hF.exists_le_add_mul_sum_div_card hsymm
    have hF0 : F 0 ≤ 1 := by
      have h := hle 0
      simp only [Pi.zero_apply, ENNReal.coe_zero, Finset.sum_const_zero, ENNReal.zero_div,
        mul_zero, add_zero, ← Pi.zero_def] at h
      exact h.trans (by exact_mod_cast hlam)
    refine ⟨(F 0).toNNReal, by simpa using ENNReal.toNNReal_mono ENNReal.one_ne_top hF0,
      fun e ↦ ?_⟩
    rw [ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.one_ne_top hF0)]
    exact heq e

end Vovk2021EValues
