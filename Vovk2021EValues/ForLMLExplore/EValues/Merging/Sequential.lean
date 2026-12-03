/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.Merging.Sequential
public import LMLExplore.EValues.Merging.Independent.TwoPoint

/-!
# The U-statistics merge sequential e-values

The products `∏ i ∈ s, e i` of the e-values of a set `s` of indices are martingale merging
functions, with the bet `1` on the e-values of `s` and `0` on the others, so they are se-merging
functions. So are the U-statistics `uStatistic n`, which average them, and the mixtures of the
U-statistics with total weight at most `1`. As the U-statistics of order at most `K` and their
mixtures with total weight `1` are admissible merging functions for independent e-values, they are
admissible se-merging functions [VW21, Section 4]. The product weakly dominates every se-merging
function: an se-merging function is a merging function for independent e-values
[VW21, Section 4].

The U-statistics are symmetric, so they merge e-values that are sequential in any order: a
symmetric se-merging function of e-variables that are sequential in the order of a permutation of
the indices is an e-variable [VW21, Section 4].

## Main statements

* `ProbabilityTheory.isSEMerging_prod_mem`, `ProbabilityTheory.isSEMerging_uStatistic`,
  `ProbabilityTheory.isSEMerging_sum_mul_uStatistic`: the products of the e-values of a set of
  indices, the U-statistics and their mixtures are se-merging functions [VW21, Section 4].
* `ProbabilityTheory.isAdmissibleSEMerging_uStatistic`,
  `ProbabilityTheory.isAdmissibleSEMerging_sum_mul_uStatistic`: the U-statistics of order at most
  `K` and their convex mixtures are admissible se-merging functions [VW21, Section 4].
* `ProbabilityTheory.IsSEMerging.le_prod`: the product weakly dominates every se-merging function
  [VW21, Section 4].
* `ProbabilityTheory.IsSEMerging.isEVar_comp_of_perm`: a symmetric se-merging function of
  e-variables that are sequential in the order of a permutation is an e-variable
  [VW21, Section 4].

## References

* [VW21] V. Vovk and R. Wang, *E-values: calibration, combination and applications*, Ann. Statist.
  49 (2021), 1736–1754, arXiv:1912.06116v4: Section 4 (testing with martingales).
-/

public section

open MeasureTheory MeasureTheory.Filtration
open scoped ENNReal

namespace ProbabilityTheory

variable {K : ℕ} {F : (Fin K → ℝ≥0∞) → ℝ≥0∞}

/-! ### Mixtures of se-merging functions -/

/-- A countable mixture `∑' j, w j * F j e`, with total weight at most `1`, of se-merging functions
is se-merging: an instance of `isEVar_tsum_mul` for the merging null of the sequential laws. -/
lemma isSEMerging_tsum_mul {κ : Type*} [Countable κ] {w : κ → ℝ≥0∞}
    {F : κ → (Fin K → ℝ≥0∞) → ℝ≥0∞} (hw : ∑' j, w j ≤ 1) (hF : ∀ j, IsSEMerging (F j)) :
    IsSEMerging fun e ↦ ∑' j, w j * F j e :=
  isSEMerging_iff_isEVar_mergingNull.2
    (isEVar_tsum_mul (fun j ↦ isSEMerging_iff_isEVar_mergingNull.1 (hF j)) hw)

/-! ### Products and U-statistics -/

/-- The product of the e-values of a set `s` of indices is the martingale merging function that
bets everything on the e-values of `s` and nothing on the others. -/
lemma prod_mem_eq_martingaleMerging (s : Finset (Fin K)) (e : Fin K → ℝ≥0∞) :
    ∏ i ∈ s, e i = martingaleMerging (fun k _ ↦ if k ∈ s then 1 else 0) e := by
  rw [martingaleMerging_apply]
  calc ∏ i ∈ s, e i = ∏ k, if k ∈ s then e k else 1 := by
        rw [Finset.prod_ite_mem, Finset.univ_inter]
    _ = _ := Finset.prod_congr rfl fun k _ ↦ by split_ifs <;> simp

/-- **The product of the e-values of a set of indices is se-merging** [VW21, Section 4]: it is a
martingale merging function, with constant bets. -/
lemma isSEMerging_prod_mem (s : Finset (Fin K)) :
    IsSEMerging fun e : Fin K → ℝ≥0∞ ↦ ∏ i ∈ s, e i := by
  simp_rw [prod_mem_eq_martingaleMerging s]
  exact isSEMerging_martingaleMerging (fun _ ↦ measurable_const) fun k _ ↦ by split_ifs <;> simp

/-- **The product of the e-values is se-merging** [VW21, Section 4]. -/
lemma isSEMerging_prod : IsSEMerging fun e : Fin K → ℝ≥0∞ ↦ ∏ i, e i :=
  isSEMerging_prod_mem Finset.univ

/-- **The U-statistics are se-merging functions** [VW21, Section 4]: each is an average of
products of the e-values of sets of indices. -/
lemma isSEMerging_uStatistic (n : ℕ) : IsSEMerging (uStatistic (ι := Fin K) n) := by
  refine ⟨measurable_uStatistic n, fun μ _ hμ ↦ ?_⟩
  simp_rw [uStatistic_apply]
  rw [lintegral_const_mul _ (by fun_prop), lintegral_finsetSum _ fun s _ ↦ by fun_prop]
  calc ((Fintype.card (Fin K)).choose n : ℝ≥0∞)⁻¹ *
        ∑ s ∈ Finset.univ.powersetCard n, ∫⁻ e, ∏ i ∈ s, e i ∂μ ≤
      ((Fintype.card (Fin K)).choose n : ℝ≥0∞)⁻¹ * ∑ s ∈ Finset.univ.powersetCard n, 1 := by
        gcongr with s
        exact (isSEMerging_prod_mem s).lintegral_le_one μ hμ
    _ ≤ 1 := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, nsmul_one]
        exact ENNReal.inv_mul_le_one _

/-- **The mixtures of the U-statistics are se-merging functions** [VW21, Section 4]: for weights
`w n`, `n ≤ K`, with total weight at most `1`. -/
lemma isSEMerging_sum_mul_uStatistic {w : Fin (K + 1) → ℝ≥0∞} (hw : ∑ n, w n ≤ 1) :
    IsSEMerging fun e : Fin K → ℝ≥0∞ ↦ ∑ n, w n * uStatistic n e := by
  have h := isSEMerging_tsum_mul (F := fun n : Fin (K + 1) ↦ uStatistic (ι := Fin K) n)
    (by rwa [tsum_fintype]) fun n ↦ isSEMerging_uStatistic n
  simpa only [tsum_fintype] using h

/-- **The U-statistics of order at most `K` are admissible se-merging functions**
[VW21, Section 4]: they are admissible merging functions for independent e-values. -/
lemma isAdmissibleSEMerging_uStatistic {n : ℕ} (hn : n ≤ K) :
    IsAdmissibleSEMerging (uStatistic (ι := Fin K) n) :=
  (isAdmissibleIEMerging_uStatistic (by simpa using hn)).isAdmissibleSEMerging
    (isSEMerging_uStatistic n)

/-- **The product of the e-values is an admissible se-merging function** [VW21, Section 4]. -/
lemma isAdmissibleSEMerging_prod : IsAdmissibleSEMerging fun e : Fin K → ℝ≥0∞ ↦ ∏ i, e i :=
  isAdmissibleIEMerging_prod.isAdmissibleSEMerging isSEMerging_prod

/-- **The convex mixtures of the U-statistics are admissible se-merging functions**
[VW21, Section 4]: for weights `w n`, `n ≤ K`, summing to `1`, the mixture
`∑ n, w n * uStatistic n e` is admissible among the se-merging functions. It includes the product,
the arithmetic mean and the constant `1`. -/
lemma isAdmissibleSEMerging_sum_mul_uStatistic {w : Fin (K + 1) → ℝ≥0∞} (hw : ∑ n, w n = 1) :
    IsAdmissibleSEMerging fun e : Fin K → ℝ≥0∞ ↦ ∑ n, w n * uStatistic n e := by
  have h := isPreciseIEMerging_tsum_mul (F := fun n : Fin (K + 1) ↦ uStatistic (ι := Fin K) n)
    (by rwa [tsum_fintype]) fun n ↦
      isPreciseIEMerging_uStatistic (by simpa using Nat.lt_succ_iff.1 n.isLt)
  simp only [tsum_fintype] at h
  exact h.isAdmissibleIEMerging.isAdmissibleSEMerging (isSEMerging_sum_mul_uStatistic hw.le)

/-! ### Weak domination by the product -/

/-- **The product weakly dominates every se-merging function** [VW21, Section 4]: on `[1, ∞]^K`,
an se-merging function is at most the product of its arguments, since it is a merging function
for independent e-values. -/
lemma IsSEMerging.le_prod (hF : IsSEMerging F) {e : Fin K → ℝ≥0∞} (he : ∀ i, 1 ≤ e i) :
    F e ≤ ∏ i, e i :=
  hF.isIEMerging.le_prod he

/-! ### Sequential in any order -/

/-- The U-statistics are symmetric: they do not change when the e-values are permuted. -/
lemma uStatistic_comp_perm {ι : Type*} [Fintype ι] (n : ℕ) (e : ι → ℝ≥0∞) (σ : Equiv.Perm ι) :
    uStatistic n (e ∘ σ) = uStatistic n e := by
  rw [uStatistic_apply, uStatistic_apply]
  congr 1
  -- reindex the sets of `n` indices by their images under `σ`
  conv_rhs => rw [← Finset.map_univ_equiv σ, Finset.powersetCard_map, Finset.sum_map]
  simp [Finset.prod_map]

/-- **A symmetric se-merging function merges e-variables that are sequential in any order**
[VW21, Section 4]: if `F` is invariant under the permutation `σ` of its arguments, and the
e-variables `E (σ 0), …, E (σ (K - 1))` are sequential (for σ-algebras `m k` such that `E (σ k)`
is a conditional e-variable given `m k` and every earlier `E (σ j)` is `m k`-measurable), then
`F (E 0, …, E (K - 1))` is an e-variable for every null of probability measures. -/
lemma IsSEMerging.isEVar_comp_of_perm {Ω : Type*} {mΩ : MeasurableSpace Ω} {S : Set (Measure Ω)}
    (hF : IsSEMerging F) (σ : Equiv.Perm (Fin K)) (hσ : ∀ e, F (e ∘ σ) = F e)
    (hS : ∀ P ∈ S, IsProbabilityMeasure P) {m : Fin K → MeasurableSpace Ω}
    {E : Fin K → Ω → ℝ≥0∞} (hE : ∀ k, IsCondEVar (E (σ k)) (m k) S)
    (hEm : ∀ j k, j < k → Measurable[m k] (E (σ j))) :
    IsEVar (fun ω ↦ F fun k ↦ E k ω) S := by
  have h := hF.isEVar_comp hS hE hEm
  simp_rw [show ∀ ω, (fun k ↦ E (σ k) ω) = (fun k ↦ E k ω) ∘ σ from fun _ ↦ rfl, hσ] at h
  exact h

/-- **The mixtures of the U-statistics merge e-variables that are sequential in any order**
[VW21, Section 4]: if the e-variables `E (σ 0), …, E (σ (K - 1))` are sequential for a
permutation `σ`, then `∑ n, w n * uStatistic n (E 0, …, E (K - 1))` is an e-variable for weights
with total weight at most `1`. -/
lemma isEVar_sum_mul_uStatistic_of_perm {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {S : Set (Measure Ω)} {w : Fin (K + 1) → ℝ≥0∞} (hw : ∑ n, w n ≤ 1) (σ : Equiv.Perm (Fin K))
    (hS : ∀ P ∈ S, IsProbabilityMeasure P) {m : Fin K → MeasurableSpace Ω}
    {E : Fin K → Ω → ℝ≥0∞} (hE : ∀ k, IsCondEVar (E (σ k)) (m k) S)
    (hEm : ∀ j k, j < k → Measurable[m k] (E (σ j))) :
    IsEVar (fun ω ↦ ∑ n, w n * uStatistic n fun k ↦ E k ω) S :=
  (isSEMerging_sum_mul_uStatistic hw).isEVar_comp_of_perm σ
    (fun e ↦ by simp_rw [uStatistic_comp_perm]) hS hE hEm

end ProbabilityTheory
