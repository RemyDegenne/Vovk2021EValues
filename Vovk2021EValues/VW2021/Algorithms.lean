/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import LMLExplore.EValues.MultipleTesting.ClosedTesting
public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Order.CompleteLattice.Basic
public import Vovk2021EValues.ForLMLExplore.Algebra.Order.BigOperators.Fin

/-!
# The two algorithms of Section 5 of [VW21]

Both algorithms adjust `K` e-values `e₁, …, e_K` for testing `K` hypotheses at once.

* **Algorithm 1** [VW21, Algorithm 1] sorts the e-values, `e_{π(1)} ≤ ⋯ ≤ e_{π(K)}`, and sets
  `e*_{π(k)} = min_{0 ≤ i ≤ k - 1} (e_{π(k)} + e_{π(1)} + ⋯ + e_{π(i)}) / (i + 1)`.
  It computes the minimum over the sets of hypotheses containing `π(k)` of the arithmetic means of
  their e-values [VW21, (13)].
* **Algorithm 2** [VW21, Algorithm 2] multiplies each e-value by the product `a` of the e-values
  smaller than `1`: `e*_k = a e_k`.

The e-values are indexed by `Fin K`, and Algorithm 1 sorts them with Mathlib's `Tuple.sort`, the
permutation `σ` with `e ∘ σ` monotone: the hypothesis at sorted position `j` (from `0`) is `σ j`.

## Main definitions

* `Vovk2021EValues.algorithm1 e k`: the output `e*_k` of Algorithm 1.
* `Vovk2021EValues.algorithm2 e k`: the output `e*_k` of Algorithm 2.

## Main statements

* `Vovk2021EValues.algorithm1_le_sum_div_card`: the output of Algorithm 1 at `k` is at most the
  arithmetic mean of the e-values of every set of hypotheses containing `k` [VW21, §5].
* `Vovk2021EValues.algorithm1_eq_adjustedEValue`: Algorithm 1 computes [VW21, (13)], the adjusted
  e-value `min_{I ∋ k} M(E_I)` of the arithmetic means, LMLExplore's
  `ProbabilityTheory.adjustedEValue (ProbabilityTheory.meanECollection E)`.

## References

* [VW21] V. Vovk and R. Wang, *E-values: calibration, combination and applications*, Ann. Statist.
  49 (2021), 1736–1754, arXiv:1912.06116v4.
-/

@[expose] public section

open Finset ProbabilityTheory
open scoped ENNReal

namespace Vovk2021EValues

/-- The output of **Algorithm 1** [VW21, Algorithm 1] at the hypothesis `k`: with `σ` the sorting
permutation of the e-values and `m` the sorted position of `k`, the minimum over `i ≤ m` of the
mean of `e k` and the `i` smallest e-values. -/
noncomputable def algorithm1 {K : ℕ} (e : Fin K → ℝ≥0∞) (k : Fin K) : ℝ≥0∞ :=
  ⨅ i ∈ range (((Tuple.sort e).symm k : ℕ) + 1),
    (e k + ∑ j ∈ univ.filter (fun j : Fin K ↦ (j : ℕ) < i), e (Tuple.sort e j)) / ((i : ℝ≥0∞) + 1)

/-- The output of Algorithm 1 at `k` is at most the arithmetic mean of the e-values of every set `S`
of hypotheses containing `k` [VW21, §5]. With `m` the sorted position of `k` and `#S = s + 1`: if
`s ≤ m`, the mean of `e k` and the `s` smallest e-values is at most the mean over `S`; otherwise
the mean of the `m + 1` smallest e-values, the last of which is `e k`, is at most that of the
`s + 1` smallest ones, hence at most the mean over `S`. -/
lemma algorithm1_le_sum_div_card {K : ℕ} (e : Fin K → ℝ≥0∞) {k : Fin K} {S : Finset (Fin K)}
    (hk : k ∈ S) : algorithm1 e k ≤ (∑ i ∈ S, e i) / #S := by
  unfold algorithm1
  set σ := Tuple.sort e
  have hf : Monotone (e ∘ σ) := Tuple.monotone_sort e
  -- sums over a set of hypotheses as sums over their sorted positions
  have hsum (A : Finset (Fin K)) : ∑ i ∈ A, e i = ∑ j ∈ A.map σ.symm.toEmbedding, (e ∘ σ) j := by
    rw [sum_map]
    exact sum_congr rfl fun i _ ↦ by simp
  have hA (A : Finset (Fin K)) : ∑ j ∈ univ.filter (fun j : Fin K ↦ (j : ℕ) < #A), e (σ j) ≤
      ∑ i ∈ A, e i := by
    rw [hsum A]
    have := hf.sum_filter_val_lt_card_le (A.map σ.symm.toEmbedding)
    rwa [card_map] at this
  have hkS : k ∉ S.erase k := notMem_erase k S
  have hS : #S = #(S.erase k) + 1 := by rw [← card_insert_of_notMem hkS, insert_erase hk]
  have hSK : #S ≤ K := (card_le_univ S).trans_eq (Fintype.card_fin K)
  rcases le_or_gt #(S.erase k) ((σ.symm k : ℕ)) with hsm | hms
  · -- the mean of `e k` and the `#S - 1` smallest e-values, all before `k`
    refine (iInf₂_le #(S.erase k) (mem_range.2 (by omega))).trans ?_
    rw [← add_sum_erase S e hk, hS, Nat.cast_add_one]
    gcongr
    exact hA _
  · -- the mean of the e-values up to `k`
    have hmK : (σ.symm k : ℕ) < K := (σ.symm k).isLt
    refine (iInf₂_le ((σ.symm k : ℕ)) (mem_range.2 (by omega))).trans ?_
    have hek : e k = e (σ ⟨σ.symm k, hmK⟩) := by simp
    rw [hek, ← sum_insert (s := univ.filter (fun j : Fin K ↦ (j : ℕ) < σ.symm k))
      (f := fun j ↦ e (σ j)) (by simp), ← Fin.filter_val_lt_add_one hmK]
    calc (∑ j ∈ univ.filter (fun j : Fin K ↦ (j : ℕ) < σ.symm k + 1), e (σ j)) /
          ((σ.symm k : ℕ) + 1 : ℝ≥0∞)
        ≤ (∑ j ∈ univ.filter (fun j : Fin K ↦ (j : ℕ) < #S), e (σ j)) / #S := by
          simpa using hf.sum_filter_val_lt_div_le (k := σ.symm k + 1) (l := #S) (by omega)
            (by omega) hSK
      _ ≤ (∑ i ∈ S, e i) / #S := by gcongr; exact hA S

/-- **Algorithm 1 computes [VW21, (13)]** [VW21, §5]: its output at `k` is the adjusted e-value of
the arithmetic means, the smallest mean of the e-values of a set of hypotheses containing `k`. The
minimum over the sets is reached at `k` together with some of the hypotheses sorted before it. -/
lemma algorithm1_eq_adjustedEValue {Ω : Type*} {K : ℕ} (E : Fin K → Ω → ℝ≥0∞) (k : Fin K)
    (ω : Ω) : algorithm1 (fun i ↦ E i ω) k = adjustedEValue (meanECollection E) k ω := by
  refine le_antisymm (le_adjustedEValue_iff.2 fun S hS ↦ ?_) ?_
  · rw [meanECollection_def]
    exact algorithm1_le_sum_div_card _ hS
  · -- the mean at the `i`-th step is the mean over `k` and the `i` hypotheses sorted first
    unfold algorithm1
    set σ := Tuple.sort (fun i ↦ E i ω)
    refine le_iInf₂ fun i hi ↦ ?_
    have him : i ≤ σ.symm k := Nat.lt_succ_iff.1 (mem_range.1 hi)
    set T := (univ.filter (fun j : Fin K ↦ (j : ℕ) < i)).map σ.toEmbedding
    have hkT : k ∉ T := by
      simp only [T, mem_map, mem_filter, mem_univ, true_and, Equiv.toEmbedding_apply, not_exists,
        not_and]
      intro j hj hjk
      rw [← hjk, Equiv.symm_apply_apply] at him
      omega
    have hT : #T = i := by
      rw [card_map, Fin.card_filter_val_lt, min_eq_right (him.trans_lt (σ.symm k).isLt).le]
    refine (adjustedEValue_le (mem_insert_self k T)).trans_eq ?_
    rw [meanECollection_def, sum_insert hkT, card_insert_of_notMem hkT, hT, sum_map,
      Nat.cast_add_one]
    simp only [Equiv.toEmbedding_apply, σ]

/-- The output of **Algorithm 2** [VW21, Algorithm 2] at the hypothesis `k`: `e k` times the
product of the e-values smaller than `1`, which is the product of all `min (e j) 1`. -/
noncomputable def algorithm2 {ι : Type*} [Fintype ι] (e : ι → ℝ≥0∞) (k : ι) : ℝ≥0∞ :=
  (∏ j, min (e j) 1) * e k

end Vovk2021EValues
