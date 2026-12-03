/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Fin

/-!
# Sums of the smallest values of a monotone family indexed by `Fin n`

For a monotone family `f : Fin n → M`, the first `k` values `f 0, …, f (k - 1)` are its `k`
smallest values. Their sum is at most the sum of `f` over any set of `k` indices, and, for
`ℝ≥0∞`-valued families, their mean grows with `k`. These are the two facts behind the
computation of the adjusted arithmetic means of e-values by sorting them [VW21, §5, Algorithm 1].

## Main statements

* `Monotone.sum_filter_val_lt_card_le`: the sum of the first `#A` values of a monotone family is
  at most its sum over `A`.
* `Monotone.sum_filter_val_lt_div_le`: the mean of the first `k` values of a monotone
  `ℝ≥0∞`-valued family is nondecreasing in `k`.

## References

* [VW21] V. Vovk and R. Wang, *E-values: calibration, combination and applications*, Ann. Statist.
  49 (2021), 1736–1754, arXiv:1912.06116v4.
-/

public section

open Finset
open scoped ENNReal

/-- The indices below `k + 1` are those below `k` and `k` itself. -/
lemma Fin.filter_val_lt_add_one {n k : ℕ} (hk : k < n) :
    univ.filter (fun j : Fin n ↦ (j : ℕ) < k + 1) =
      insert ⟨k, hk⟩ (univ.filter fun j : Fin n ↦ (j : ℕ) < k) := by
  ext j
  simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
  omega

/-- A sum `S` of `n` terms at most `x` has mean at most its mean with `x` added:
`S / n ≤ (S + x) / (n + 1)`. -/
lemma ENNReal.div_le_add_div_add_one {S x : ℝ≥0∞} {n : ℕ} (hn : n ≠ 0) (h : S ≤ n * x) :
    S / n ≤ (S + x) / (n + 1) := by
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn
  calc S / n = S / n * (n + 1) / (n + 1) :=
        (ENNReal.mul_div_cancel_right (by simp) (by simp)).symm
    _ = (S + S / n) / (n + 1) := by
        rw [mul_add_one, ENNReal.div_mul_cancel hn0 (ENNReal.natCast_ne_top n)]
    _ ≤ (S + x) / (n + 1) := by
        gcongr
        exact ENNReal.div_le_of_le_mul' h

namespace Monotone

variable {n : ℕ}

/-- **The smallest values have the smallest sum**: for a monotone family `f : Fin n → M`, the sum
of its first `#A` values is at most its sum over `A`. -/
lemma sum_filter_val_lt_card_le {M : Type*} [AddCommMonoid M] [PartialOrder M]
    [IsOrderedAddMonoid M] {f : Fin n → M} (hf : Monotone f) (A : Finset (Fin n)) :
    ∑ j ∈ univ.filter (fun j : Fin n ↦ (j : ℕ) < #A), f j ≤ ∑ j ∈ A, f j := by
  -- add the largest index of `A` last: it is at least the number of the others
  refine Finset.induction_on_max A (by simp) fun a A ha ih ↦ ?_
  have haA : a ∉ A := fun h ↦ lt_irrefl a (ha a h)
  have hA : #A ≤ a := by
    rw [← Fin.card_Iio a]
    exact card_le_card fun x hx ↦ mem_Iio.2 (ha x hx)
  rw [card_insert_of_notMem haA, Fin.filter_val_lt_add_one (hA.trans_lt a.isLt),
    sum_insert (by simp), sum_insert haA]
  exact add_le_add (hf (Fin.le_def.2 hA)) ih

/-- **The mean of the smallest values grows with their number**: for a monotone family
`f : Fin n → ℝ≥0∞` and `0 < k ≤ l ≤ n`, the mean of the first `k` values is at most the mean of
the first `l` values. -/
lemma sum_filter_val_lt_div_le {f : Fin n → ℝ≥0∞} (hf : Monotone f) {k l : ℕ} (hk : 0 < k)
    (hkl : k ≤ l) (hl : l ≤ n) :
    (∑ j ∈ univ.filter (fun j : Fin n ↦ (j : ℕ) < k), f j) / k ≤
      (∑ j ∈ univ.filter (fun j : Fin n ↦ (j : ℕ) < l), f j) / l := by
  induction l, hkl using Nat.le_induction with
  | base => exact le_rfl
  | succ l hkl ih =>
    refine (ih (by omega)).trans ?_
    have hln : l < n := by omega
    rw [Fin.filter_val_lt_add_one hln, sum_insert (by simp), add_comm, Nat.cast_add_one]
    -- the new value `f l` is at least each of the first `l` values
    refine ENNReal.div_le_add_div_add_one (by omega) ?_
    calc ∑ j ∈ univ.filter (fun j : Fin n ↦ (j : ℕ) < l), f j
        ≤ ∑ _j ∈ univ.filter (fun j : Fin n ↦ (j : ℕ) < l), f ⟨l, hln⟩ :=
          sum_le_sum fun j hj ↦ hf (by rw [Fin.le_def]; simp at hj ⊢; omega)
      _ = l * f ⟨l, hln⟩ := by
          rw [sum_const, Fin.card_filter_val_lt, min_eq_right hln.le, nsmul_eq_mul]

end Monotone
