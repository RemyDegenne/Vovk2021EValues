/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Order.CompleteLattice.Basic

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

## References

* [VW21] V. Vovk and R. Wang, *E-values: calibration, combination and applications*, Ann. Statist.
  49 (2021), 1736–1754, arXiv:1912.06116v4.
-/

@[expose] public section

open Finset
open scoped ENNReal

namespace Vovk2021EValues

/-- The output of **Algorithm 1** [VW21, Algorithm 1] at the hypothesis `k`: with `σ` the sorting
permutation of the e-values and `m` the sorted position of `k`, the minimum over `i ≤ m` of the
mean of `e k` and the `i` smallest e-values. -/
noncomputable def algorithm1 {K : ℕ} (e : Fin K → ℝ≥0∞) (k : Fin K) : ℝ≥0∞ :=
  ⨅ i ∈ range (((Tuple.sort e).symm k : ℕ) + 1),
    (e k + ∑ j ∈ univ.filter (fun j : Fin K ↦ (j : ℕ) < i), e (Tuple.sort e j)) / ((i : ℝ≥0∞) + 1)

/-- The output of **Algorithm 2** [VW21, Algorithm 2] at the hypothesis `k`: `e k` times the
product of the e-values smaller than `1`, which is the product of all `min (e j) 1`. -/
noncomputable def algorithm2 {ι : Type*} [Fintype ι] (e : ι → ℝ≥0∞) (k : ι) : ℝ≥0∞ :=
  (∏ j, min (e j) 1) * e k

end Vovk2021EValues
