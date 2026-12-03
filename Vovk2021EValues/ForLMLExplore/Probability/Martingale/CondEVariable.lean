/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Probability.Martingale.CondEVariable
public import Mathlib.Probability.Independence.Integration

/-!
# Products of sequential conditional e-variables over a finite set

Complements to LMLExplore's `Probability/Martingale/CondEVariable.lean`.

* An e-variable that is independent of a σ-algebra `m` is a conditional e-variable given `m`.
* For factors `X i`, `i ∈ s`, indexed by a finite subset `s` of a linear order, each a conditional
  e-variable given a σ-algebra `m i` for which the earlier factors are measurable, the expectation
  of the product is at most the mass of the measure. This is
  `ProbabilityTheory.lintegral_prod_le_of_isCondEVar` for a finite set of indices of any linear
  order instead of `Fin K`; it gives the family-wise validity of the products of sequential
  e-variables [VW21, Theorem 5.1].

## Main statements

* `ProbabilityTheory.IsEVar.isCondEVar_of_indep`: an e-variable independent of `m` is a
  conditional e-variable given `m`.
* `ProbabilityTheory.lintegral_finsetProd_le_of_isCondEVar`: products of sequential conditional
  e-variables over a finite set.

## References

* [VW21] V. Vovk and R. Wang, *E-values: calibration, combination and applications*, Ann. Statist.
  49 (2021), 1736–1754, arXiv:1912.06116v4.
-/

@[expose] public section

open MeasureTheory Finset
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {S : Set (Measure Ω)} {P : Measure Ω}

/-- An e-variable for `P` that is independent under `P` of a σ-algebra `m` is a conditional
e-variable given `m`: for `s ∈ m`, `∫⁻ ω in s, X ω ∂P = P s * ∫⁻ X ∂P ≤ P s`. -/
lemma IsEVar.isCondEVar_of_indep {X : Ω → ℝ≥0∞} {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    (hX : IsEVar X {P}) (hind : Indep (MeasurableSpace.comap X inferInstance) m P) :
    IsCondEVar X m {P} := by
  refine ⟨hX.measurable, fun Q hQ s hs ↦ ?_⟩
  rw [Set.mem_singleton_iff.1 hQ, ← lintegral_indicator (hm s hs)]
  calc ∫⁻ ω, s.indicator X ω ∂P = ∫⁻ ω, X ω * s.indicator 1 ω ∂P := by
        congr with ω
        by_cases hω : ω ∈ s <;> simp [hω]
    _ = (∫⁻ ω, X ω ∂P) * ∫⁻ ω, s.indicator 1 ω ∂P :=
        lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
          hX.measurable.comap_le hm hind (comap_measurable X) (measurable_one.indicator hs)
    _ ≤ 1 * P s := by
        rw [lintegral_indicator_one (hm s hs)]
        exact mul_le_mul' (hX.lintegral_le_one (Set.mem_singleton P)) le_rfl
    _ = P s := one_mul _

/-- **Products of sequential conditional e-variables over a finite set** [VW21, Theorem 5.1]. For
factors `X i`, `i ∈ s`, with `s` a finite subset of a linear order, such that each `X i` is a
conditional e-variable given `m i` and every earlier factor `X j`, `j < i` in `s`, is
`m i`-measurable, the expectation of the product `∏ i ∈ s, X i` under each member of the null is
at most its mass. -/
lemma lintegral_finsetProd_le_of_isCondEVar [LinearOrder ι] {s : Finset ι}
    {m : ι → MeasurableSpace Ω} (hm : ∀ i ∈ s, m i ≤ mΩ) {X : ι → Ω → ℝ≥0∞}
    (hX : ∀ i ∈ s, IsCondEVar (X i) (m i) S)
    (hXm : ∀ i ∈ s, ∀ j ∈ s, j < i → Measurable[m i] (X j)) (hP : P ∈ S) :
    ∫⁻ ω, ∏ i ∈ s, X i ω ∂P ≤ P Set.univ := by
  -- induction on `s`, the largest index last: the product of the others is known before it
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have has : a ∉ s := fun h ↦ lt_irrefl a (ha a h)
    have hsa : s ⊆ insert a s := subset_insert a s
    simp_rw [prod_insert has, mul_comm (X a _)]
    have hmeas : Measurable[m a] fun ω ↦ ∏ i ∈ s, X i ω :=
      Finset.measurable_prod _ fun j hj ↦ hXm a (mem_insert_self a s) j (hsa hj) (ha j hj)
    exact ((hX a (mem_insert_self a s)).lintegral_mul_le (hm a (mem_insert_self a s)) hP
      hmeas).trans (ih (fun i hi ↦ hm i (hsa hi)) (fun i hi ↦ hX i (hsa hi))
        fun i hi j hj ↦ hXm i (hsa hi) j (hsa hj))

end ProbabilityTheory
