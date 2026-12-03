# Paper roadmap: E-values: calibration, combination and applications

Paper: RemyDegenne/Vovk2021EValues · LMLExplore eed76f75487f · LMLRoadmaps 942eb2f42a39 · Refreshed 2026-12-03

## Items

| Id | Item | Tag | Link | Status | Files |
|---|---|---|---|---|---|
| R1 | P-to-e calibrators, their characterization and the admissible ones | exists | `ProbabilityTheory.IsPToECalibrator` | – | |
| R2 | E-merging functions, their domination by weighted means and the symmetric minimal complete class | exists | `ProbabilityTheory.IsEMerging` | – | |
| R3 | ie-merging functions, the weak domination by the product and the admissible U-statistics | exists | `ProbabilityTheory.IsIEMerging` | – | |
| R4 | Family-wise validity and the adjusted e-values of arithmetic means | exists | `ProbabilityTheory.IsFamilyWiseValid` | – | |
| R5 | Every e-to-p calibrator is at least `t ↦ min 1 t⁻¹` | target | EValues 0.2 | PR #761 | `ForLMLExplore/EValues/Calibrator.lean` |
| R6 | Increasing merging functions with expectation one under all laws with means one are admissible e-merging and ie-merging functions | target | EValues 7.2 | proved | `ForLMLExplore/EValues/Merging.lean`, `ForLMLExplore/EValues/Merging/Independent.lean` |
| R7 | Family-wise validity of the products of Algorithm 2 for sequential e-variables | refactor | `ProbabilityTheory.isFamilyWiseValid_prod_min_mul` | PR #762 | `ForLMLExplore/EValues/MultipleTesting/ClosedTesting.lean`, `ForLMLExplore/Probability/Martingale/CondEVariable.lean` |
| R8 | E-to-p calibrators defined by validity on every probability space | paper | | proved | `VW2021/EToP.lean` |
| R9 | P-merging functions through laws, their admissibility, and Bonferroni's function | paper | | proved | `VW2021/PMerging.lean` |
| R10 | Algorithms 1 and 2 of Section 5, and Algorithm 1 as the adjusted e-value of the means | paper | | proved | `VW2021/Algorithms.lean` |
| R11 | A p-to-e calibrator equal to `x⁻¹` at a point `p ∈ (0, 1]` is `p⁻¹ 𝟙[0, p]` away from `0` | staged | S1 | proved | `ForLMLExplore/EValues/Calibrator.lean` |
| R12 | Sums and means of the smallest values of a monotone family indexed by `Fin n` | staged | S2 | proved | `ForLMLExplore/Algebra/Order/BigOperators/Fin.lean` |
| R13 | The U-statistics and their mixtures are admissible se-merging functions, and the product weakly dominates every se-merging function | target | EValues 7.2 | proved | `ForLMLExplore/EValues/Merging/Sequential.lean` |

## Notes

- R1: `Calibrator.lean` of LMLExplore: `isPToECalibrator_iff_isEVar`, `IsPToECalibrator.isEVar_comp`,
  `isAdmissiblePToECalibrator_iff`, and the power calibrators and their mixture.
- R2: `Merging.lean` of LMLExplore: `IsEMerging.le_sum_div_card_of_symmetric` (Proposition 3.1),
  `IsEMerging.exists_le_add_mul_sum_div_card` and `isAdmissibleEMerging_iff_of_symmetric`
  (Theorem 3.2), `IsEMerging.exists_isAdmissibleEMerging_le` (Proposition E.5),
  `IsEMerging.lt_top` and `IsEMerging.of_le` (Proposition C.1).
- R3: `Merging/Independent.lean` and `Merging/Independent/TwoPoint.lean` of LMLExplore:
  `IsIEMerging.le_prod` (Proposition 4.2), `IsPreciseIEMerging.isAdmissibleIEMerging` (half of
  Proposition 4.1), `isAdmissibleIEMerging_sum_mul_uStatistic`.
- R4: `MultipleTesting/ClosedTesting.lean` of LMLExplore: `isFamilyWiseValid_iff_exists_le`,
  `isFamilyWiseValid_adjustedEValue`, `adjustedEValue_meanECollection`.
- R5: EValues 0.2, its e-to-p bullet, states the domination for an antitone `g` with `g ∘ E` a
  p-variable for every e-variable `E` on the unit interval, with no definition of e-to-p
  calibrators; the port goes to LMLExplore's `EValues/Calibrator.lean`, without R8's definition.
  The item is `IsEVar.isPVar_min_one_inv` and `min_one_inv_le_of_isPVar_comp`, the first section
  of the file; the latter needs no monotonicity of `g`, and the theorem of EValues 0.2 is the case
  of an antitone `g`. PR #761 places it in LMLExplore's `EValues/PVariable.lean` instead, as
  `IsEVar.isPVar_comp` (any measurable `f ≥ min 1 t⁻¹`, of which `IsEVar.isPVar_min_one_inv` is
  the case `f t = min 1 t⁻¹`), `min_one_inv_le_of_isPVar_comp` and their equivalence
  `isPVar_comp_iff_min_one_inv_le`; the bump replaces the local section by them.
- R6: EValues 7.2 cites [VW21, Propositions 4.1–4.2]; LMLExplore has the step from precise to
  admissible for ie-merging functions. The port adds the step from monotonicity at finite
  arguments and expectation one under the laws with means one to the merging property, for
  e-merging and ie-merging functions, and the admissibility of such e-merging functions
  (admissibility is read at finite arguments, `isAdmissibleEMerging_iff_isAdmissible`).
  Proved: `isEMerging_of_monotone_of_lintegral_le_one` and
  `isIEMerging_of_monotone_of_lintegral_pi_le_one` (the merging property needs only an integral at
  most `1` under the laws with means `1`), through the shift `lintegral_le_lintegral_map_add`;
  `IsEVar.isAdmissibleEVar_mergingNull` (an e-variable for any merging null, exact under members
  charging every finite point, is admissible; no monotonicity), whose case for e-merging functions
  is `IsEMerging.isAdmissibleEMerging_of_lintegral_eq_one`, with the products of Bernoulli laws of
  `exists_pi_lintegral_id_eq_one`; `isAdmissibleEMerging_of_monotone_of_lintegral_eq_one` and
  `isAdmissibleIEMerging_of_monotone_of_lintegral_pi_eq_one` combine them. LMLExplore's
  `IsPreciseIEMerging.isAdmissibleIEMerging` is a case of `IsEVar.isAdmissibleEVar_mergingNull`;
  the port can derive it from it.
- R7: generalize the hypothesis of `isFamilyWiseValid_prod_min_mul` from independence of the
  e-variables of the true nulls to their being sequential in the order of the indices (each a
  conditional e-variable, `IsCondEVar`, given those before it), with `ι` a linear order, and
  derive the independent case. No new name is needed; the existing theorem keeps its name with
  the weaker hypothesis, or becomes a corollary of the sequential one. EValues 8.3 cites the
  family-wise valid adjustments of [VW21, Theorem 5.1]. Proved: the sequential version is
  `isFamilyWiseValid_prod_min_mul_of_isCondEVar` (`[LinearOrder ι]`), on top of
  `lintegral_finsetProd_le_of_isCondEVar` (the products of sequential conditional e-variables over
  a `Finset` of a linear order, which generalizes `lintegral_prod_le_of_isCondEVar` from `Fin K`)
  and `IsEVar.isCondEVar_of_indep`; independence gives sequentiality by
  `isCondEVar_of_iIndepFun_trueNulls`, so that `isFamilyWiseValid_prod_min_mul` is a corollary
  (see the module docstring of the `ClosedTesting.lean` file). LMLExplore's theorem has no order on
  `ι`: the port can keep its statement and take the order of `Fintype.equivFin ι`
  (`LinearOrder.lift'`) in its proof. PR #762 does so, also derives the adjusted products for
  sequential e-variables (`isFamilyWiseValid_adjustedEValue_prod_of_isCondEVar`), states
  `IsEVar.isCondEVar_of_indep` for a set of measures (independence under each member), and derives
  LMLExplore's `Fin K` products from the finite-set ones.
- R9: the LMLRoadmaps EValues roadmap places the merging of dependent p-values [RW, Chapter 12]
  outside its scope, so this stays in the paper. This includes Bonferroni's inequality for `K`
  p-variables, `isPVar_card_mul_iInf`, which extends LMLExplore's `IsPVar.two_mul_min` from two
  p-variables; the coordinates of the joint laws of p-values are p-variables
  (`isPVar_apply_pMergingNull`).
- R10: `algorithm1_eq_adjustedEValue` identifies Algorithm 1 with LMLExplore's
  `adjustedEValue (meanECollection E)`; it compares each set directly with a term of the
  algorithm, through R12, rather than through `adjustedEValue_meanECollection`.
- R11: `IsPToECalibrator.mul_add_tsub_mul_le_one` and `IsPToECalibrator.eq_indicator_of_eq_inv`,
  the last section of `ForLMLExplore/EValues/Calibrator.lean`, which R5 shares; [VW21, Remark 2.3].
  EValues 0.2 lists the calibrator results it asks for, and this one is not among them.
- R12: `Monotone.sum_filter_val_lt_card_le` (the first `#A` values of a monotone family have a sum
  at most its sum over `A`, in any ordered additive monoid) and `Monotone.sum_filter_val_lt_div_le`
  (the mean of the first `k` values of a monotone `ℝ≥0∞`-valued family grows with `k`); only R10
  uses them.
- R13: EValues 7.2 defines se-merging functions and asks for the martingale merging functions
  as the admissible ones [VW24, Corollary 1], and for the U-statistics as admissible ie-merging
  functions [VW21, Propositions 4.1–4.2]; this is the se-merging side of [VW21, §4] ("Testing with
  martingales"), which the paper uses to justify the product for sequential e-values. The port
  goes to LMLExplore's `EValues/Merging/Sequential.lean`, after the admissible se-merging
  functions: `isSEMerging_tsum_mul`, `prod_mem_eq_martingaleMerging` (the product over a set of
  indices is the martingale merging function with the bets `1` on the set and `0` elsewhere),
  `isSEMerging_prod_mem`, `isSEMerging_prod`, `isSEMerging_uStatistic`,
  `isSEMerging_sum_mul_uStatistic`, `isAdmissibleSEMerging_uStatistic`,
  `isAdmissibleSEMerging_prod`, `isAdmissibleSEMerging_sum_mul_uStatistic`,
  `IsSEMerging.le_prod` (it imports `Merging/Independent/TwoPoint.lean`, which does not import
  `Sequential.lean`), `IsSEMerging.isEVar_comp_of_perm` (a symmetric se-merging function merges
  e-variables sequential in the order of a permutation) and `isEVar_sum_mul_uStatistic_of_perm`;
  `uStatistic_comp_perm` belongs next to `uStatistic` in `Merging/Independent.lean`. The mixtures
  take weights on `Fin (K + 1)`, where `isAdmissibleIEMerging_sum_mul_uStatistic` has
  `Fin (Fintype.card ι + 1)`.

## Proposed targets

### S1. Calibrators that attain the bound `x ↦ x⁻¹`

A p-to-e calibrator `f` satisfies `f x ≤ x⁻¹` (`IsPToECalibrator.le_inv`). Prove that for
`0 ≤ a ≤ b ≤ 1`, `a f a + (b - a) f b ≤ ∫₀¹ f ≤ 1`, and deduce that if `f p = p⁻¹` for some
`p ∈ (0, 1]`, then `f x = p⁻¹ 𝟙[0, p] x` for every `x ∈ (0, ∞]`: the bound is attained at a
point only by the calibrator that bets everything on `{p-value ≤ p}` [VW21, Remark 2.3]. Place it
in `EValues/Calibrator.lean`, after `IsPToECalibrator.le_inv`.

### S2. Adjusted arithmetic means by sorting

For e-values `E i`, `i : Fin K`, sorted increasingly by a permutation `σ` (Mathlib's
`Tuple.sort`), the adjusted e-value of the mean e-collection at `k`, with `m` the sorted position
of `k`, is the minimum over `i ≤ m` of the mean of `E k` and the `i` smallest e-values
[VW21, §5, Algorithm 1 and (13)]: the closed formula behind the `O(K log K)` computation of the
family-wise valid adjustments of the arithmetic means (EValues 8.3). It needs two order facts:
for a monotone family indexed by `Fin n` (or a finite linear order), the sum of its first `#A`
values is at most its sum over `A`, and the mean of its first `k` values is nondecreasing in `k`.
