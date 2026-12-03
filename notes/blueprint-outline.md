# Blueprint outline: Vovk and Wang, *E-values: calibration, combination and applications*

Source: `source/arXiv-1912.06116v4/arXiv.tex` (arXiv v4, the Annals of Statistics version). Key
`[VW21]`. Numbering: one counter per section, shared by all environments (Proposition 2.1,
Proposition 2.2, Remark 2.3, Proposition 3.1, Theorem 3.2, ...). Equations are numbered
consecutively in the main text, (1) to (24), and by appendix after it, (A.1), (B.1), ... The appendices are A (comparisons
with the literature), B (history and other calibrators), C (infinite e-values), D (atomless
spaces), E (domination structure of e-merging functions), F (maximin view), G (cross-merging),
H (experiments), I (FACT algorithm).

## Scope

The main text, Sections 2 to 6, without the experiments (Section 7). Of the appendices, only the
results that the main text states or uses as facts:

- Proposition C.1, by which e-merging functions on `[0, ∞)^K` and on `[0, ∞]^K` are the same
  objects (Sections 3 and 4 rely on it);
- Proposition E.5, every e-merging function is dominated by an admissible one, stated in
  Section 3 as "a fundamental fact about admissibility".

The appendix material that the main text uses only inside proofs is not formalized: the proof of
Theorem 3.2 (Propositions E.1, E.3, E.4, E.6, Corollary E.2) and the existence of random objects
on atomless spaces (Lemma D.1). LMLExplore proves Theorem 3.2 by another route, the domination of
every e-merging function by a weighted mean [Wan25, Theorem 1], and states merging functions
through the joint laws of the e-values, so that no atomless probability space is needed.
Appendices B, D (apart from Lemma D.1), F and G are out of scope.

## Modelling

LMLExplore (`LMLExplore/EValues/`) already has the objects of the paper, in a more general form
that the headline statements use: LMLExplore's definitions are used wherever they exist, never
local copies.

- **Values.** E-values and p-values are `ℝ≥0∞`-valued. E-variables are Statlib's
  `ProbabilityTheory.IsEVar X S` for a set `S` of measures, p-variables LMLExplore's
  `ProbabilityTheory.IsPVar p S` (`P {p ≤ α} ≤ α` for all `α : ℝ≥0∞`). For one probability space
  `(Ω, Q)` of the paper, `S = {Q}`.
- **"For any probability space".** The paper's calibrators and merging functions are defined by a
  universal quantifier over probability spaces. LMLExplore defines merging functions through laws:
  `IsEMerging F` asks `∫⁻ F ∂μ ≤ 1` for every probability measure `μ` on `ι → ℝ≥0∞` whose
  coordinates have expectation at most `1`, and proves the equivalence with the quantifier over
  spaces and nulls (`isEMerging_iff_forall_isEVar`). Statements that quantify over probability
  spaces use `Ω : Type` (the paper's spaces are sets).
- **Monotonicity.** The paper's merging functions are increasing Borel functions. LMLExplore's are
  measurable and need not be monotone ([Cle26]); domination and admissibility compare values at
  finite arguments `ι → ℝ≥0`. Statements about every merging function are then more general than
  the paper's (`broadMatch`). Admissibility is maximality among all measurable merging functions,
  which for an increasing function is the paper's notion, since every e-merging function is
  dominated by a weighted mean, an increasing one.
- **Infinite arguments.** The paper works on `[0, ∞)^K` and extends to `[0, ∞]^K` by `∞`
  (Proposition C.1). LMLExplore's functions live on `ι → ℝ≥0∞`; statements about values use
  `fun i ↦ (e i : ℝ≥0∞)` for `e : ι → ℝ≥0`.
- **K.** The paper fixes `K ≥ 2` and indexes by `{1, …, K}`. The statements use a finite type `ι`
  (nonempty where a division by `K` needs it), except for the algorithms of Section 5, which sort
  or read the e-values in order and use `Fin K`.
- **Calibrators.** LMLExplore's `IsPToECalibrator f` (antitone `f : ℝ≥0∞ → ℝ≥0∞`, zero on
  `(1, ∞]`, `∫₀¹ f ≤ 1`) is the paper's characterization; the paper's definition (turns every
  p-variable on every probability space into an e-variable) is the left side of
  Proposition 2.1. E-to-p calibrators are new: `IsEToPCalibrator g`, the paper's
  definition with `Ω : Type`.
- **Multiple testing.** Hypotheses `H : Fin K → Set (Measure Ω)`; LMLExplore's
  `IsFamilyWiseValid E H` (under every probability measure `P`, the largest `E k` over the true
  nulls `trueNulls H P` has expectation at most `1`) is the paper's family-wise validity, by
  `isFamilyWiseValid_iff_exists_le` (the form with a conditional e-variable `(E_Q)_Q`).
- **P-merging functions** are new (`IsPMerging`): measurable `F` such that `F` is a
  p-variable for the null of the laws on `[0, 1]^ι` whose marginals are super-uniform
  (`superUniformNull`). Dominance compares values on `[0, 1]^ι`. Monotonicity is not required,
  so that admissibility of Bonferroni's function among all of them is stronger than the paper's.

## Part I: the paper (`Vovk2021EValues/VW2021/`, namespace `Vovk2021EValues`)

### Chapter "Calibration" (Section 2) — `chapters/calibration.tex`

- `def:calibrator` (paper, §2): calibrators; Lean: the left side of `prop:2.1`, and
  `ProbabilityTheory.IsPToECalibrator` (exists).
- `prop:2.1` **Proposition 2.1.** (a) An antitone `f` on `[0, 1]` turns every `[0, 1]`-valued
  p-variable on every probability space into an e-variable iff `∫₀¹ f ≤ 1`.
  (b) A calibrator is admissible iff it is upper semicontinuous, `f 0 = ∞` and `∫₀¹ f = 1`.
  Lean: `proposition_2_1_iff`, `proposition_2_1_admissible_iff` (file `Proposition2_1.lean`).
  Uses: `IsPToECalibrator.isEVar_comp`, `isPToECalibrator_iff_isEVar`,
  `isAdmissiblePToECalibrator_iff` (exist).
- `ex:calibrators` (§2, (2.1)–(2.2)): `κ p^{κ-1}` and their mixture `F`. Exists:
  `isPToECalibrator_powCalibrator`, `isAdmissiblePToECalibrator_powCalibrator`,
  `powMixCalibrator_ofReal`. Secondary (not a headline result).
- `def:etop` (§2): e-to-p calibrators. Lean: `IsEToPCalibrator` (new, `EToP.lean`).
- `lem:etop-iff` (§2, Proposition 2.2): the e-to-p calibrators are the antitone `g ≤ 1` with
  `min 1 t⁻¹ ≤ g`, and it is enough to test them on the unit interval. Lean:
  `isEToPCalibrator_iff`, `isEToPCalibrator_iff_isPVar_comp` (`EToP.lean`). Uses `lem:etop-valid`,
  `lem:etop-le`.
- `prop:2.2` **Proposition 2.2.** `t ↦ min 1 t⁻¹` is an e-to-p calibrator; it is below every
  e-to-p calibrator; it is the only admissible one (`Minimal IsEToPCalibrator`). Lean:
  `proposition_2_2_isEToPCalibrator`, `proposition_2_2_le`, `proposition_2_2_minimal_iff`.
  Uses: `lem:etop-iff`.
- `rem:2.3` Remark 2.3: a calibrator satisfies `f p ≤ p⁻¹` (exists:
  `IsPToECalibrator.le_inv`), with equality at `p ∈ (0, 1]` only for `f = 𝟙[0, p] / p` on
  `(0, ∞]` (erratum E6: not at `0`). Secondary; Lean:
  `IsPToECalibrator.eq_indicator_of_eq_inv` (`ForLMLExplore/EValues/Calibrator.lean`, item R11).

### Chapter "Merging e-values" (Section 3 and Propositions C.1, E.5) — `chapters/merging.tex`

- `def:emerging` (§3): e-merging functions, domination, admissibility. Lean: `IsEMerging`,
  `IsAdmissibleEMerging` (exist).
- `prop:C.1` **Proposition C.1.** For an e-merging (resp. ie-merging) `F`, the function `F'`
  equal to `F` at finite arguments and `∞` elsewhere is e-merging (resp. ie-merging) and
  dominates `F`, and neither takes the value `∞` at finite arguments. Lean:
  `proposition_C_1`, `proposition_C_1_ie` (`PropositionC_1.lean`). Uses: `IsEMerging.of_le`,
  `IsEMerging.lt_top`, `IsIEMerging.of_le` (exist).
- `prop:E.5` **Proposition E.5.** Every e-merging function is dominated by an admissible one.
  Lean: `proposition_E_5`. Uses: `IsEMerging.exists_isAdmissibleEMerging_le` (exists).
- `prop:3.1` **Proposition 3.1.** The arithmetic mean essentially dominates every symmetric
  e-merging function. Lean: `proposition_3_1`. Uses: `IsEMerging.le_sum_div_card_of_symmetric`.
- `thm:3.2` **Theorem 3.2.** A symmetric e-merging function is dominated by `λ + (1 - λ) M_K` for
  some `λ ∈ [0, 1]`; it is admissible iff it equals `λ + (1 - λ) M_K` with `λ = F 0`. Lean:
  `theorem_3_2_exists_le`, `theorem_3_2_admissible_iff`. Uses:
  `IsEMerging.exists_le_add_mul_sum_div_card`, `isAdmissibleEMerging_iff_of_symmetric`.

### Chapter "Merging independent e-values" (Section 4) — `chapters/independent.tex`

- `def:iemerging` (§4): ie-merging functions. Lean: `IsIEMerging`, `IsAdmissibleIEMerging`.
- `prop:4.1` **Proposition 4.1.** An increasing Borel `F` with `E[F(E)] = 1` for every vector of
  e-variables (resp. independent e-variables) with means `1` is an admissible e-merging (resp.
  ie-merging) function. Lean: `proposition_4_1`, `proposition_4_1_ie`. Uses `lem:exact-merging`
  and `lem:exact-iemerging` (Part II), and `IsPreciseIEMerging.isAdmissibleIEMerging` (exists).
- `ex:ustat` (§4): the product and the U-statistics `U_n` and their convex mixtures are
  admissible ie-merging functions. Exists: `isAdmissibleIEMerging_prod`,
  `isAdmissibleIEMerging_sum_mul_uStatistic`. Secondary.
- `prop:4.2` **Proposition 4.2.** The product weakly dominates every ie-merging function. Lean:
  `proposition_4_2`. Uses: `IsIEMerging.le_prod` (exists).
- `rem:4.3` Remark 4.3: `(e₁/(1+e₁) + e₂/(1+e₂))(1 + e₁e₂)/2` is an admissible ie-merging function
  that is not a convex mixture of U-statistics. Secondary, new. Lean: `remark43Merging`,
  `isAdmissibleIEMerging_remark43Merging` (precise, so admissible, with no monotonicity),
  `remark43Merging_ne_sum_mul_uStatistic`,
  `exists_isAdmissibleIEMerging_not_le_sum_mul_uStatistic` (`Remark4_3.lean`).
- `rem:se` (§4, "Testing with martingales"): convex mixtures of U-statistics are se-merging, and
  the product weakly dominates every se-merging function. Secondary; partly exists
  (`IsSEMerging.isIEMerging`, `isSEMerging_martingaleMerging`). The rest is Part II
  (`lem:ustat-se`, `lem:se-le-prod`, `lem:se-perm`, R13):
  `isAdmissibleSEMerging_sum_mul_uStatistic`, `IsSEMerging.le_prod`,
  `isEVar_sum_mul_uStatistic_of_perm` (`ForLMLExplore/EValues/Merging/Sequential.lean`).

### Chapter "Multiple testing" (Section 5) — `chapters/multiple.tex`

- `def:fwv` (§5): family-wise validity. Lean: `IsFamilyWiseValid`, with the paper's form
  `isFamilyWiseValid_iff_exists_le` (exist).
- `def:alg1` Algorithm 1. Lean: `algorithm1 (e : Fin K → ℝ≥0∞) (k : Fin K)`, with the
  sorting permutation `Tuple.sort e`: at the position `m` of `k`,
  `⨅ i ≤ m, (e k + (sum of the i smallest values)) / (i + 1)` (`Algorithms.lean`).
- `lem:alg1-eq` (§5, after Theorem 5.1): Algorithm 1 computes (13), `E*_k = min_{I ∋ k} M(E_I)`:
  `algorithm1 e k = adjustedEValue (meanECollection E) k ω`. Uses `adjustedEValue_meanECollection`.
- `def:alg2` Algorithm 2. Lean: `algorithm2 e k = (∏ j, min (e j) 1) * e k`.
- `thm:5.1` **Theorem 5.1.** Algorithms 1 and 2 are family-wise valid; Algorithm 2 for base
  e-variables that are sequential under every `Q` (in the order of the indices, among the true
  nulls of `Q`). Lean: `theorem_5_1_algorithm1`, `theorem_5_1_algorithm2`. Uses
  `isFamilyWiseValid_adjustedEValue`, `lem:alg1-eq`, `lem:seq-prod` (Part II).

### Chapter "Merging p-values" (Section 6) — `chapters/pmerging.tex`

- `def:pmerging` (§6): p-merging functions, domination, admissibility. Lean: `pMergingNull`,
  `IsPMerging`, `IsAdmissiblePMerging`, `bonferroni` (`PMerging.lean`).
- `lem:pmerging-coord`: the coordinates are p-variables for the joint laws of p-values. Lean:
  `isPVar_apply_pMergingNull` (`PMerging.lean`).
- `lem:bonferroni-ineq`: Bonferroni's inequality, `K min_k P_k` is a p-variable for any p-variables
  `P_1, …, P_K`. Lean: `isPVar_card_mul_iInf` (`PMerging.lean`); it extends LMLExplore's
  `IsPVar.two_mul_min`, and stays with R9 (merging dependent p-values is outside the EValues
  roadmap).
- `lem:bonferroni-pmerging`: the Bonferroni function is p-merging. Lean: `isPMerging_bonferroni`.
- `lem:bonferroni-law`: the law with mass `c` at each `u^k = (1, …, c, …, 1)`, mass `ε` at `v` and
  the rest at `(1, …, 1)` is a joint law of p-values when `c + ε ≤ min v`, `Kc + ε ≤ 1`. Lean:
  `sum_dirac_update_mem_pMergingNull`.
- `prop:6.1` **Proposition 6.1.** The Bonferroni p-merging function `K min p ∧ 1` is admissible.
  Lean: `proposition_6_1`. Route: for `G ≤ B` with `a = G v < B v`, take `c = a / K`,
  `ε = min (min v - c) (1 - a)` and the law of `lem:bonferroni-law`, which gives mass `a + ε` to
  `{G ≤ a}`. One case and no monotonicity, where the paper puts `ε` at `(min v, …, min v)` and
  uses that `G` is increasing, in two cases.
- `ex:ruger` (§6, "Connections to e-merging functions"): `(k/K) e_[k]` is a precise, inadmissible
  e-merging function; `(K^{1/r-1} ∧ 1) M_{r,K}` is a precise e-merging function, admissible iff
  `r = 1`; `max_k (k/K) e_[k]` is e-merging. Secondary, new.

## Part II: prerequisites (`Vovk2021EValues/ForLMLExplore/`, LMLExplore's layout)

- `lem:etop-valid` (`ForLMLExplore/EValues/Calibrator.lean`): `min 1 E⁻¹` is a p-variable for
  every e-variable `E` (`IsEVar.isPVar_min_one_inv`), by Markov's inequality.
- `lem:etop-le` (`ForLMLExplore/EValues/Calibrator.lean`, namespace `ProbabilityTheory`): a
  `g` (antitone or not) such that `g ∘ E` is a p-variable for every e-variable `E` on `[0, 1]`
  with Lebesgue measure satisfies `min 1 t⁻¹ ≤ g t` [RW, Proposition 2.4; VW21, Proposition 2.2]
  (`min_one_inv_le_of_isPVar_comp`). The two-point e-variable `t 𝟙{x ≤ t⁻¹}`. LMLRoadmaps target
  EValues 0.2 (its e-to-p bullet).
- `lem:exact-merging` (`ForLMLExplore/EValues/Merging.lean`): a measurable `F`, nondecreasing at
  finite arguments, with `∫⁻ F ∂μ = 1` for every probability `μ` whose coordinates have
  expectation `1`, is an admissible e-merging function [VW21, Proposition 4.1]. Shift each
  coordinate up to mean `1`; a law with an atom at any finite point and means `1`. Target
  EValues 7.1–7.2.
- `lem:exact-iemerging` (`ForLMLExplore/EValues/Merging/Independent.lean`): the same with products
  of laws gives a precise ie-merging function [VW21, Proposition 4.1]. Target EValues 7.2.
- `lem:seq-prod` (`ForLMLExplore/EValues/MultipleTesting/ClosedTesting.lean`): the products of
  Algorithm 2 are family-wise valid when, under every probability measure, the e-variables of the
  true nulls are sequential in the order of the indices; independent e-variables are sequential,
  which gives LMLExplore's `isFamilyWiseValid_prod_min_mul`. A refactor of that theorem
  (generalization of its hypothesis); the product of sequential e-variables is an e-variable by
  the tower property (`IsCondEVar`).

## Dependencies on the libraries

LMLExplore (pinned `eed76f7`): `EValues/Calibrator.lean`, `EValues/PVariable.lean`,
`EValues/Null/SuperUniform.lean`, `EValues/Merging.lean`, `EValues/Merging/Independent.lean`,
`EValues/Merging/Independent/TwoPoint.lean`, `EValues/Merging/Sequential.lean`,
`EValues/MultipleTesting/ClosedTesting.lean`, `EValues/MultipleTesting/ClosedEBH.lean`,
`Probability/Martingale/CondEVariable.lean`. Statlib: `IsEVar`. Mathlib: `Tuple.sort`,
`Measure.pi`, `Measure.dirac`.
