# Comparator setup

Machine-checkable verification, with comparator (Lean's `lake comparator`, formerly
[leanprover/comparator](https://github.com/leanprover/comparator)),
that this repository proves the headline results claimed in [`formalization.yaml`](../formalization.yaml)
without having to read or trust the Lean development in `Vovk2021EValues/`.

**Status.** 2026-12-03, end of phase 1: the 17 challenges are generated and compile
(`lake build Comparator`). Four are proved by the project (`proposition_2_1_admissible_iff`,
`proposition_3_1`, `theorem_3_2_exists_le`, `proposition_4_2`); `scripts/comparator-verify.sh` has
not been run yet.

Each challenge is one file that imports modules of LMLExplore, LML, Tau Ceti and Mathlib only (those
the project uses), no project modules and no sibling helpers.

## The trust story

For each headline theorem `Vovk2021EValues.<name>` there is a challenge file `Challenge_<name>.lean` and a
config `<name>.json`; the list is `targets.txt`:

| paper result | challenge(s) |
|---|---|
| Proposition 2.1 (calibrators: integral at most one) | `proposition_2_1_iff` |
| Proposition 2.1 (admissible calibrators) | `proposition_2_1_admissible_iff` |
| Proposition 2.2 (`min 1 t⁻¹` is an e-to-p calibrator) | `proposition_2_2_isEToPCalibrator` |
| Proposition 2.2 (it is below every e-to-p calibrator) | `proposition_2_2_le` |
| Proposition 2.2 (it is the only admissible one) | `proposition_2_2_minimal_iff` |
| Proposition 3.1 (the mean essentially dominates symmetric e-merging functions) | `proposition_3_1` |
| Theorem 3.2 (domination by `λ + (1 - λ) M_K`) | `theorem_3_2_exists_le` |
| Theorem 3.2 (the admissible symmetric e-merging functions) | `theorem_3_2_admissible_iff` |
| Proposition 4.1 (exact e-merging functions are admissible) | `proposition_4_1` |
| Proposition 4.1 (exact ie-merging functions are admissible) | `proposition_4_1_ie` |
| Proposition 4.2 (the product weakly dominates ie-merging functions) | `proposition_4_2` |
| Theorem 5.1 (Algorithm 1 is family-wise valid) | `theorem_5_1_algorithm1` |
| Theorem 5.1 (Algorithm 2 is family-wise valid for sequential e-values) | `theorem_5_1_algorithm2` |
| Proposition 6.1 (Bonferroni's p-merging function is admissible) | `proposition_6_1` |
| Proposition C.1 (infinite e-values, e-merging) | `proposition_C_1` |
| Proposition C.1 (infinite e-values, ie-merging) | `proposition_C_1_ie` |
| Proposition E.5 (domination by an admissible e-merging function) | `proposition_E_5` |

Each challenge states the theorem with `sorry`, with every definition of the project that the
statement rests on copied verbatim from its source by
[challenge-gen](https://github.com/LeanTrustBuilders/challenge-gen); the definitions of
LMLExplore, LML, Tau Ceti and Mathlib that it uses are imported. A reader checks the *statement*
(the challenge file) by hand and lets comparator check that the project proves exactly it, with
no axioms beyond `propext`, `Classical.choice` and `Quot.sound`, the proofs replayed through the
kernel. The config also lists the lemmas the definitions use, left `sorry` in the challenge and
proved by the project, and the theorems Lean makes of the proofs inside definitions.

## Regenerating and running

`scripts/make-challenges.py` regenerates every challenge and config from `targets.txt`;
`lake build Comparator` checks that they compile; `scripts/comparator-verify.sh [--insecure]`
runs comparator on every config (see the script header for the sandbox requirements).
