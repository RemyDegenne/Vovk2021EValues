# Errata of *E-values: calibration, combination and applications*

Errors found in V. Vovk and R. Wang, *E-values: calibration, combination and applications*, Ann.
Statist. 49 (2021), 1736–1754, arXiv:1912.06116v4, while formalizing it, with their corrections.
Each entry gives where the error is (the revision of the paper, the result, the page or equation),
the error, the correction, the declarations that state the corrected form, the kind of error and
when it was found. Entries are numbered `E1`, `E2`, … and never renumbered.

None of these errors affects a statement of the paper.

## E1. Section 5: Algorithm 2 does not compute (14)

- **Where:** arXiv:1912.06116v4, Section 5, Algorithm 2 and the paragraph after it, equation (14).
- **Error:** the text says that the adjusted e-variables of Algorithm 2 are defined by (14),
  `E*_k = min_{I ∋ k} ∏_{i ∈ I} E_i = E_k ∏_{j ≠ k} min(E_j, 1)`. Algorithm 2 outputs `a e_k`,
  where `a` is the product of all the e-values smaller than `1`, `e_k` included. When `e_k < 1`
  this is `e_k² ∏_{j ≠ k} min(e_j, 1)`, smaller than (14).
- **Correction:** (14) is `a max(e_k, 1)`, the line left commented out in the source of
  Algorithm 2. The output `a e_k` of Algorithm 2 is at most (14), so it is family-wise valid as
  well, and Theorem 5.1 holds for both.
- **Lean:** `Vovk2021EValues.theorem_5_1_algorithm2` states the family-wise validity of
  `Vovk2021EValues.algorithm2`, the output `a e_k` of Algorithm 2 as printed.
- **Kind:** typo (an inconsistency between the algorithm and the formula it implements).
- **Found:** phase-1 statement check, 2026-12-03.

## E2. Proof of Proposition 2.2: the value of `f(E)`

- **Where:** arXiv:1912.06116v4, Section 2, proof of Proposition 2.2, second case.
- **Error:** for `t ∈ [0, 1]` with `f(t) < 1`, the proof takes the e-variable `E = 1` and says
  that `f(E)` is `f(t)` almost surely; it is `f(1)`.
- **Correction:** `f(E) = f(1) ≤ f(t) < 1` almost surely, as `f` is decreasing, so `f(E)` is not
  a p-variable; or take `E = t`, an e-variable as `t ≤ 1`.
- **Lean:** the proof of `Vovk2021EValues.proposition_2_2_le`.
- **Kind:** typo.
- **Found:** phase-1 statement check, 2026-12-03.

## E3. Proof of Proposition 4.1: `G` for `F`

- **Where:** arXiv:1912.06116v4, Section 4, proof of Proposition 4.1, the display after
  `Q(G(E_1, …, E_K) > F(E_1, …, E_K)) > 0`.
- **Error:** the display reads `E[G(E_1, …, E_K)] > E[G(E_1, …, E_K)] = 1`.
- **Correction:** `E[G(E_1, …, E_K)] > E[F(E_1, …, E_K)] = 1`.
- **Lean:** the proofs of `Vovk2021EValues.proposition_4_1` and
  `Vovk2021EValues.proposition_4_1_ie`.
- **Kind:** typo.
- **Found:** phase-1 statement check, 2026-12-03.

## E4. Proof of Proposition 6.1: `U_k` for `U_K`

- **Where:** arXiv:1912.06116v4, Section 6, proof of Proposition 6.1, the second line of the
  display bounding `Q(F ≤ K(p - ε))`.
- **Error:** the event `U_1 = ⋯ = U_k = p` should be `U_1 = ⋯ = U_K = p`, the event `B`.
- **Correction:** `Q(U_1 = ⋯ = U_K = p) = Q(B) = ε`.
- **Lean:** the proof of `Vovk2021EValues.proposition_6_1`.
- **Kind:** typo.
- **Found:** phase-1 statement check, 2026-12-03.

## E5. Section 5: the definition of an e-variable for a composite null

- **Where:** arXiv:1912.06116v4, Section 5, second paragraph.
- **Error:** "We say that `E` is an e-variable w.r.t. a composite null hypothesis `H` if
  `E^Q[E_k] ≤ 1` for any `Q ∈ H_k`" mixes `E`, `H` with `E_k`, `H_k`.
- **Correction:** `E` is an e-variable for `H` if `E^Q[E] ≤ 1` for every `Q ∈ H`.
- **Lean:** Statlib's `ProbabilityTheory.IsEVar E H`, used in
  `Vovk2021EValues.theorem_5_1_algorithm1`.
- **Kind:** typo.
- **Found:** phase-1 statement check, 2026-12-03.
