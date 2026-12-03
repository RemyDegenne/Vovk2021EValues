# Vovk2021EValues

A Lean 4 formalization of *E-values: calibration, combination and applications* (Vladimir Vovk
and Ruodu Wang, Annals of Statistics 49 (2021), [arXiv:1912.06116](https://arxiv.org/abs/1912.06116)),
on top of
[LMLExplore](https://github.com/LeanMachineLearning/LMLExplore), and so of
[LML](https://github.com/LeanMachineLearning/LML), [Tau Ceti](https://github.com/TauCetiProject/TauCeti)
and [Mathlib](https://github.com/leanprover-community/mathlib4). Made from
[lml-paper-template](https://github.com/LeanMachineLearning/lml-paper-template).

It covers the main text, Sections 2 to 6: calibrators and e-to-p calibrators (Propositions 2.1,
2.2), e-merging functions and the minimal complete class of the symmetric ones (Proposition 3.1,
Theorem 3.2), merging independent e-values (Propositions 4.1, 4.2), the two family-wise valid
algorithms for multiple testing (Theorem 5.1) and the admissibility of Bonferroni's p-merging
function (Proposition 6.1), with Propositions C.1 and E.5, which the main text states as facts.
LMLExplore's e-values library already proves much of it, in a more general form: e-merging
functions are defined through the joint laws of the e-values and need not be increasing.

- Website: https://RemyDegenne.github.io/Vovk2021EValues/, with the blueprint, the referee site and the
  literature links (which declarations formalize which results of the paper). CI builds it on each
  push to `main`. `scripts/formalize.sh` also commits the literature links, as
  `literature/annotations.jsonl`, when the paper is formalized and after the final bump.
- The paper: `source/`. Errors found in it, with their corrections: `notes/paper-errata.md`.
- The paper's results: `Vovk2021EValues/VW2021/`, one file per result, listed with their status in
  `formalization.yaml`; comparator challenges in `comparator/`.
- Library-shaped material: `Vovk2021EValues/ForLMLExplore/`, which Tau Ceti workers port to LMLExplore;
  `PAPER_ROADMAP.md` says where each item goes.

## Building

```bash
scripts/build.sh
```

The script fetches Mathlib's and Tau Ceti's prebuilt files, then runs `lake build`; its arguments go
to `lake build`.

## Working on it

The workflow is the `formalize-paper` skill of the `lml` Claude Code plugin
([lml-claude](https://github.com/LeanMachineLearning/lml-claude)). Phase 1 (outline, blueprint,
statements) is done in a Claude Code session. After it, `scripts/formalize.sh`, in a terminal or
tmux, proves the rest and sends the reusable parts to LMLExplore, with one agent or, as the end of
phase 1 chose (`--agents N` changes it), several agents on independent areas of the blueprint, each
in its own worktree under `.tauceti/slots/`.
