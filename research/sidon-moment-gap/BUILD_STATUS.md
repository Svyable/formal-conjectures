# Verification evidence

Recorded 12 December 2026. Proof-source snapshot before this documentation/header update: `59318507edd34aa07e61ded4c839f53f65bf722c`.

## Status table

| Gate | Observed result |
| --- | --- |
| Complete written #156 argument | Present in PROOF.md; internally audited |
| Exact finite regressions | Executed, exit 0 |
| Lean compiler identity | v4.33.1, core commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6 |
| Mathlib source identity | Checked out 0df444a360eaa60ab8c11dca51a86af692955474 |
| Mathlib cache / Lake configuration | Attempt started, made no usable cache progress, manually interrupted (exit 130) |
| Core Lean diagnostic | A file containing only `example : (1 : Nat) + 1 = 2 := by decide` exceeded a 45-second timeout; a one-thread retry exceeded 180 seconds |
| Project compilation | Not completed; no changed theorem has a successful compiler result |
| Transitive axiom audit | Not executed; no axiom certification claimed |
| GitHub CI | No run for the research head; Actions UI reports fork workflows disabled due to Actions usage |
| Palomar / upstream submission | None |

The successful exit code of the diagnostic Python wrapper is not a Lean build success. The compiler was terminated by its timeout and supplied no proof diagnostics. The exact cause of the local import stall was not established.

The public Actions page was inspected directly: https://github.com/Svyable/formal-conjectures/actions . An individual workflow API reporting “active” did not mean the repository was running workflows.

## Exact regression evidence

Report: [regression-results.json](regression-results.json).

Checked script SHA-256:

```text
153fc476c6bd789c7cac1a0952e19c8f5ef16d6cc7a9aaf0c7a93e610ff5ef80
```

Coverage: 7,165 nonempty seeds, 1,705,984 ordered triples, 350 maximal Sidon seeds, 27,072 extension constructions, and 6,768 translation windows. Arithmetic uses Python Fraction and arbitrary-precision integers.

The source scan finds no proof admission or custom axiom declarations in the new proof modules. This observation is weaker than compilation and an axiom audit. The reproducible gate is `lake --wfail build`, followed by the exact named `#print axioms` audit in Audit.lean and the checks in verify_audit.py.

## Mathematical walls

For #156, the finite grid obstruction has a complete Lean source candidate, but the blocker-count/common-mass/cardinality transfer and the asymptotic theorem remain written mathematics.

For #44, the finite Sidon union and both deletion budgets have a complete source candidate. The large-donor/equidistribution and asymptotic bridges remain outside the formalized scope.

No source candidate inherits a certified status from a written proof or a finite regression.
