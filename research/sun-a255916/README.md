# Research index: OEIS A255916

This branch is an isolated research pointer, not an upstream contribution. The existing Lean declaration `OeisA255916.conjecture_3` is unchanged and remains open.

- [Original source](https://oeis.org/A255916)
- [Upstream issue #9678](https://github.com/google-deepmind/formal-conjectures/issues/9678): reports that the absent pair (3,57) survives finite search through 20 million.
- [Existing Lean statement](../../FormalConjectures/OEIS/255916.lean), source blob 06313a004d2dd5d9116c486dfa2162fb35987e99.

Research target: establish or refute universality for generalized pentagonal, triangular and ordinary 57-gonal numbers. The 57-gonal index is nonnegative. Universality would refute the only-if direction; finite coverage does not prove it.

Detailed working notes and reproducible experiment are kept in the separate private research workspace. No proof is submitted, no Lean module changed, no Palomar entry asserted, and no linter modified. Any future solved-status PR must follow AGENTS.md and PROOFS.md and link a real Palomar record where required.
