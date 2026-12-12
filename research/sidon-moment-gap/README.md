# Finite mechanisms for Sidon saturation and seed extension

Status: proof candidates awaiting the first compiler run. No formal certification,
novelty claim, solved-status change, or external submission.

This isolated Lean 4.33.1 project imports Mathlib at
0df444a360eaa60ab8c11dca51a86af692955474. It imports no conjecture statement files.
The research branch starts from formal-conjectures
cf60de791cff8b8c2fb55d4d0c1f30359bb52047.

## Exact targets

1. Signed independent triples have fourth centered moment at least 7/3 times the
square of their variance.
2. A finitely supported normalized law with that moment inequality stays more than
1/2000 in total variation from a symmetric target with variance between 33/400
and 1/12 and fourth moment at most 1/80, when the common support lies in
[-3/2,3/2].
3. A finite family of translations contains a shift where the number of actual
cross-layer additive collisions obeys the high/low donor budget. Deleting one
donor point per collision removes all those equations.

The #156 maximal-Sidon constant 4000/1999 remains a written target until the exact
grid distribution, pushforward, maximality coverage and asymptotic bridges are
connected. The #44 seed-extension asymptotic remains a written target until the
full Sidon union, donor equidistribution and limit bridges are connected.

See IndependentAudit.md for the written #156 argument and scope.

## Replay

Run `lake --wfail build`, `lake env lean Audit.lean`, and
`python3 verify_audit.py audit.log` (capture the audit output in audit.log).
The dedicated workflow runs each module and checks the named declarations'
transitive axiom lists. Finite numerical checks are not universal proofs.
