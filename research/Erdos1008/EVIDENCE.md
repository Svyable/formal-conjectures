# Verification record — 2026-12-12

This record distinguishes successful supporting builds from the unverified full theorem.
It is not a certificate for the complete branch.

## Pinned dependencies

- Lean: 4.33.1, release commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6.
- Mathlib: 0df444a360eaa60ab8c11dca51a86af692955474.
- Warning policy: -DwarningAsError=true.
- Local research imports were resolved from the repository root.

## Observed supporting compiles

Each listed build exited 0. These observations do not include a completed transitive
axiom audit or independent kernel replay.

| Module | Source Git blob at successful compile | Scope |
| --- | --- | --- |
| CapacityCompletion | 73d268d0f58d44fe356e14ae3f8760fcfe40fc76 | General finite fibre-capacity completion and its feasibility equivalence |
| Defect | 610ec00c6d3f62ef666356dc8dbf9040234f2537 | Double counting, Delta=Z+T+U, D<=T, and extremizer equality cases |
| ColumnGeometry | 8697dcae526e202089c78d967933a6de3a3aa4c3 | Trimming, pair encoding, and labelled edge-distance triangle inequality |
| CompletionGeometry | 6b9cb9ff8bfd345d7d2ad7ca191315fb8c4c1e59 | Completed pair assignment realized as columns; local three-edit estimate |

The committed ColumnGeometry source has blob 160f2afb6bacf838e2c3478de3146c3382b56433.
Its only difference from the compiled source is a four-line copyright/license header.
The complete committed revision has not received a clean replay.

The final successful Defect and CompletionGeometry invocations used one worker and
a 2048 MB Lean memory limit, in addition to the warnings-as-errors flag. The earlier
capacity and column-geometry successes used the same pinned Lean and Mathlib versions.

## Full theorem status

Repair.lean and SharpWitness.lean are complete source candidates. No successful
complete compile of either is claimed. A Repair pass returned concrete diagnostics
for a missing finite-sum multiplication lemma and an unused simp argument. The
candidate now uses the elementary identity 3*n=n+n+n and removes the unused argument.

Subsequent builds stalled during runtime instability; an import-only probe also failed
to complete. One diagnostic was terminated after 180 seconds. A supporting-axiom
attempt under a 45-second timeout exited 124 without any axiom reports.

Audit.lean requests seventeen reports. verify_axioms.py fails if any report is missing
or includes anything outside propext, Classical.choice and Quot.sound. The complete
audit is pending. The intended fresh replay command is:

```bash
lake env leanchecker --fresh -v research.Erdos1008.Audit
```

Lean's built-in checker replays declarations into a fresh kernel environment; it is
not a separate proof-assistant implementation. No successful targeted replay has been
observed for the full branch.

## Computational checks actually rerun

The existing Python checker passed normally:
2,359 exhaustive feasible inputs; 36 sharp-family inputs; the exact witness distance
seven over all 720 extremizers; and a below-threshold negative control.

The independently written JavaScript bitset checker passed under Node and also ran
in the orchestration runtime. Its final extended output is finite-replay.json:

- 7,077 trimming runs on 2,359 feasible inputs.
- 152 boundary inputs.
- 108 trimming runs on 36 sharp families.
- 720 extremizers for the sharp seven-edit witness.
- 4 and 6 extremizers for the one-edit and three-edit coefficient witnesses.
- Maximum four edges below the slot threshold, against a target of five.

The finite scope is exact and disclosed. No numerical check is being used as proof
of the universal theorem. The JavaScript checker throws on failure; the CI script
runs the Python checker with -I to ignore an ambient optimization setting.

## CI wall

On the public Actions page, GitHub reports that this fork's workflows are disabled
because of Actions usage volume and require a maintainer to re-enable them:
https://github.com/Svyable/formal-conjectures/actions .

The GitHub API returned no push or pull-request workflow runs for the queried code
revision f4e13b78f64928defbc77a1a624ba49171f3df19. No green CI check, registration,
priority clearance, or solved-status update is claimed.

## Remaining gates

1. Complete Repair and SharpWitness elaboration and fix any remaining errors.
2. Rebuild all changed modules at one immutable revision with warnings as errors.
3. Pass every requested transitive axiom report.
4. Pass the fresh kernel replay at that same revision.
5. Obtain an actual CI run after the fork's workflows are enabled.
6. Review the exact statement against a broader literature and formal-proof search.

The written upper bound and three coefficient obstructions have no open mathematical
premise beyond the intrinsic model hypotheses. Their Lean certification and novelty
assessment remain distinct unfinished tasks.
