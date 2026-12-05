# Erdős contributor context — fork-only

Updated: 2026-12-05

This is the contributor-specific knowledge branch for Svyable/formal-conjectures. It contains notes, not production source, and must never be merged/cherry-picked into upstream contribution branches. Read explicitly with `git fetch origin context` (origin must be the fork) and `git show FETCH_HEAD:CLAUDE.md`. This is a public fork; keep private correspondence, personal data and secrets out. The notes snapshot retains a parent commit due to connector limitations; its tip tree contains only these documents.

## Three different authorities, three different checks

1. [formal-conjectures.md](formal-conjectures.md) — Google DeepMind's statement repository and Bo Cowgill's review lessons: source fidelity, exact theorem linkage, local build and review scope.
2. [palomar.md](palomar.md) — Palomar proof-registration requirements: auditable Challenge, matching proved Solution, Comparator, pinned source, provenance, registry verification.
3. [research.md](research.md) — Thomas Bloom's Erdős problem-statement and status guidance, problem-specific mathematical boundaries, open leads and current evidence.

Read all applicable files before touching any Erdős problem. The current upstream policies and source discussions take precedence; these notes are not an approval or a substitute for verification. Bloom's mathematical feedback and Palomar's institutional submission policy are related but distinct; do not attribute every registry rule to Bloom personally. Bo's review does not grant Palomar registration or mathematical priority.

## Default workflow

- Freeze the exact source statement, variants, quantifiers, status and references; audit current upstream PRs, registry entries and other authors' work. Do not duplicate a submission or assert priority.
- Record a theorem crosswalk: original source → Formal Conjectures target → independent Palomar Challenge → Solution declaration → checked bridge, with exact commits, names, hypotheses, conclusions and proof dependencies.
- Keep actual proof development in a dedicated proof repository/branch when substantial; use a small statement-only Formal Conjectures PR. Maintain separate verification evidence for both.
- If a formal proof is external and the Palomar entry is pending, keep the immutable external proof citation and explicit limitations in the Formal Conjectures docstring; do not attach a noncompliant `formal_proof` link or disable the linter. Follow reviewer instructions; defer the attribute until the correct registered entry is verified.
- A successful build of a statement file containing `sorry` is not a proof. A conditional bridge is not an unconditional solution. A verified proof of a variant is not a solution to the parent problem.
- Work against the pinned Lean/Mathlib toolchain. Verify changed modules, warning gates, actual axiom dependencies, Comparator and registry status separately. Never claim unrun checks passed.
- Make bounded reversible commits, preserve collaborators' credit, document exact status and respond to reviewers only with checked evidence. No new submissions, outreach or registry registration without the relevant ownership/approval and user authorization.

Preflight: [upstream AGENTS](https://github.com/google-deepmind/formal-conjectures/blob/main/AGENTS.md), [CONTRIBUTING](https://github.com/google-deepmind/formal-conjectures/blob/main/CONTRIBUTING.md), [PROOFS](https://github.com/google-deepmind/formal-conjectures/blob/main/PROOFS.md), [STATEMENTS](https://github.com/google-deepmind/formal-conjectures/blob/main/STATEMENTS.md), [Palomar policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md), [registry guide](https://palomar-registry.org/how-to-submit).
