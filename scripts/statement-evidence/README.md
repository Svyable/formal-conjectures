# Optional native statement and proof-candidate evidence

This supplements native `extract_names`, category/status/Palomar linters, and
proof-link reachability proposals [#4828](https://github.com/google-deepmind/formal-conjectures/pull/4828)
and [#5995](https://github.com/google-deepmind/formal-conjectures/pull/5995).
It consumes native ProblemAttributes and FormalProofInfo metadata.

```sh
lake build statement_evidence
lake exe statement_evidence FormalConjectures.ErdosProblems.460 Erdos460.erdos_460.parts.ii
lake exe statement_evidence TARGET_MODULE TARGET_NAME CANDIDATE_MODULE CANDIDATE_NAME
python3 scripts/statement-evidence/compare.py before.json after.json
bash scripts/statement-evidence/test.sh
```

Build the named trusted modules first. Like `extract_names`, this imports data
and executes initializers to load native attributes: use trusted isolated
builds. The optional local candidate must already be compiled in the same
environment under a different name. It checks actual definitional type equality
after aligning universe parameters and reports native transitive axioms; Lean
4.36's legacy collector cannot report unresolved coverage. This is not a
binding of the candidate to the external URL nor independent kernel replay.
Wrong type, missing theorem, unavailable body and nonstandard axioms are
explicit. No network, registry calls, remote proof execution, auto-approval, or
mandatory policy gate.

FC is a statement repository: an expected target `sorry` is placeholder
evidence, neither proof failure nor success. A candidate using that placeholder
has a separate unacceptable `sorryAx` dependency. Compiled structural statement
drift, categories, proof annotations, conditional hypothesis statement keys and
question kind are compared independently. Keys ignore binder spellings and
metadata, not semantic implication. They do not catch all changes to referenced
definitions. Missing names are not automatically paired as renames. Links remain
unmatched/unknown pending a separately authenticated proof and comparator.
A conditional proof needs its own explicit assumption adapter; an unconditional
local type match does not establish a conditional link's identity.

Synthetic URLs use example.invalid and are never fetched. Fixture checks
stronger/weaker same-name statements, category-only, link-only, conditional
hypothesis drift, rename, actual valid candidate, wrong type, missing candidate,
and reliance on target sorry. The exact held implementation was exercised by a separate read-only companion
workflow, not a mandatory FC workflow. [Six-job receipt](https://github.com/Svyable/lightcone/actions/runs/52205078871)
checks native Lean 4.36 executable, fixtures, and historical #10639 (linked lower-bound addition)
and #11972 (status/negation/link change). No new public proof or status claim.

This is offered as a small native evidence producer for the existing review toolkit
roadmap [#4394](https://github.com/google-deepmind/formal-conjectures/issues/4394),
[#4899](https://github.com/google-deepmind/formal-conjectures/pull/4899) and
[#5386](https://github.com/google-deepmind/formal-conjectures/pull/5386). It does not
replace the Comparator, metadata catalog, review skill, link checks or CLI.
If maintainers prefer, its output can instead be consumed by the existing toolkit.
No new umbrella workflow, evidence publisher, registry claim, or reviewer requirement.
