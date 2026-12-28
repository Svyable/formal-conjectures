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
and reliance on target sorry. The optional focused workflow on the held branch
also runs exact historical own-PR receipts: #10639 linked lower-bound addition
and #11972 status/negation/link change. No new public proof or status claim.
