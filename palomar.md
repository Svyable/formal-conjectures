# Palomar — independent proof-registration contract

Updated: 2026-12-05

Authority: [Palomar submission standard](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md), [how to submit](https://palomar-registry.org/how-to-submit), [template](https://github.com/PalomarRegistry/PalomarTemplate), [verification workflow](https://github.com/PalomarRegistry/PalomarSubmission), [registry intake](https://submit.palomar-registry.org/). Read live policies at preparation; this is operational guidance, not a statement that Thomas Bloom personally imposed each rule. Bloom's source-level mathematical objections are recorded separately in research.md.

## Transport is an independent gate

The official [starter README](https://github.com/PalomarRegistry/PalomarTemplate/blob/main/README.md) requires a full 40-character commit SHA at submission. A SHA-256 Git repository can have green CI yet fail registry intake. Before the first commit and again before pushing/submitting run `git rev-parse --show-object-format` and require `sha1`. Never truncate a SHA-256 hash or assume a conversion preserves commit IDs or CI evidence. Use a fresh SHA-1 repository for migration, retain the historical SHA-256 repository and map old/new snapshots. See [submission-workflow.md](submission-workflow.md).

Check the live template/schema for repository metadata; the current starter YAML permits omission of `repository` for ordinary substantive development, and requires a pinned 40-character underlying proof commit for a thin wrapper. Do not rely on an older schema validation.

## Before preparing a submission

- Search the registry, public proof repos and prior submissions for the exact claim, not only problem number. Determine existing entry ID, version, immutable commit, config and coverage. A related proof is not the same result. Use an existing entry or revision process when appropriate, not a duplicate.
- Decide whether the deliverable is an unconditional theorem, precisely labeled conditional reduction, known theorem formalization, or new variant. State the mathematical claim without overstating novelty or solving a parent problem. Provide clear informal argument, references and known limitations.
- Confirm authorship/maintainer authority or explicit approval for substantive third-party proof work before submitting; cite original proof and formalizer, pinned revision, source relationship and AI assistance. Do not republish another author's proof as original or claim priority. Approval evidence is public at registration; do not expose private correspondence without consent.

## Exact package

| Artifact | Required audit |
|---|---|
| Challenge.lean (or configured module) | Small independent mathematical statement, ordinary definitions; deliberate holes only where policy permits. Audit all quantifiers, assumptions, hidden stronger premises, coercions, definitions and equivalences. |
| Solution.lean (or configured module) | Same declaration names/types, completed proofs/definitions, substantive proof modules and exact bridge to the target when required. |
| Comparator JSON | One configuration per entry; enumerate every advertised result and definition hole. Check exact current schema, module names, declaration mapping and allowed axioms. |
| formalization.yaml | Follow current schema for claim, authorship, sources, source relationships, automation, reviews and limitations. No false original-proof classification. |
| Toolchain, Lake project, manifest, license | Stable exact toolchain, pinned dependencies, committed manifest as appropriate, valid root license, correct project/config paths. |

Challenge imports must resolve to Lean core and the currently allowlisted pinned Mathlib/Tau Ceti closure; a registered project is not automatically an allowed Challenge import. Arbitrary pinned Solution-only dependencies and contained path dependencies may be allowed under current rules. Keep Challenge under hard 1,000-line/100 KiB limits (prefer 300 lines/32 KiB); check all source/header/size/metadata requirements in live policy.

## Evidence gates

1. Build exact Challenge and Solution with pinned versions; ensure the compared declarations are identical in type and definitions, including universe, quantifier and elaborated instance choices. Identical surface syntax can elaborate differently depending on imports; see the 514 instance-path lesson in submission-workflow.md. Challenge placeholders may be deliberate; Solution must not depend on them.
2. Inspect actual axiom closure for every compared result: only permitted axioms (ordinarily propext, Classical.choice, Quot.sound); no sorryAx, custom axioms, native evaluation trust such as Lean.ofReduceBool, or hidden placeholder dependencies. A local axiom printout supplements but does not replace Comparator.
3. Run Comparator against the actual config under supported toolchain and verification process. Record exact commit/config, local build and Comparator results separately; do not substitute a successful proof module build for successful comparison.
4. Check official registry workflow, semantic review and final published entry/version. Record the exact covered declarations and any limitations; a submitted/pending entry is not a registered result. Independent kernel replay and formal-vs-informal review are distinct gates. Never infer correctness or equivalence solely from an entry's existence.
5. Only after an entry actually covers the FC target (including any necessary bridge), link it from Formal Conjectures. No linter overrides, guessed IDs or placeholder registry URLs.

## Cross-repository acceptance

Palomar's independent statement should not rely on an upstream FC theorem containing sorry. Importing an external proof into Solution is acceptable only within current dependency/authority policy and when the exported theorem's axioms and exact statement pass. For #514 (i), seek coordination with HongJin He and the existing registry record first; the package must cover his pinned result and the bridge from transcendence to non-polynomiality with one path for all n. Do not assume a separate conditional Hayman implication or other 514 entry covers (i) or proves (iii) unconditionally.

For #460, a prime-tail result or averaged rough-number bound may be registered only under its actual statement and credible interest, not under the open all-n divergence claim. For #1218, any existing entry must be checked for the exact first cardinal target and GCH conditions before linking, and no duplicate registration should be made.
