# Agent guidelines

Formal Conjectures states open mathematical problems in Lean 4. It is a statement
repository, not a proof repository: almost every problem is `sorry`.

**Do not add solved problems from arXiv (`FormalConjectures/Arxiv`), the OEIS
(`FormalConjectures/OEIS`), or MathOverflow (`FormalConjectures/Mathoverflow`). New
additions of solved problems from these sources are out of scope, even if they were settled
recently; add only open problems.** Solved statements belong here only as variants alongside
an open conjecture in the same file, as part of a dedicated problem list, or when updating
an existing `research open` entry after it is solved.

[CONTRIBUTING.md](CONTRIBUTING.md) is the reference for conventions, folders, and attributes.
Also follow any `README.md` in the directory that you change.

Use these detailed guides when the task needs them:

- [PROOFS.md](PROOFS.md) for proofs and `formal_proof` claims
- [STATEMENTS.md](STATEMENTS.md) for adding and reviewing statements

Do not disable the Palomar entry linter (`linter.style.formal_proof_palomar`). For a
`research solved` problem, link `formal_proof` to a [Palomar](https://palomar-registry.org/)
entry. If no entry exists, create one first, then link to it.

## Start with existing code

Follow the style of an existing file. Start by copying one from the same directory.

Search Mathlib, `FormalConjecturesForMathlib/`, and nearby problem files before you add a
definition, API, or notation. Search names and documentation with `rg`. Use `#check` to confirm
the type of a candidate declaration.

Put each problem in `FormalConjectures/<Source>/`. Keep closely related variants in the same
file. Put reusable mathematics in `FormalConjecturesForMathlib/`. That directory must not
contain `sorry`.

`FormalConjecturesTest/` tests only the repository tooling in `FormalConjecturesUtil/`. Do not
add tests for `FormalConjecturesForMathlib/` there. Put lemmas and sanity checks for a shared
definition in the `FormalConjecturesForMathlib/` file that defines it.

Problem files normally import only `FormalConjecturesUtil`.
`FormalConjecturesForMathlib/` files import only the required Mathlib modules.

## State the source faithfully

Read the cited source. Make the Lean statement, its docstring, and the source agree. Check the
order and scope of quantifiers, bounds, hypotheses, and all variants. Test empty and smallest
inputs. See [STATEMENTS.md](STATEMENTS.md) for the detailed checks.

State the unknown of a value question as a definition `<theorem>.answer := sorry` before the
theorem, and refer to it by that name in the statement. A tautological value is not a
mathematical solution.
Tag a theorem with `@[question]` when the source asks a yes-or-no question, and with
`@[question value]` when it asks for a value, rather than makes a claim.

## Write clear documentation

Write documentation in simple, concise technical English. Prefer short sentences, common
words, and one instruction or claim per sentence. Remove repetition and details that do not
help a contributor complete the task.

Use the same style for all repository communication. This includes issues, pull requests,
reviews, and comments.

Give each module a docstring with its sources. Give each `research open`, `research solved`,
and `textbook` theorem a concise docstring that states the problem. Explain a non-obvious domain
restriction when it is needed to exclude a degenerate case.

Use LaTeX for mathematics in problem docstrings. Use code formatting for Lean and Mathlib API
names. Do not put review notes or a proposed proof of an open problem in a Lean file.

## Keep the Lean simple

- Follow Mathlib naming conventions.
- Use local notation for notation that is specific to one problem.
- Omit type annotations that Lean can infer.
- Write placeholders as `by sorry`.
- Keep AMS tags in ascending order, such as `AMS 15 51`.
- Do not use a global `open Classical`. Use `open scoped Classical in` or provide a local
  `Decidable` instance.
- Do not add placeholder definitions, incomplete types, unused imports, debug code, or commented
  out code.

## Build the changed scope

Build every module that you change. Do not build the whole project locally for a problem-file
change.

```bash
lake --wfail build 'FormalConjectures.ErdosProblems.«361»'
```

Use the wider target only when the changed scope requires it:

```bash
lake --wfail build FormalConjecturesForMathlib  # shared definitions
lake --wfail test                               # repository utilities
```

`--wfail` turns warnings into failures, as CI does. Fix every warning in the changed scope.

## Write a readable pull request

Keep the pull request description concise and easy to scan. State what changed, why it changed,
and how you checked it. Include only formalisation choices, limitations, or reviewer notes that
affect the change. Remove narration, repetition, and unrelated detail.

Put reviewer notes in the pull request, not in Lean comments. To close several issues, repeat
the keyword: `Fixes #1, fixes #2`.

Before requesting review, check that:

- each changed module builds with `--wfail`
- each problem theorem has one `category` and at least one AMS tag
- module and theorem docstrings follow the source and cite it
- the statement handles its boundary cases
- `FormalConjecturesForMathlib/` contains no `sorry`
- the diff contains only intended files and changes

## Gap hunt and burner operating standard (research branches)

This section governs the gap hunt and every research burner. It does not change
the scope of upstream Formal Conjectures. Keep research proofs and exploratory
artifacts in designated research branches or companion repositories. The
upstream statement, proof, Palomar, and contribution rules above remain binding.

Use the following pipeline for each target: scan → spec → define → attack →
concentrate → certify → reduce. Iterate when evidence requires it; do not skip
the specification or certification gates.

1. **Scan (reuse before construction).** Read the original problem and current
   status. Search literature, existing formalizations, Mathlib, shared libraries,
   and earlier failed attacks. Record exact sources, hypotheses, reusable results,
   unresolved dependencies, and ownership. Avoid duplicate burner work.
2. **Spec (Lamport-style backwards reasoning).** Pin a source-faithful Lean
   statement of the full target or a complete reduction to an identified result.
   Work backwards from that statement into a proof skeleton and explicit missing
   lemmas. Record quantifiers, domain, assumptions, boundary cases, and the
   criterion for closure. Do not begin proof construction against an ambiguous
   or unpinned target. An exploratory sketch is not a pinned proof specification.
3. **Define (Alpöge-style definition-first).** Search for existing definitions
   and APIs; construct the missing abstraction when it is the actual bottleneck.
   Check that definitions are nonvacuous, match the intended mathematics, and
   expose the needed invariants. Prove equivalences and bridge lemmas where
   necessary. Do not redefine the problem to make it easier.
4. **Attack (truth-first propose–verify–repair).** Test candidate lemmas with
   exact small cases, counterexamples, and Lean. Retain failed attempts and
   counterexamples when informative. Separate proved statements, conditional
   results, bounded computations, heuristics, and open gaps. Use reproducible
   traces rather than persuasive narrative as evidence.
5. **Concentrate (best-first by leverage).** Rank the frontier by downstream
   proof obligations discharged, reuse across targets, tractability, and evidence
   of a genuine obstruction. Prioritize the lemma or definition that changes
   the outcome, not the easiest isolated theorem. Re-rank after each material
   result. Maintain explicit dependencies and avoid parallel duplication.
6. **Certify (Lean as arbiter).** Build the changed proof scope with the pinned
   toolchain and record commands, revision, outcomes, and axiom audit. Use
   `#print axioms` on the deliverable; reject `sorryAx`, unjustified custom
   axioms, or dependencies that conceal unproved obligations. List intentional
   hypotheses and permitted foundation axioms explicitly. A clean build alone
   does not establish source fidelity or mathematical novelty. Audit both before
   making claims. Keep propose–verify–repair traces as review artifacts.
7. **Reduce (full solutions and reductions).** A certified proof of the full
   statement, or a certified implication from an explicitly named residual
   problem to the full statement, is a first-class deliverable. For a reduction
   of A to B, prove B → A with all domain and hypothesis translations; record
   whether B is known, conditional, or open. If B is open, queue B as the next
   target and leave A open. Never present an isolated lemma, barrier, finite
   computation, or conditional proof as an unconditional solution. Such results
   may be committed as accurately labeled research progress.

Each burner maintains a target record: source and exact statement, status and
assumptions, pinned spec revision, backwards skeleton, definitions and prior art,
ranked gap frontier, current decisive lemma, verification traces, axiom audit,
and any residual target. Report changes to the frontier, not merely theorem
counts. Claim work before duplicating another burner's task; share reusable
certified infrastructure rather than copying it.

Ship a solution or reduction only after its certification gate passes. Record
partial results and precise barriers as such. Do not modify problem status,
submit upstream, claim priority, or bypass Palomar or review requirements on the
strength of an uncertified research artifact.
