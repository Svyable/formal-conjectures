# Formal Conjectures — Bo Cowgill review and upstream acceptance

Updated: 2026-12-05

## Source of the rule

[PR #8514 review](https://github.com/google-deepmind/formal-conjectures/pull/8514#pullrequestreview-6200843973) requests removal of the Palomar linter override from 514.lean, and a Palomar entry for the part (i) pinned theorem AND its bridge to the target statement. If pending, leave the immutable GitHub citation in the docstring and defer the attribute. [#8973](https://github.com/google-deepmind/formal-conjectures/pull/8973) is merged and explicitly requires keeping the linter enabled. Earlier approval on #8514 does not supersede the current changes-requested review.

Read [AGENTS.md](https://github.com/google-deepmind/formal-conjectures/blob/main/AGENTS.md), [PROOFS.md](https://github.com/google-deepmind/formal-conjectures/blob/main/PROOFS.md), [STATEMENTS.md](https://github.com/google-deepmind/formal-conjectures/blob/main/STATEMENTS.md), [CONTRIBUTING.md](https://github.com/google-deepmind/formal-conjectures/blob/main/CONTRIBUTING.md) at current upstream. On this read, CONTRIBUTING still described an older local opt-out, but AGENTS/PROOFS and merged #8973 expressly prohibit it; follow the stricter explicit guidance and reviewer request rather than exploiting the inconsistency. Recheck current versions.

## Acceptance contract

- State the current source faithfully: domains, hypotheses, order of quantifiers, parameter dependence, endpoints, question polarity, exceptional/degenerate cases, and distinct variants. Separate literature-established solved status from actual formal proof status. For a yes/no question, preserve the entire quantifier structure and negate it if the established answer is no.
- Dedicated problem lists can include solved variants. Do not add out-of-scope solved arXiv/OEIS/MathOverflow problems. Follow one category per statement and ordered AMS tags, question attributes, copyright headers, namespace/module conventions, concise docstrings, relevant sources, and existing Mathlib/project API.
- Formal Conjectures is primarily a statement repository. Keep tests useful and small. Long proofs belong externally (upstream contribution guidance uses roughly 25–50 lines as a threshold). Reusable mathematics in FormalConjecturesForMathlib requires complete proofs, no placeholders or native_decide. Respect the different upstream rules for short problem tests.
- Never use `set_option linter.style.formal_proof_palomar false` or equivalent circumvention, even locally. For a research-solved formal proof use the actual verified Palomar entry URL and correct proof kind. A URL-shaped string is not evidence of a matching entry. If no registered proof yet exists, retain pinned source citation and limitations, defer attribute as reviewer instructed; do not fabricate an ID.
- Open the exact external theorem at its immutable revision. Check its actual type, assumptions, all proof dependencies, `#print axioms` if runnable, and the bridge to the FC declaration. A similarly named theorem, green build, source link or conditional implication alone does not establish the target.
- Prefer bridge with explicit function from the external theorem statement to the target. Discharge every additional hypothesis; preserve existential witnesses and quantifier order. For Palomar linkage ensure the recorded entry covers the end-to-end theorem, or the theorem and verified bridge with composition demonstrably covering the target; do not attach an entry for a weaker/related claim.
- Run the exact changed-module build (e.g. `lake --wfail build 'FormalConjectures.ErdosProblems.«514»'`), project status/header checks as applicable, review diff and CI. No claim of completion solely from a compiling `by sorry`. Record exact SHA, actual status, reviewer gates and CLA separately. Keep long research experiments out of the PR.

## #514 concrete review lesson

[External source](https://github.com/hongjin-he/erdos-lean/blob/b932841ff3d80f369a5a9308b6b3e88a78dd37ee/ErdosLean/Erdos514/Main.lean#L19): HongJin He's pinned result assumes non-polynomial entire f. The FC bridge `erdos_514.parts.i_of_not_polynomial` uses `not_polynomial_of_transcendental` to derive the weaker assumption from `Transcendental ℂ[X] f`, unpacks the path and packages the same γ with continuity, escape to infinity and ∀ n. The single path ∃ γ, ∀ n must not become ∀ n, ∃ γ. Credit He for the external proof and Boas for the classical result; the bridge is not a new proof of the source theorem.

[Earlier mathematical review](https://github.com/google-deepmind/formal-conjectures/pull/8514#pullrequestreview-6104356952) also checks the Hayman argument against power growth in (iii): continuity and escape imply the path reaches sufficiently large radii at which M(r)^ε exceeds exp(r^C), contradicting eventual path bounds. The finite-order constant C can depend on the path, and ε may depend on f. This does not settle arbitrary slower comparison functions or the imprecise length question.

Immediate #8514 author action on its currently inspected head c39e8f3: remove the override and defer the noncompliant GitHub-valued formal_proof attribute unless an actual verified Palomar entry covers the pinned proof and bridge; keep category and source documentation faithful. This notes commit does not edit #8514 or claim that the change is done.
