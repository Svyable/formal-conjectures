# Erdős research register — mathematical boundaries and source feedback

Updated: 2026-12-05

This file is a dated research crosswalk, not an announcement of solved problems or priority. Re-read the original papers, current Erdős Problems pages/discussions, FC source and registry entry before acting. Keep Bo's FC review requirements in formal-conjectures.md and registry mechanics in palomar.md; distinguish Thomas Bloom's mathematical/source feedback from Palomar registration.

## 514 — Entire functions along paths

[Problem](https://www.erdosproblems.com/514) · [discussion](https://www.erdosproblems.com/forum/thread/514) · [FC #8514](https://github.com/google-deepmind/formal-conjectures/pull/8514) · [Hayman and Lingham, Problem 2.6](https://arxiv.org/abs/1809.07200) · [He proof at pinned commit](https://github.com/hongjin-he/erdos-lean/blob/b932841ff3d80f369a5a9308b6b3e88a78dd37ee/ErdosLean/Erdos514/Main.lean#L19).

- Part (i) is classically solved (Boas). One continuous escaping path works for every natural exponent. External proof credited to HongJin He; preserve exact assumption bridge, not a priority claim.
- Part (ii) asks about path length; do not invent a precise theorem where the source has not specified one.
- Part (iii) power-comparison specialization: Hayman's example refutes even f-dependent ε > 0. FC contains a conditional deduction from the unproved-in-file Hayman existence theorem. Do not call it an unconditional Lean proof or resolve the question for arbitrary slower comparison functions. Distinguish quantifier order in the source discussion.
- FC #8514 is open, changes requested Dec 5. Fork statement branch revision daa3a2d removes override and defers part (i) attribute while preserving the pinned source and bridge; all three CI workflows passed on daa3a2d; maintainer re-review remains pending. Palomar status for the matching He theorem + bridge is unconfirmed; search/coordinate before submitting anything.
- Our canonical proof workspace Svyable/erdos-514 now contains the unconditional direct proof `Erdos514.not_parts_iii`, as well as the conditional Hayman reduction and obstruction theorem. PR #1 merged; CI #47538807126 (historical repository ID 1484287994; [archive link after rename](https://github.com/Svyable/erdos-514-sha256/actions/runs/47538807126), [current link before rename](https://github.com/Svyable/erdos-514/actions/runs/47538807126)) passed Lean, axiom audit, Comparator (all three declarations with independent kernels), and LaTeX on SHA-256 head 64be2a5. The current main merge SHA-256 2042559128de1859400316b8cf6cb985f006c1bed303e71b3cc1bcef1507997c is not a valid 40-character intake identifier. The proposed SHA-1 snapshot 73a282de5091764cf2d751fced4ec4217fe54e0b was independently reproduced by the user from the public repository; not yet remotely verified, and the corrected metadata will change its SHA. Migration and submission pending; see submission-workflow.md. Part (iii) is the quantified power-comparison negative answer with ε allowed to depend on f; manuscript-only arbitrary comparison variant is separate. Do not conflate with He’s independently authored part (i).

## 460 — Greedy coprime translates

[Problem](https://www.erdosproblems.com/460) · [discussion](https://www.erdosproblems.com/forum/thread/460) · source Er77c p.64 and ErGr80 p.91.

Bloom explicitly distinguished the open truncated all-n divergence question from the unrestricted prime-tail series: his January 14 forum reply says an averaged lower bound does not establish f(n) → ∞ for all n. Respect the correction. The problem database states a₀ = 0, a₁ = 1 and increasing minimal admissible choices with coprimality for every earlier index including 0. The alternative initial convention in the sources changes constraints. Preserve aₖ < n for the main sum, and separate variants. Verify signed differences (not saturated Nat.sub), existence/termination and small n/zero translates; handle n−a = 1 and the rough predicate explicitly. Do not silently weaken greedy minimality.

The unrestricted result for fixed n uses forced n+p for primes p>n and reciprocal prime-tail divergence; this does not imply the truncated limit. Credit prior forum analysis neutrally, including Chojecki's rough-sum reduction. The rough contribution is forced by coprimality and minimality; the history-free truncated lower bound and dyadic/average reductions are potential useful formal statements. A growing average or limsup is not pointwise divergence. Treat all proposed proofs as unverified until exact artifacts and axiom/Comparator evidence are found. Recheck whether a matching FC declaration or Palomar entry already exists; search did not establish one.

## 1218 — Erdős–Hajnal–Rado partition relation

[Problem](https://www.erdosproblems.com/1218) · [FC #8492](https://github.com/google-deepmind/formal-conjectures/pull/8492) · [EHR65](https://doi.org/10.1007/BF01886396) · [Komjáth 2025](https://doi.org/10.1017/bsl.2025.1).

Latest GitHub connector inspection Dec 5: #8492 is merged (head a3ca1f2); older notes calling it open/approved are historical. The PR description records:
- Corrected open problem under GCH: β = ω_(ω+1), ℵ_(β+1) ↛ (ℵ_β,4,4,…)³, countably many 4 targets.
- Weaker solved same-first-target variant: first target ℵ_(β+1), negative relation in ZFC by the classical lexicographic coloring. This is not the corrected open problem. Distinguish Komjáth's earlier printed formulation from corrected wording.
- Separate LexColouring.lean proof and non-strong-limit result do not solve the GCH case. The earlier linkage name variants.komjath differs from current variants.same_first_target. Verify exact theorem types and a checked renaming/bridge before linking. The merged PR description reported no formal_proof attribute.
- Verified existing proof repository Svyable/erdos-1218-palomar main at SHA-1 candidate 251e04670db1149ddab4e1ea00a636d0a2c72d20. User reports submission to Palomar on Nov 28 under this URL. Keep Svyable/erdos-1218-palomar unchanged as a legacy canonical exception; do not rename during review or create a duplicate. The commit and research/cofinality-lift-1168 are leads, not confirmation of registry acceptance or coverage. Verify existing entry and exact declarations before any registration or linkage; no duplicate submissions or priority claims. Preserve related work and do not claim an open theorem has been settled.

## Repeatable crosswalk record for every future problem

Record problem ID, source URL/revision/date, exact informal statement and alternatives, latest known status and literature, FC declaration/revision and question/category, external theorem declaration/commit and author, statement difference and bridge, Palomar Challenge/Solution/config and existing ID/version if actually verified, permitted-axiom and build evidence, independent comparator/registry evidence, and unresolved reviewer objections. Each checked result must refer to its exact claim. Stop when a claim or provenance cannot be established; write a bounded partial result instead of inflating status.
