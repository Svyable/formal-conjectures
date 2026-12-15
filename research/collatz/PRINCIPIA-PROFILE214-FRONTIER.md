# Collatz / Erdős 1135: Principia one-family reduction and MUSE request frontier

Audit date: 2026-12-10. Research-only evidence ledger; not a solved-status update or a Palomar submission.

## Source and exact FC target

FC: FormalConjectures/Wikipedia/CollatzConjecture.lean, CollatzConjecture.collatz_conjecture, standard unaccelerated step (even n/2, odd 3n+1), positive starting values. Original conjecture remains open. Source: https://www.erdosproblems.com/1135.

Principia posted source: https://github.com/PrincipiaMathOrg/collatz-low-clocks/pull/8 (sync opened 2026-12-10 03:00 UTC); inspected immutable head https://github.com/PrincipiaMathOrg/collatz-low-clocks/tree/11eed2df36508618af4ec2a3df933af752e8d6d2. Sync text reports server builds without sorry and axiom checks, but not every file is rebuilt by sync CI. Independent exact-target audit: https://github.com/Svyable/collatz/pull/5.

Write R(n) for existence of a standard Collatz iterate reaching 1. The pinned OneFamilyReduction.collatz_iff_profile214 theorem states

    (forall n, 0<n -> R(n)) iff
    (forall k, R(10+144*k) iff R(89+1296*k)).

Its proof uses the shortcut bridge and the source's finite checked residue tree. The direction from the family to unrestricted Collatz is the useful reduction. The family comparison itself is not established universally. A local FC port must match the definitions of standard iterate reachability and the upstream shortcut bridge; this record does not perform that port.

## Audit results, scope and provenance

| Declaration or artifact | Observed status | Evidence |
|---|---|---|
| collatz_iff_profile214 | Independent exact target build and transitive standard-axiom check succeeded | https://github.com/Svyable/collatz/actions/runs/48488589546/job/148953563722 |
| OneFamilyNormalForm.adjacent | Independent exact target build and transitive standard-axiom check succeeded | https://github.com/Svyable/collatz/actions/runs/48488589546/job/148953564042 |
| collatz_iff_stepOn_residual11 | Independent audit job failed; diagnostic log unavailable (404); cause not established | https://github.com/Svyable/collatz/actions/runs/48488589546/job/148953564077 |
| Collatz.PrincipiaGateFree.profile_of_covered | Exact prior head 31e6742e3914552ccc5488e7bd57767b4723b228 compiled, propext and Quot.sound only | https://github.com/Svyable/collatz/actions/runs/48489450778/job/148956452622 |
| MUSE RequestFrontier.lean | Candidate; dedicated build/axiom result not found | https://github.com/Svyable/collatz/pull/14 |
| PR #14 ordinary Collatz CI | Green but not evidence of the six MUSE theorem audits | https://github.com/Svyable/collatz/actions/runs/48492157293 |

The posted sync and independent checks certify different scopes. Do not attach a formal_proof attribute to the FC conjecture or mark it solved. No Palomar registration for MUSE was verified. No claim of a newly posted registry entry beyond the pinned public Principia sync is made.

## MUSE replacement for falsified sparse transfer

The proposed unrestricted transfer from sparse B to its smaller adjacent parent is computationally false at j=640, B=2952298, B0=276778, even inside the translated Residual11 filter. See https://github.com/Svyable/collatz/pull/11 and pinned https://github.com/Svyable/collatz/blob/a8b4c09fb52f3ca429f413e9b40fc7ec73876690/PRINCIPIA-ADJACENT.md.

For an invariant predicate P, define BlockingSource(B,n) by n>1, ordinary shortcut drop test through Nat.size n fails, and some actual request at source n has physical parent c>=B. Under original Below at sparse B, absence of blockers through N implies P(n) iff P(1) for every positive n<=N: each surviving request has sparse parent rank c<B, so use Below and the source descent rule. This is a written proof and Lean candidate, not yet independently kernel-certified.

At j=640 the exact request-ray replay finds first blocker 53359; both normalized small-parent arms reach the clear interval through 53358 (51896 at depth 0 and 49934 at depth 27). The adjacent arms meet after 6 shortcut steps at 1773380. The coarse paid cap is 15. This is an externally computed witness, not a Lean-certified Clear or Residual11 witness. Source and checker at https://github.com/Svyable/collatz/tree/a678d8ac946fff00f7ddbc9e824f8e90771ce48a/research/principia .

## Next proof obligations (spec-first)

1. Diagnose and finish the exact Residual11 build; inspect its transitive axioms. Do not infer failure cause from the job status.
2. Build the MUSE extension and audit the six exact declarations, including collatz_iff_stepOn_residual_frontier; formally certify the bounded ray checker and the nonempty removed-class witness.
3. Connect the source reduction to the exact FC definitions in a compatible toolchain and verify source attribution/licensing. The remaining premise is the universal one-family comparison (or the exact further residual after certification), not unrestricted membership transfer.
4. Keep the main FC statement open and unchanged until a full unconditional proof exists. Any separate statement contribution should follow FC scope and citation policy; no external submission is made here.

AI assistance: ChatGPT GPT-6.2 drafted this evidence ledger after reading the pinned source and live job statuses. No new local Lean build was performed in this FC fork.
