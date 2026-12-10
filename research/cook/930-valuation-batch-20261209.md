# Cook batch 930 — two intervals (2026-12-09)

Status: proposed, not Lean-certified. No payout or novelty claim. Isolated research notes; no upstream Lean changes.
Source: FormalConjectures/ErdosProblems/930.lean, blob 4c374f2ba337099334aa9f38fe7f22548ba5a5ba; https://www.erdosproblems.com/930.
Live bounty statement and existing burner ownership not verified. This branch is a research proposal, not a claim of exclusive ownership.

## Spec
For every positive r there exists k such that every ordered disjoint family of r positive integer intervals of length at least k has product not a perfect power. For r=2 write A=[a,b], B=[c,d], 1<=a<=b<c<=d. A finite counterexample cannot refute the existential threshold. Refutation requires a fixed r and arbitrarily large minimum lengths.

## Proposed lemma batch (mathematical statements; Muse owns Lean signatures and certification)
Let P(I) be the interval product and v_p the natural prime valuation. Let L(I) be interval length. All intervals are nonempty and positive.
1. Independent: v_p(P([a,b])) = sum_{j>=1}(floor(b/p^j)-floor((a-1)/p^j)), for prime p. Finite sum truncated at p^j>b. Proof: count multiples of each prime power. Known Legendre formula.
2. Independent: P>1 is a perfect power iff there is a prime ell dividing every v_p(P). Proof: factorization of P, and choose a prime divisor of the exponent; converse reconstruct the root. Known unique factorization.
3. Dependent on 1: v_p(P(A)P(B))=v_p(P(A))+v_p(P(B)). Known multiplicativity of valuations.
4. Independent: if p>=L(I), at most one member of I is divisible by p. If additionally p^2>max I, its valuation is exactly one. Proof: two multiples differ by at least p. Elementary.
5. Dependent on 3,4: if p>=L(A), p^2>b, p divides a member of A, and p divides no member of B, then total valuation is one, excluding every perfect power by 2. Elementary.
6. Dependent on 3,4: if p>=max(L(A),L(B)), p^2>d and p hits both intervals, total valuation is two; any perfect-power exponent prime must be 2. Elementary.
7. Dependent on 2,3: if ell is prime and ell does not divide v_p(P(A)), a putative ell-th power requires p to divide P(B), with complementary residue modulo ell. Elementary.
8. Dependent on 7: if L(A)>=3 and nextPrime(L(A))<=b, then for each ell>=2 a putative ell-th power requires a prime p>=L(A) hitting both intervals with complementary nonzero residues. Apply erdos_930.variants.consecutive_strong with n=a-1, k=L(A), then valuation additivity. Literature premise: Erdős–Selfridge 1975, theorem 2; repository declaration currently sorry, so not a certified premise.
9. Dependent on 4,7: if L(A)>=L(B), each prime witness p>=L(A) from 8 hits at most one member of B. Thus witnesses must be absorbed by individual B members, with prescribed valuation residues. This does NOT imply distinct witnesses hit distinct members. Elementary.
10. Assembly (dependent on 2,3): r=2 target is equivalent to existence of k>=2 such that for all ordered positive disjoint intervals of minimum length >=k and every prime ell there exists a prime p with ell not dividing v_p(P(A))+v_p(P(B)). Forward: if all valuations divisible, reconstruct power. Reverse: any perfect power has a prime exponent divisor. This is an exact reduction, not a solution.

## Concentrate
The missing substantive lemma is a uniform obstruction to complementary valuation residues across two intervals, not the elementary valuation translation. L5 gives a sufficient condition, but existence of such a prime is not established and must not be assumed. L6 isolates squares when its hypotheses hold; those hypotheses are not universal. L8 supplies only one witness per exponent and does not prevent cancellation. A counting argument assigning distinct witnesses to distinct integers would be invalid without additional proof.

## Reproducible falsification plan (not executed)
Enumerate positive a<=b<c<=d<=N; precompute factorial prime-valuation vectors and subtract prefixes for each interval. Compute gcd of the summed vector's nonzero entries; gcd>1 identifies a perfect power. Record maximum min(lengths), endpoints, gcd, and exact prime factorization. Increase N; no finite bound establishes the full conjecture or its negation. Use parity vectors for square-only search as a separate optimization. No observed search results claimed.

## Handoff
Independent L1,L2,L4 can be formalized in parallel. Check Mathlib Nat.factorization, factorial factorization and factorization_mul APIs; exact names unverified. L8 needs a connected proof of the cited theorem. All statements remain proposals; no Lean execution, no external submission. Next step: find a genuinely uniform noncancellation lemma or an unbounded parametric counterexample family. Do not spend a full burner merely certifying L10 unless it supports a concrete attack.
