# OEIS A234360, conjecture 4: independently replayed disproof

**Status:** existing published Lean disproof, independently reproduced arithmetic; new Lean bridge not locally built. No new mathematical priority is claimed. This is a fork-local research package, not a benchmark status change or upstream submission.

- Exact benchmark: [FormalConjectures/OEIS/234360.lean](../../FormalConjectures/OEIS/234360.lean), `OeisA234360.conjecture_4`.
- Prior proof and discovery: Dev Pratap Singh, 2026-11-26, with AI assistance (Claude). [Pinned Lean proof](https://github.com/DevSingh05/oeis-a234360/blob/2dd137006c176c1b8780f50452e9a102f695d80c/OeisA234360/Main.lean), [upstream issue #8358](https://github.com/google-deepmind/formal-conjectures/issues/8358), [existing upstream PR #8359](https://github.com/google-deepmind/formal-conjectures/pull/8359), [external build receipt and review](https://isitsolved.com/journal/2611.00360/three-of-the-four-assertions-of-suns-conjecture-3-28-oeis).
- Original source: [OEIS A234360](https://oeis.org/A234360), [Sun, arXiv:1211.1588](https://arxiv.org/abs/1211.1588).

## Exact target and method

At n=3998 let t=phi(n-k). For all integers 1 <= k < n:
* If t is even, equality (p+1)^2 = k^2 (k+1)^t forces p = k (k+1)^(t/2) - 1 by injectivity of squaring on natural numbers. Reject p by a proper divisor or by a failed base-2 Fermat congruence (p > 2).
* If t is odd, test the entire right-hand side for being a square. At k=3996 and 3997 it is not a square.

This refutes the universal statement, without using its unproved benchmark declaration. No claim about minimality is made by this replay.

## Independent exact arithmetic replay

```sh
cc -O3 -Wall -Wextra replay.c -lgmp -o replay
./replay
```

Observed on 2026-12-07, Chicago time:
```text
n=3998 proper divisors=3430 Fermat base 2=565 nonsquares=2 total=3997
```

The run used the same totient sieve, divisor cutoff 10000, exact GMP modular powers and square tests. The committed source adds an explicit p>2 guard and coverage exit check; a separate Python gcd-count totient replay confirmed all 3995 even-exponent candidates exceed 2 and the two odd exponents are both 1. The strengthened source itself has not been re-run end to end in this session.

## Lean replay

The bridge is intentionally outside the statement library. Use the original proof's pinned Lake environment (Lean 4.33.1, formal-conjectures revision 9097e2f90e66d2f6244209cb1c07f7120d17ec53):

```sh
git clone https://github.com/DevSingh05/oeis-a234360.git
cd oeis-a234360
git checkout 2dd137006c176c1b8780f50452e9a102f695d80c
lake exe cache get
lake build
lake env lean /absolute/path/to/ProofBridge.lean
```

The original proof has a reported independent kernel check. The new bridge imports the original proof, proves two small square-reduction lemmas, and states the exact universal negation. Inspect all three `#print axioms` results; only standard axioms are acceptable. No local Lean/Lake or outbound Git access was available, so the bridge has not been elaborated here. Do not use it as a new verified-proof claim.

## Landing policy

No benchmark theorem/category was changed. The existing upstream PR should not be duplicated; a Palomar registration and the repository's normal build/review gates are needed for a formal_proof status change. The external proof link above is evidence, not a newly issued Palomar entry.
