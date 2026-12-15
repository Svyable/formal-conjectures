# Erdős 930: bounty-directed attack, 2026-12-09/10

Research only. Not a full solution, external submission, or claim of priority. Bounty snapshot: $1,985 and no attempts displayed on https://conjectures.io/problems/erdos930-erdos-930 at inspection. Exact pinned target: fc-v2-erdos930-erdos-930-6b0d4e251e06f681514a9e97-formalized, source type SHA-256 a3172ae86bfc8ac0c80d9332595d33db458db0dc4dd107b7b45a7ffc7ce461f4. Source-fidelity: for every positive fixed r there must be a k such that all r disjoint positive integer intervals of lengths at least k have product not a perfect power. To refute, exhibit ONE fixed r and witnesses for EVERY k. Fixed-length infinite families, or a number of blocks growing with k, do not suffice.

## 1. Computational exclusion (r=2, unequal lengths)

Reproduce using `python3 search_cross.py 1000000` (NumPy, Python). Observed output:

    intervals 25999571 adjacent hash matches 49964
    groups 49854 disjoint candidate pairs 0 exact square pairs 0

All pairs of disjoint intervals with each length in [5,30] and endpoints <= 1,000,000 are excluded for squares by this search. The parity of each prime valuation is encoded by XOR with a seeded uint64 key for that prime; any square product necessarily has identical interval fingerprints. Collisions can produce false candidates, not hide true ones. All pairs within every equal-fingerprint group are considered, not only adjacent sorted entries. If there were disjoint candidates, exact integer multiplication and isqrt would check them. The run did not check cubes or other powers, longer intervals, or larger endpoints. No Lean certification. Existing PR #9 gives an equal-length four witness; this run does not improve that lower bound.

## 2. Affine-parametrization barrier

Let a_i be positive integer slopes, b_i integer offsets, L_i positive fixed lengths, and suppose the intervals [a_i t+b_i,a_i t+b_i+L_i-1] are positive and pairwise disjoint for all sufficiently large integer t. Set
    F(T)=prod_i prod_{j=0}^{L_i-1}(a_i T+b_i+j).
Choose i with maximal slope A=a_i. An equal-slope block cannot share a root with block i, because equality of intercepts would give a common integer for every t. For every smaller slope a_h<A, a root -(b_i+j)/A can coincide with a root in block h only if A/gcd(A,a_h) divides b_i+j. Choose one prime dividing each of these integers, and let s<=r-1 be the number of distinct chosen primes. Every j for which b_i+j is coprime to their product gives a simple root of F: no other block can share it, and within a block all roots are distinct.

By inclusion-exclusion, the number of such integers in an interval of L_i consecutive integers is at least
    L_i prod_{p chosen}(1-1/p) - 2^s >= L_i/2^s - 2^s.
(The count for any divisor differs from L_i/d by less than one, including negative offsets.) Thus if all lengths are at least 2^(r-1)*(2^(r-1)+3), F has at least three distinct simple roots. It is not a constant times a polynomial perfect power. Furthermore the standard effective superelliptic finiteness theorem with at least three simple roots implies only finitely many integer t yield F(t)=y^e, integers |y|>1,e>=2. See https://ndl.ethernet.edu.et/bitstream/123456789/55922/1/Yuri%20F.%20Bilu.pdf (Bilu, theorem in section 13.5) and the classical Schinzel–Tijdeman exponent bound; the simple-root hypothesis is important. Values 0,1,-1 also arise at finitely many t since F is nonconstant.

For r=2, lengths >=4 already ensure at least three simple roots. If slopes equal, all roots are simple. Otherwise let L be the maximal-slope block length, M the other length. The common root count C<=ceil(L/2) and C<=M, since only multiples of a divisor >=2 can match. If L>=6 there are at least floor(L/2)>=3 simple roots from the first block. If L=4 or 5, L+M-2C>=3 because M>=4. Thus no fixed two-block affine family with both lengths >=4 can give infinitely many perfect powers. This does NOT exclude varying slopes/offsets/lengths across witnesses, nonlinear polynomial families, or arbitrary integer pairs. Constant blocks can also be allowed as long as their product is positive and at least one block varies; apply the same simple-root argument to the varying blocks only. This proof route is related to the known polynomial/Pell constructions: https://personal.math.ubc.ca/~bennett/BeVL-Oct18-2011b.pdf and https://arxiv.org/abs/1601.05032. Prior-art search not exhaustive.

## 3. Quantitative prime-isolation bound for arbitrary perfect powers

Let [a_i,b_i], i=1,...,r, be ordered disjoint positive intervals of lengths L_i=b_i-a_i+1 and largest endpoint X=b_r. Suppose their product is a perfect power. Assume a prime gap estimate: for every sufficiently large B, every open subinterval of [B/2,B] of length > C B^theta contains a prime, with fixed 0<theta<1. This follows with theta=21/40=0.525 from Baker–Harman–Pintz, https://doi.org/10.1112/plms/83.3.532, by allowing a constant factor and choosing a closed subinterval away from the endpoints.

**Claim:** for fixed r,
    max_i L_i = O_r(X^(1/(2-theta)) (log(2X))^(r-1)).
The implicit constant also depends on the prime-gap estimate. In particular the exponent is 40/59 with the above theorem, strictly below 1.

Proof: fix i, B=b_i. If L_i<=2 sqrt X+2 the desired local estimate below is immediate. Otherwise B>=L_i>2 sqrt X, so every prime p in J=(max(a_i-1,B/2),B) has p^2>X. J has length min(L_i,B/2)>=L_i/2. The prime itself belongs to block i; no smaller interval contains a multiple of p, and no second multiple lies in block i. If p divides no integer in a later block, its valuation in the product is exactly one, impossible for any perfect power.

For each later interval j, remove from J the closed real intervals [a_j/k,b_j/k] for integers 2<=k<=floor(2X/B). These contain all p in J whose multiples lie in block j. The total removed length is at most
    sum_{j>i} L_j * (1+log(2X/B)).
The number of removed intervals is at most 2r X/B. Consequently the remaining open set has at most 1+2r X/B components. All of these components contain no primes by the valuation-one argument, so each has length <= C B^theta, for B large (adjust constants for bounded B). Comparing lengths yields
    L_i/2 <= (1+log(2X)) sum_{j>i} L_j + C_r X B^(theta-1)
           <= (1+log(2X)) sum_{j>i} L_j + C_r X L_i^(theta-1).
The last inequality uses B>=L_i and theta<1. If L_i<=4(1+log(2X)) sum_{j>i} L_j, the local bound follows directly. Otherwise L_i/4 <= C_r X L_i^(theta-1), so L_i <= (4 C_r X)^(1/(2-theta)).
Combining with the small-L_i case (1/(2-theta)>1/2) gives
    L_i <= C'_r X^(1/(2-theta)) + 4(1+log(2X)) sum_{j>i} L_j.
Backward induction from i=r yields the claim. For the last block alone, the same argument with no removed intervals gives L_r=O(X^theta) once X large, since p>X/2 implies p^2>X automatically. One can retain the sharper local endpoint-dependent inequality rather than the global bound.

This bound applies to all power exponents, not just squares. It is not uniform in X and hence does not prove #930. It rules out any construction with macroscopic interval lengths; more quantitatively a counterexample family must have maximum length sublinear by a power. No priority claim.

## 4. Decision and gap ledger

- Exact full target remains open in this work.
- The bounded search excludes a finite box and is reproducible; not a universal mathematical proof.
- Affine barrier and prime-isolation argument are written proofs, not certified Lean reductions. Need formal infrastructure for finite intervals, valuation-one, finite union lengths, prime gap input and simple-root counts; the analytic dependencies are not known here to be end-to-end available in Lean.
- Literature: Erdős/Selfridge r=1; Ulas and Bennett/van Luijk give fixed-length families with larger block counts; recent reported Ulas result https://itsdavis.com/solved-conjectures/results/ulas-disjoint-square-blocks/proof/ has block count depending on length, not a refutation of 930.
- Highest value next target: nonlinear families with a fixed number of blocks as length grows, or a uniform-in-X unique-prime valuation obstruction. No evidence that either has been discharged.
- No changes to upstream conjecture statements, no admissions or theorem status changes. No external bounty submission.
