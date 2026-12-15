# Erdős 49: composite tails and prime capacity

Status: **written mathematical reduction, computationally checked on a finite
range, not Lean-certified**. No solution, novelty, or bounty claim. AI-assisted
research (ChatGPT GPT-6.2), 2026-12-09/10. Isolated fork-local branch.

## Scan and pinned specification

- [Live target](https://conjectures.io/problems/erdos49-erdos-49-variants-primes-maximal):
  displayed $1,998 and no attempts when inspected.
- [Pinned bundle](https://github.com/conjectures-io/conjectures-tasks/tree/main/versions/fc-v2-variants-primes-maximal-34155cb22f9205957c6deb8a-formalized);
  task id fc-v2-variants-primes-maximal-34155cb22f9205957c6deb8a-formalized,
  source type SHA-256 1cd711ac7e80ce6d0cb4a09075bd614e63813dd03bddd1dc332ddfa76a871d23.
  Task commitment SHA-256 1b2405ba10322fe22d7e97830758cc3599f213d3abebacc78e3a6b4afe970098.
- Fork source: FormalConjectures/ErdosProblems/49.lean, blob
  ac68004489a2bac5e4c43ceb6b058cc4366eb6b6. Definition f is the supremum
  of sizes of finite subsets of [1,N] on which Nat.totient is strictly monotone.
  Displayed bounty type: forall N : Nat, 2 <= N -> Erdos49.f N = N.primeCounting.
  The bounty page warns of an audit patch; the full patched bundle was not
  independently built or compared.
- [Tao, 2024](https://arxiv.org/abs/2309.02325) supplies an asymptotic bound,
  not this exact extremality variant.
- [Thesis unit 1167](https://thsis.org/board/1167) reports an exhaustive LIS
  search through 4.2e9 and discusses prime-free intervals near squares. This
  is an external report, not independently reproduced here. Our smaller
  experiment checks the alternative recurrence, not a new search record.

Write phi for Euler's totient and pi for prime counting. A composite means
an integer at least 4 which is not prime.

## Exact destination statement

For every nonempty chain of composites c_1 < ... < c_t with
phi(c_1) < ... < phi(c_t),

    t <= pi(c_t) - pi(phi(c_1)).                         (C)

This says that the number of composites in the chain does not exceed the
number of primes in (phi(c_1), c_t]. The bound applies to all lengths and
all endpoints, not only a single composite or a prime gap.

Backwards skeleton:
1. Prime subset gives f(N) >= pi(N).
2. A least counterexample to f(N) <= pi(N) yields a composite suffix
   violating (C).
3. A violation of (C) yields a concrete strict totient chain beating the
   primes, using a prime prefix.
4. Equivalently, establish the ordered-prime matching criterion below.
5. Missing decisive mathematical lemma: (C) for arbitrary chains.

## Written equivalence

Suppose (C) fails. Take every prime p <= phi(c_1), followed by the
composites c_1,...,c_t. Since phi(c_1) < c_1 and phi(p)=p-1 <
phi(c_1), this is strictly increasing both in integer and totient order.
Its size is pi(phi(c_1))+t > pi(c_t), refuting the target at N=c_t.

Conversely suppose the target fails, and let N>=2 be the least integer
with f(N)>pi(N). The other direction cannot fail because the primes
always form a chain. N=2 cannot fail: phi(1)=phi(2)=1. Choose a strict
chain of size >pi(N) in [1,N]; its last integer must be N, or a smaller
prefix would fail (a chain contained in [1,2] has size <=1).
If 1 occurs, replace it by 2, which is not already present, without
changing its totient or relative order. N cannot be prime: removing N
would leave a chain of size >pi(N)-1=pi(N-1), contradicting minimality.

Let c_1,...,c_t be the nonempty final block of composites after the last
prime p (if present). If p exists, the prefix through p has size at
most pi(p) by minimality of N. Strict increase at the join implies
p-1 < phi(c_1), hence p <= phi(c_1).
If there is no prime, the prefix is empty. In either case total size
is at most pi(phi(c_1))+t. Since c_t=N and total size >pi(N),
(C) fails.

Thus the full target is equivalent to (C). The argument also gives
equivalence when all endpoints are bounded by any fixed N>=2.

## Ordered matching definition

For a composite chain, assign c_i a distinct prime from
(phi(c_i), c_i], in increasing order. Let r_i be the prime index
chosen by the greedy earliest-feasible algorithm, with r_0=0.
Temporarily ignore upper bounds:

    r_i = max(r_(i-1)+1, pi(phi(c_i))+1)
        = max_{1<=j<=i} (pi(phi(c_j))+i-j+1).

The first equality selects the earliest prime above the previous
assigned prime and above phi(c_i); the second follows by induction.
Since greedy chooses the earliest feasible index, a matching exists
if and only if r_i <= pi(c_i) for each i. By the unrolled recurrence
this is exactly (C) on every contiguous subchain c_j,...,c_i.
Consequently the universal matching assertion is equivalent to the
full target, not an additional assumption.

A one-element check alone is insufficient as a proof of the matching
criterion: distinct composites may compete for the same prime slots.
In particular a proof by bounding just the largest prime gap must
still address multielement capacity.

## Attack: weighted dynamic program

For composite c define V(c) as the maximum cardinality of a chain
ending at c consisting of an initial block of all primes up to
phi(first composite), followed by composites only. The start is
allowed to vary. Then

    V(c) = 1 + max(pi(phi(c)), max{V(d): d<c composite, phi(d)<phi(c)}).

An empty inner maximum is zero. This is exact by separating a
one-composite tail from a tail obtained by appending c. Conversely
each recurrence choice is realizable. Thus (C) fails on a chain with
last element c if and only if V(c)>pi(c). A Fenwick prefix-maximum
tree keyed by totient implements the recurrence in O(N log N) time
and O(N) memory with an integer totient sieve and prime counts.

Run from this directory:

    g++ -O3 -Wall -Wextra -pedantic -std=c++17 check.cpp -o check
    ./check 10000000
    ./check 500

Observed outputs (local C++17 execution; the tested source also
contained one unused standard header, removed in the committed copy):

    bound=10000000 composites=9335420 ties=4 last_tie=121 violations=0
    bound=500 composites=404 ties=4 last_tie=121 violations=0

Independent Python check using direct gcd-counted totients,
bisect_left LIS on every prefix and the quadratic weighted recurrence
through 500 agreed; the tie endpoints were 4, 9, 25, 121.
A tie means V(c)=pi(c), not that c is the only possible last
element of an optimal chain over a larger range.

## Concentrate / certify / reduce

Ranked frontier: (1) prove (C) for arbitrary composite chains, or find
a violating chain; (2) formalize the least-counterexample and greedy
matching equivalence; (3) improve finite counterexample generation
only if the search reaches beyond prior bounds or tests a new
structural hypothesis.

Lean/lake are unavailable in the execution environment. No Lean
elaboration, kernel replay, axiom audit, or task comparator was run.
The next proof task is the exact implication (C) -> target and its
converse, with Nat.totient and Nat.primeCounting definitions checked
against the immutable bounty bundle. The open mathematical gap is
(C); the equivalence and finite computation do not discharge it.
Keep original conjecture and category unchanged. Do not submit as a
completed bounty or Palomar result.
