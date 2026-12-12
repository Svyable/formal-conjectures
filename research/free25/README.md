# Finite gcd collision donor for Erdős #25

This module proves a finite arithmetic input. It makes no claim to solve the
density problem, prove an infinite limiting statement, or establish priority.

## Exact theorem

Let \(s\) be a finite **indexed** family of positive integers \(m_i\). Suppose
each prime divides at most \(r\) indices; repeated moduli count separately.
For every vector \(u\) over an ordered field \(R\),

\[
\sum_{i,j\in s}(\gcd(m_i,m_j)-1)u_i u_j
\le r\sum_{i\in s}(m_i-1)u_i^2.
\]

Declaration: `Erdos25.CollisionBudget.gcd_quadratic_le`.

The Lean hypotheses are `[Field R] [LinearOrder R] [IsStrictOrderedRing R]`;
no completeness or real-number construction is used. Four concrete rational
boundary examples are also checked in Lean.

The reciprocal specialization is
\[
\sum_{i,j\in s}\frac{\gcd(m_i,m_j)-1}{m_i m_j}
\le r\sum_{i\in s}\frac{m_i-1}{m_i^2}.
\]

Declaration: `Erdos25.CollisionBudget.reciprocal_gcd_budget`.

## Mechanism and hypothesis transport

Euler's totient divisor identity gives
\[
\gcd(a,m_i)-1=\sum_{\substack{d\mid a\\d>1,\ d\mid m_i}}\varphi(d).
\]
A nontrivial divisor has a prime divisor, so its index incidence is at most
\(r\). This proves the actual arithmetic row bound
\[
\sum_i(\gcd(a,m_i)-1)\le r(a-1).
\]
The identity \((u_i-u_j)^2\ge0\), multiplied by the symmetric nonnegative gcd
kernel and summed, converts the row bound into the quadratic estimate.
No variance estimate is assumed as an input.

| Premise | Role |
| --- | --- |
| Positive moduli | Required when each modulus itself supplies a positive row parameter. |
| Prime incidence counts indices | Repeated values are allowed and cannot be collapsed. |
| Arbitrary ordered-field vector | Signs are permitted; no positivity of \(u_i\) is needed. |
| Finite family | Every sum is finite; no convergence or density assertion is imported. |

## Falsifiers

For \(r\) identical moduli \(m_i=2\), with \(u_i=1\), both sides equal \(r^2\).
Every smaller coefficient fails.

The Lean formula uses natural-number subtraction before casting. If zero
moduli were admitted, \(m=(0,2)\), \(u=(1,1)\), \(r=2\) would give \(3>2\).
This is outside the proved positive-modulus domain.

`python3 -O research/free25/check.py` performs exact rational tests over
585 indexed families, including signed vectors, repeated moduli, equality,
and expected counterexamples. These tests supplement the kernel proof.

## Exact wall

The CRT covariance calculation, a zero-hit estimate, and every infinite
density passage remain outside this module. In particular, a future
\(\mathrm{Var}\le rH\) claim needs a separately certified CRT bridge.

The bounded-prime-incidence density corollary has a novelty weakness:
composite reciprocal mass is summable by charging a composite \(m\) to its
least prime divisor \(p\), using \(m\ge p^2\) and at most \(r\) charges per
prime. After the trivial modulus-1 case is handled, the divergent portion reduces
to primes and classical CRT arguments.
This is why this file is retained as a donor rather than a new density result.

## Reproduction

The repository pins Lean 4.33.1 and Mathlib commit
`0df444a360eaa60ab8c11dca51a86af692955474`.
The shared driver `python3 research/free783/certify.py` compiles this file
with warnings as errors and checks the printed axiom closure of all six
listed declarations against `propext`, `Classical.choice`, and `Quot.sound`.
See the PR's exact source SHA and observed verification record for status.

Code follows the repository's Apache-2.0 license. Imported Mathlib results
retain their source attributions. No code was copied from a research paper.
