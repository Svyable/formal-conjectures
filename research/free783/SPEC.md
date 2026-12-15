# Finite removal certificate for Erdős #783

Audit date: 2026-12-12. The finite repair theorem, actual divisibility moments,
and their connection are proved in the companion Lean modules. The stronger
split-graph statement, optimality limits, Bonferroni refinement and asymptotic
classification below are labeled written extensions. No novelty or registry
status is certified here.

## Exact finite target

Let \(N\in\mathbb N\), let \(A\subset\mathbb N\) be finite, and let
\(w:\mathbb N\to\mathbb R\) be nonnegative on \(A\). Define

\[
E_N(A,w)=\sum_{\substack{a,b\in A\\a<b,\ ab\le N}}w(a)w(b).
\]

Every unordered edge is counted once. There exists \(R\subseteq A\) such that

\[
\forall a\ne b\in A\setminus R,\quad N<ab,
\qquad
\left(\sum_{a\in R}w(a)\right)^2\le 2E_N(A,w).
\]

Equivalently, the least deletion weight \(\tau\) satisfies \(\tau^2\le2E\).
The graph has an edge between distinct \(a,b\) exactly when \(ab\le N\).
Primality, coprimality, positive labels, reciprocal weights, a budget, and
positive \(N\) are unnecessary for this graph theorem.

The Lean statements hold over every ordered field, using only
`[Field R] [LinearOrder R] [IsStrictOrderedRing R]`. The displayed real-valued
notation is a mathematical specialization. `rational_defect_repair` also
checks the concrete rational instance for the original finite integer data.
No module in this proof package needs the real-number construction.

## Backwards proof skeleton

Induct on \(|A|\). Empty and singleton sets have no edges. Otherwise let
\(a=\min A\), \(z=\max A\).

1. If \(N<az\), then \(z\) is isolated: for every other \(b\), \(a\le b\)
   implies \(N<az\le bz\). Remove \(z\) from the induction problem.
   Its cover and energy lift unchanged.
2. If \(az\le N\), then \(a\) is universal: every other \(b\le z\) has
   \(ab\le az\le N\). Put \(B=A\setminus\{a\}\), \(W=\sum_Bw\),
   \(x=w(a)\). The inductive cover of \(B\) has weight \(t\), with
   \(t^2\le2E_N(B,w)\). Two covers of \(A\) have weights \(W\) and \(x+t\).
   Also \(E_N(A,w)=xW+E_N(B,w)\).
3. For nonnegative \(W,x,t\),
   \[
   \min(W,x+t)^2\le2xW+t^2.
   \]
   If \(W\le x+t\), then
   \(2xW+t^2-W^2\ge(W-t)^2\ge0\).
   If \(x+t\le W\), then
   \(2xW+t^2-(x+t)^2=x(2W-x-2t)\ge0\).

An equivalent recursion selects the minimum vertex, recurses on its neighbors,
and retains its nonneighbors, which are all isolated. Both recursions strictly
decrease the finite cardinality and use the same quadratic inequality.

## Stronger mathematical scope, outside the first Lean target

The bound holds for every weighted split graph. Partition its vertices into a
clique \(K\) and an independent set \(I\). Write
\(W=\sum_Kw_k\), \(Q=\sum_Kw_k^2\),
\(s_k=\sum_{i\in I\cap N(k)}w_i\), and
\(\delta=\max(\{0\}\cup\{w_k-s_k:k\in K\})\).
Empty \(K\) is immediate. A cover omits at most one clique vertex, so
\(\tau=W-\delta\). Nonnegativity gives \(\delta^2\le Q\) and
\(\sum w_ks_k\ge Q-\delta W\). Hence

\[
2E=W^2-Q+2\sum w_ks_k
 \ge W^2+Q-2\delta W
 \ge(W-\delta)^2.
\]

This also yields \(\tau^2+Q-\delta^2\le2E\). The natural-product graph is split
by \(K=\{a\in A:a^2\le N\}\) and its complement. This is an audited written
argument, not a statement about what has been formalized.

## Sharpness: written argument only

For a complete graph on \(m\) unit-weight vertices,
\(\tau=m-1\), \(E=m(m-1)/2\), and
\(\tau^2/E=2(m-1)/m\to2\).
Such graphs arise from \(A=\{1,\ldots,m\}\), \(N=m^2\).

The constant is also optimal for reciprocal weights on pairwise-coprime
integers under any fixed budget \(C>0\). For sufficiently large \(P\), take
consecutive primes at least \(P\) up to the last partial reciprocal sum
\(\mu_P\le C\) before adding the next prime would cross \(C\).
Divergence of prime reciprocals ensures that this stopping point exists, and
\(0\le C-\mu_P<1/P\). Set \(N_P=(\max A_P)^2\).
The graph is complete, with

\[
\tau_P=\mu_P-\max_{p\in A_P}1/p\to C,\qquad
E_P=\tfrac12(\mu_P^2-\sum_{p\in A_P}p^{-2})\to C^2/2,
\]

because \(\sum p^{-2}\le\mu_P/P\). Thus \(\tau_P^2/E_P\to2\).
No prime-number theorem is needed. These are not small-budget near-minimizers:
their overlap energy stays positive. This limit proof is not in the first
Lean claim.

## Certified finite number-theoretic bridge

For the original sieving interpretation, take \(N\ge1\), pairwise-coprime
\(A\subseteq\{2,\ldots,N\}\), and \(w(a)=1/a\). The compiled finite theorem
actually needs only \(N>0\) and pairwise coprimality; the range restriction is
not assumed. Its rational version uses the field convention \(1/0=0\).

For uniform \(n\in\{1,\ldots,N\}\), define
\(Y(n)=\#\{a\in A:a\mid n\}\), \(D=\mathbb E(Y-1)_+\), and
\(\mu=\sum_{a\in A}1/a\). The arithmetic module proves from actual divisibility
counts that
\[
D\le E\le(2+\mu)D.
\]
There is no assumed moment estimate or conclusion-shaped hypothesis.
The proof uses exact coprime pair counts, a per-pair multiplicity budget,
finite weighted Cauchy, and the explicit two-sided floor comparison.

The connection module proves the convention identity
\[
\texttt{ThresholdRemoval.orderedEnergy}=2E
\]
and joins the two results:
\[
\exists B\subseteq A,\quad
\forall a\ne b\in B,\ N<ab,\qquad
\left(\sum_{a\in A\setminus B}\frac1a\right)^2
 \le2E\le2(2+\mu)D.
\]

| Formal endpoint | Module |
| --- | --- |
| `ThresholdRemoval.exists_repair_sq_le_orderedEnergy` | [ThresholdRemoval.lean](ThresholdRemoval.lean) |
| `overlapDefect_energy_bounds` | [OverlapMoments.lean](OverlapMoments.lean) |
| `orderedEnergy_eq_two_overlapEnergy` | [RepairDefect.lean](RepairDefect.lean) |
| `exists_harmonic_repair_sq_le_defect` | [RepairDefect.lean](RepairDefect.lean) |
| `rational_defect_repair` | [RepairDefect.lean](RepairDefect.lean) |

All names are under `Erdos783`. The first two modules have four and seven
named axiom audits; the connection has four. The independent #25 donor has
six. The certificate driver checks all 21 names, exact source bytes at the
chosen commit, the actual compiler version, and the Mathlib commit. Permitted
axioms are only `propext`, `Classical.choice` and `Quot.sound`.
A configured workflow is not an observed CI result; consult the PR for the
actual remote-run status.

## Written refinements and the next wall

The following stronger small-budget estimate is an audited mathematical
extension; it is not included in the named Lean endpoints. Put
\(B_2=\mathbb E\binom Y2\) and \(T=\mathbb E\binom Y3\). The pointwise
Bonferroni inequality
\((y-1)_+\ge\binom y2-\binom y3\), together with \(3T\le\mu B_2\) and
\(E\le2B_2\), yields
\[
(3-\mu)E\le6D,\qquad
\tau^2\le\frac{12D}{3-\mu}\quad(\mu<3).
\]

Also written, but not yet connected in Lean: for
\(\sigma=\Pr(Y=0)\) and \(F=\mu-\mathbb EY\),
\[
F\ge0,\qquad \sigma=1-\mu+F+D,\qquad D\le\tau.
\]
The last inequality charges excess hits to the removed moduli, using
coprimality and separation of the survivors.

If \(\mu\le C\le\log2\) and \(\Delta=\sigma-(1-C)\), these estimates give
\[
\tau^2\le\frac{12\Delta}{3-C}.
\]
For \(N\to\infty\), the separate floor-loss estimate
\(F\le |A|/N\le\pi(N)/N\to0\) then gives the small-budget classification:
\(\sigma=1-C+o(1)\) if and only if \(\mu\to C\) and \(\tau\to0\).
Formalizing that survivor identity, converse charge, and limit is the next
precise task. The current finite certificate does not claim exact minimizers
or large-budget prime-tail rigidity.

## Hypothesis and falsifier ledger

| Premise | Exact role or boundary |
| --- | --- |
| Finite natural-labelled set | Supplies extrema, rank decrease and product monotonicity. Empty/singleton sets, zero labels and \(N=0\) are allowed. |
| Nonnegative weights on the set | Required by the quadratic branches. A single edge of weights \(-1,1\) has \(E=-1\), so no squared deletion cost is at most \(2E\). |
| Distinct endpoints; \(ab\le N\) | Singletons contribute no loops. \(A=\{2,3\}\) has no edge at \(N=5\), one at \(N=6\). |
| Graph structure | Arbitrary graphs fail: three disjoint unit edges give \(\tau^2=9>6=2E\). |
| Pairwise coprimality | Needed only for the arithmetic bridge. \(A=\{2,4\}\), \(N=4\) has \(E=0\) but \(D=1/4\). |
| \(N\ge1\), \(2\le a\le N\) | Positive \(N\) permits normalization. The range restriction is used for the original sieving interpretation and floor-loss limit, not the finite arithmetic theorem. |
| Small budget | Needed to interpret \(1-C\) as the known optimum, not for finite removal. |

## Prior art and duplicate audit

- [Erdős problem #783](https://www.erdosproblems.com/783) records the source
  question and the asymptotic-value resolution.
- [Chojecki, Extremal coprime coverings under a reciprocal budget and a
  Dickman-type conjecture](https://www.ulam.ai/research/erdos783-final.pdf),
  Theorem 1.1: the asymptotic value \(1-C\) for \(C\le\log2\).
- [Tao, Sieving by coprime numbers, third version](https://terrytao.wordpress.com/wp-content/uploads/2026/02/erdos783-3.pdf),
  Theorem 1.1: the general Dickman lower bound.
- [Chojecki, Erdős Problem #783: sharp asymptotic value and a stability
  program](https://www.ulam.ai/research/erdos783-rem.pdf) discusses small-budget
  disjointness. Its main prime-tail rigidity statements, including Theorem 42,
  concern \(C>\log2\); independent verification is not asserted here.
- [Erdős–Ordman–Zalcstein, Bounds on Threshold Dimension and Disjoint
  Threshold Coverings (1987)](https://www.renyi.hu/~p_erdos/1987-03.pdf),
  page 1, condition (d): the classical isolated/dominating-vertex structure.

Targeted searches of weighted threshold/split-graph vertex-cover bounds,
these #783 sources and indexed Svyable/formal-conjectures code/PRs did not
locate the exact quadratic removal inequality or finite deficit certificate.
This records the search scope, not priority or absence of duplicates.
Unindexed branches, unpublished results and literature outside those searches
remain unaudited. No source code was copied from the papers.

## Exact wall and replay

The finite weighted removal theorem and its actual arithmetic connection are
complete. The remaining classification requires the survivor identity,
converse charge and floor-loss limit described above. Exact finite minimizers
and large-budget stability are outside this target.

Run: python3 research/free783/check.py

The script uses exact rational arithmetic and exhaustive cover search on
documented small instances, with explicit failures and nonzero exit status.
It also verifies expected counterexamples to missing hypotheses.
A passing replay is bounded computational evidence, not a kernel proof or
novelty certificate. Preserve its actual output alongside the Lean evidence.

Observed exact-rational replay: 59,202 checks passed, including 14,208 product-graph
instances, 2,533 coprime arithmetic instances, 900 threshold/weight perturbation
pairs, singleton boundaries, sharpness families and three expected falsifiers.
