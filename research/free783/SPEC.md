# Finite removal certificate for Erdős #783

Audit date: 2026-12-12. This is a specification and an ordinary mathematical
argument. Record the exact Lean declaration, build output, axioms and immutable
commit separately. No novelty or registry status is certified here.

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

## Number-theoretic bridge: formal composition pending

Require \(N\ge1\), pairwise-coprime \(A\subseteq\{2,\ldots,N\}\), and \(w(a)=1/a\).
For uniform \(n\in\{1,\ldots,N\}\), define
\(Y(n)=\#\{a\in A:a\mid n\}\),
\(D=\mathbb E(Y-1)_+\), \(B=\mathbb E\binom Y2\),
\(T=\mathbb E\binom Y3\), and \(\mu=\sum_{a\in A}1/a\).

The following bridge is checked mathematically; its connected Lean proof
remains a separate obligation. The companion script can replay finite cases.

\[
B=\sum_{a<b}\frac{\lfloor N/(ab)\rfloor}{N},\qquad
3T\le\mu B,\qquad D\le B,\qquad E\le2B.
\]

Cauchy–Schwarz gives \(B\le(1+\mu/2)D\), hence
\(D\le E\le(2+\mu)D\).
The pointwise Bonferroni inequality
\((y-1)_+\ge\binom y2-\binom y3\) improves the small-budget estimate to
\((3-\mu)E\le6D\). Thus for \(\mu<3\),

\[
\tau^2\le2E\le\frac{12D}{3-\mu}.
\]

Let \(\sigma=\Pr(Y=0)\), \(F=\mu-\mathbb E Y\).
Then \(F\ge0\) and \(\sigma=1-\mu+F+D\).
If \(\mu\le C\le\log2\) and \(\Delta=\sigma-(1-C)\), then

\[
\tau^2\le\frac{12\Delta}{3-C},\qquad D\le\tau.
\]

The latter charges every excess hit to a removed modulus. For \(N\to\infty\),
the separate estimate \(F\le|A|/N\le\pi(N)/N\to0\) gives:
\(\sigma=1-C+o(1)\) if and only if \(\mu\to C\) and \(\tau\to0\).
The finite graph theorem alone does not certify this classification.

## Hypothesis and falsifier ledger

| Premise | Exact role or boundary |
| --- | --- |
| Finite natural-labelled set | Supplies extrema, rank decrease and product monotonicity. Empty/singleton sets, zero labels and \(N=0\) are allowed. |
| Nonnegative weights on the set | Required by the quadratic branches. A single edge of weights \(-1,1\) has \(E=-1\), so no squared deletion cost is at most \(2E\). |
| Distinct endpoints; \(ab\le N\) | Singletons contribute no loops. \(A=\{2,3\}\) has no edge at \(N=5\), one at \(N=6\). |
| Graph structure | Arbitrary graphs fail: three disjoint unit edges give \(\tau^2=9>6=2E\). |
| Pairwise coprimality | Needed only for the arithmetic bridge. \(A=\{2,4\}\), \(N=4\) has \(E=0\) but \(D=1/4\). |
| \(N\ge1\), \(2\le a\le N\) | Needed for the stated normalized arithmetic model and floor-loss estimate, not finite removal. |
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

The landing target is finite weighted removal. Until the arithmetic bridge
and floor-loss limit are connected in Lean, the #783 classification remains
outside its certified scope. Exact finite minimizers and large-budget
stability are outside this target.

Run: python3 research/free783/check.py

The script uses exact rational arithmetic and exhaustive cover search on
documented small instances, with explicit failures and nonzero exit status.
It also verifies expected counterexamples to missing hypotheses.
A passing replay is bounded computational evidence, not a kernel proof or
novelty certificate. Preserve its actual output alongside the Lean evidence.
