# A finite fourth-moment improvement for maximal strong Sidon sets

Date: 12 December 2026.

## The theorem and its scope

Write $[N]=\{1,\ldots,N\}$. A set $A\subseteq\mathbb Z$ is **strong Sidon** if, whenever $a,b,c,d\in A$ and $a+b=c+d$, either $(a,b)=(c,d)$ or $(a,b)=(d,c)$. Thus unordered pair sums are distinct, including diagonal sums $2a$. The set is **maximal in $[N]$** if it is strong Sidon, is contained in $[N]$, and no point of $[N]\setminus A$ can be added while preserving that property.

**Theorem.** Let $N\ge 10$ be an integer. Every maximal strong Sidon set $A\subseteq[N]$, of cardinality $k$, satisfies

$$
\boxed{4000N<1999k^3+9999k^2.}
\tag{T}
$$

In fact the proof gives the stronger finite inequality

$$
\boxed{4000N+k<1999k^3+6000k^2.}
\tag{T+}
$$

If $s(N)$ is the smallest cardinality of a maximal strong Sidon subset of $[N]$, then

$$
\boxed{\liminf_{N\to\infty}\frac{s(N)^3}{N}\ge\frac{4000}{1999}>2.}
\tag{A}
$$

This document supplies a complete mathematical derivation of these statements. The accompanying Lean files are source candidates whose build and axiom-audit status must be read separately from the build artifacts. The mathematical derivation does not assume their successful elaboration. Priority and novelty remain under investigation.

The mechanism is a discrepancy between two finite distribution shapes. Adding two independent copies of a variable and subtracting a third forces a fourth central moment at least $7/3$ times the variance squared. A uniform interval grid cannot have nearly that distribution. Maximality, however, supplies two ordered signed-triple representations at almost every interval point once a quadratic-size exceptional set is removed. Combining the resulting common-mass lower bound with the moment obstruction improves the leading cubic counting constant.

## 1. The two finite probability laws

Fix $N\ge10$ and a maximal strong Sidon set $A\subseteq[N]$. Put $k=|A|$. We have $k\ge2$: the empty set can be enlarged, and any one-point set can be enlarged to a two-point strong Sidon set when $N\ge2$. For distinct $a<b$, the three possible unordered pair sums satisfy $2a<a+b<2b$.

For every integer $z$, define the normalized coordinate

$$
x(z)=\frac{z-(N+1)/2}{N}.
$$

Choose $a_1,a_2,a_3$ independently and uniformly from $A$, allowing repetitions, and set

$$
X_i=x(a_i),\qquad W=X_1+X_2-X_3.
$$

Because the coefficients $1,1,-1$ sum to one,

$$
W=x(a_1+a_2-a_3).
\tag{1.1}
$$

Let $P$ be the law of the integer $a_1+a_2-a_3$, and let $Q$ be uniform on $[N]$. We compare them on the common finite space

$$
\Omega=\{1-N,2-N,\ldots,2N\}.
$$

This space contains both supports: $2-N\le a_1+a_2-a_3\le2N-1$. Explicitly,

$$
p_z=\frac{\#\{(a,b,c)\in A^3:a+b-c=z\}}{k^3},\qquad
q_z=
\begin{cases}
1/N,&1\le z\le N,\\
0,&\text{otherwise}.
\end{cases}
\tag{1.2}
$$

Both weight arrays are nonnegative and sum to one. All mass outside $[N]$ is retained in $P$.

The coordinate $v_z=x(z)$ on $\Omega$ satisfies

$$
-\frac32\le v_z\le\frac32.
\tag{1.3}
$$

Indeed, its extreme values are $-3/2+1/(2N)$ and $3/2-1/(2N)$. Under $P$, this coordinate has the law of $W$. Under $Q$, it is the centered $N$-point uniform grid. Since $x$ is injective, comparisons of the coordinate laws have exactly the same total variation and common mass as the integer laws in (1.2).

For comparison with the Lean common support, writing $r=z+N-1$ identifies $\Omega$ with $\operatorname{Fin}(3N)$, and

$$
v(r)=\frac{2r-3N+1}{2N}.
$$

A target index $i\in\{0,\ldots,N-1\}$ maps to $r=i+N$. A source triple with zero-based indices $(i,j,\ell)$ maps to $r=i+j+(N-\ell)$. These formulas give the same coordinates as (1.1), including the endpoint margins.

## 2. Independent signed triples force a fourth-moment inequality

This part applies to any nonempty finite distribution, without a Sidon assumption.

Let $X$ be a finite real-valued random variable. Write

$$
m=\mathbb EX,\qquad
\sigma^2=\mathbb E(X-m)^2,\qquad
\kappa_4=\mathbb E(X-m)^4.
$$

For three independent copies $X_1,X_2,X_3$, put $W=X_1+X_2-X_3$. Then $\mathbb EW=m$. With $Y_i=X_i-m$, the centered signed triple is

$$
W-m=Y_1+Y_2-Y_3,\qquad \mathbb EY_i=0.
$$

Expanding the square, independence and the zero means eliminate the cross terms:

$$
V:=\mathbb E(W-m)^2=3\sigma^2.
\tag{2.1}
$$

Expanding the fourth power gives

$$
K:=\mathbb E(W-m)^4=3\kappa_4+18(\sigma^2)^2.
\tag{2.2}
$$

To see the coefficient $18$ directly, the three single-variable fourth powers contribute $3\kappa_4$. Each of the three unordered pairs of variables contributes $6\mathbb EY_i^2\mathbb EY_j^2=6(\sigma^2)^2$. Every remaining monomial contains some variable to the first power; its expectation vanishes by independence and the zero mean. The negative sign on $Y_3$ does not change the surviving even-power terms.

The elementary nonnegativity

$$
0\le\mathbb E\bigl((X-m)^2-\sigma^2\bigr)^2
=\kappa_4-(\sigma^2)^2
$$

now implies

$$
K\ge21(\sigma^2)^2=\frac73V^2.
\tag{2.3}
$$

No division by $V$ is used, so the assertion also covers zero variance. In particular, (2.3) holds for the law $P$ from Section 1.

The factor $7/3$ is sharp for this unrestricted finite statement. If $X$ takes the values $-a,a$ with equal probabilities, then $\kappa_4=(\sigma^2)^2$ and equality holds in (2.3).

## 3. Exact moments of the finite uniform grid

Let $U$ be uniform on

$$
\left\{\frac{i-(N-1)/2}{N}:0\le i<N\right\}.
$$

The involution $i\mapsto N-1-i$ negates each grid coordinate, so

$$
\mathbb EU=\mathbb EU^3=0.
\tag{3.1}
$$

The exact even moments are

$$
\mu_2:=\mathbb EU^2=\frac{N^2-1}{12N^2},
\qquad
\mu_4:=\mathbb EU^4=
\frac{(N^2-1)(3N^2-7)}{240N^4}.
\tag{3.2}
$$

For completeness, these identities follow by expanding about $(N-1)/2$ and using the finite power sums

$$
\begin{aligned}
\sum_{i=0}^{N-1}i&=\frac{N(N-1)}2,\\
\sum_{i=0}^{N-1}i^2&=\frac{N(N-1)(2N-1)}6,\\
\sum_{i=0}^{N-1}i^3&=\frac{N^2(N-1)^2}4,\\
\sum_{i=0}^{N-1}i^4&=
\frac{N(N-1)(2N-1)(3N^2-3N-1)}{30}.
\end{aligned}
\tag{3.3}
$$

Each formula in (3.3) is proved by induction: it is zero at $N=0$, and the right-hand side at $N+1$ minus the right-hand side at $N$ is $N^j$ for exponent $j$. Expanding the centered square and fourth power then yields

$$
\begin{aligned}
\sum_{i=0}^{N-1}\left(i-\frac{N-1}2\right)^2
&=\frac{N(N^2-1)}{12},\\
\sum_{i=0}^{N-1}\left(i-\frac{N-1}2\right)^4
&=\frac{N(N^2-1)(3N^2-7)}{240}.
\end{aligned}
$$

Dividing by $N^3$ and $N^5$, respectively, proves (3.2).

For $N\ge10$, these formulas give

$$
\frac{33}{400}\le\mu_2\le\frac1{12},
\qquad
\mu_4\le\frac1{80}.
\tag{3.4}
$$

The lower bound follows from
$\mu_2=1/12-1/(12N^2)\ge1/12-1/1200=33/400$.
For the fourth moment, the numerator in (3.2) is
$3N^4-10N^2+7\le3N^4$ for every $N\ge1$.

The threshold in (3.4) has a useful exact check:

$$
\mathbb EU_{10}^2=\frac{33}{400},\qquad
\mathbb EU_{10}^4=\frac{9669}{800000}.
$$

At $N=9$, the second moment is $20/243<33/400$. Thus the same lower-profile bound cannot be extended to $N=9$.

## 4. A quantitative common-mass obstruction

### 4.1. Total-variation convention and bounded tests

For probability weights $p_z,q_z$ on a common finite space, define

$$
\delta=1-\sum_z\min(p_z,q_z).
\tag{4.1}
$$

The identity $|p_z-q_z|=p_z+q_z-2\min(p_z,q_z)$ shows that

$$
\delta=\frac12\sum_z|p_z-q_z|.
\tag{4.2}
$$

This is the probability convention for total variation: half the $\ell^1$ distance.

If $0\le f_z\le C$ for every $z$, then

$$
\left|\mathbb E_Pf-\mathbb E_Qf\right|\le C\delta.
\tag{4.3}
$$

Here is a direct proof, including the constant. Put $c_z=\min(p_z,q_z)$. The nonnegative arrays $p-c$ and $q-c$ both have total mass $\delta$. Therefore

$$
\mathbb E_Pf-\mathbb E_Qf
=\sum_z(p_z-c_z)f_z-\sum_z(q_z-c_z)f_z
\le C\delta.
$$

Interchanging $P$ and $Q$ gives the opposite inequality. The test range is $[0,C]$, which is why the coefficient is $C$, rather than $2C$.

### 4.2. Separation from the grid

We prove

$$
\boxed{\delta(P,Q)>\frac1{2000}}
\tag{4.4}
$$

for the laws in Section 1. In fact the argument applies to any source satisfying (2.3) and any target satisfying (3.1) and (3.4), on coordinates bounded as in (1.3).

Suppose, for a contradiction, that

$$
\delta\le t:=\frac1{2000}.
$$

Let $m=\mathbb E_Pv=\mathbb EW$. The test $f=v+3/2$ lies in $[0,3]$. Since $\mathbb E_Qv=0$, (4.3) gives

$$
|m|\le3\delta\le3t.
\tag{4.5}
$$

For every coordinate,

$$
|v-m|\le\frac32+3t=\frac{3003}{2000}
\le R:=\frac{151}{100}.
\tag{4.6}
$$

Use (4.3) with $f=(v-m)^2$, whose range is $[0,R^2]$. The target expectation is

$$
\mathbb E_Q(v-m)^2=\mu_2+m^2.
$$

Consequently the source variance satisfies

$$
V=\mathbb E_P(v-m)^2
\ge\mu_2+m^2-R^2\delta
\ge\frac{33}{400}-R^2t
=\frac{1627199}{20000000}
=:L_2>0.
\tag{4.7}
$$

Next use $f=(v-m)^4$, whose range is $[0,R^4]$. The target's zero first and third moments give

$$
\mathbb E_Q(v-m)^4=\mu_4+6m^2\mu_2+m^4.
$$

Equations (3.4) and (4.5) therefore imply

$$
\begin{aligned}
K=\mathbb E_P(v-m)^4
&\le \mu_4+6m^2\mu_2+m^4+R^4\delta\\
&\le \frac1{80}+\frac12(3t)^2+(3t)^4+R^4t\\
&=\frac{241608848161}{16000000000000}
=:U_4.
\end{aligned}
\tag{4.8}
$$

On the other hand, (2.3) and the positive lower bound (4.7) force

$$
K\ge\frac73V^2
\ge\frac73L_2^2
=\frac{18534436099207}{1200000000000000}
=:L_4.
\tag{4.9}
$$

These rational bounds contradict each other. Their exact difference is

$$
L_4-U_4=
\frac{103443121783}{300000000000000}>0.
\tag{4.10}
$$

All inequalities are finite, and all numerical constants in this contradiction are rational. This proves (4.4). Equivalently, the common mass obeys

$$
\sum_{z\in\Omega}\min(p_z,q_z)<\frac{1999}{2000}.
\tag{4.11}
$$

## 5. Maximality supplies doubled representations away from exceptions

### 5.1. The exact blocking criterion

For $x\in[N]\setminus A$, maximality implies that adjoining $x$ creates a nontrivial equality of unordered pair sums. Since $A$ itself is strong Sidon, at least one pair uses $x$.

If $x$ appears once on both sides, it cancels and the pairs are identical. If a double $2x$ equals a pair $x+a$, then $x=a$, contrary to $x\notin A$. The remaining possibilities are exactly

$$
x=a+b-c\quad\text{or}\quad 2x=a+b
\qquad(a,b,c\in A).
\tag{5.1}
$$

Conversely, either displayed form creates a nontrivial pair-sum collision when $x\notin A$. Thus (5.1) is an equivalence for outside points.

### 5.2. The elementary exact cubic count

For a triple blocker $x=a+b-c\notin A$, the minus element $c$ differs from both plus elements. Otherwise the value would lie in $A$.

When $a\ne b$, there are at most $\binom{k}{2}(k-2)$ choices of an unordered plus pair and the minus element. When $a=b$, there are at most $k(k-1)$ choices. Midpoint blockers outside $A$ require distinct plus elements and contribute at most $\binom{k}{2}$ possible values. Including the $k$ occupied points, (5.1) gives

$$
\begin{aligned}
N
&\le k+\binom{k}{2}(k-2)+k(k-1)+\binom{k}{2}\\
&=\frac{k^3+k}{2}.
\end{aligned}
\tag{5.2}
$$

Different choices may give the same value; this only decreases the number covered. No uniqueness of blocker representations is assumed. We will use (5.2) in one of the two algebraic regimes below.

### 5.3. A quadratic exceptional set

Define the sets of integer midpoint and diagonal-triple values

$$
M=\left\{\frac{a+b}{2}\in\mathbb Z:a,b\in A,\ a<b\right\},
\qquad
D=\{2a-c:a,c\in A,\ a\ne c\}.
$$

Let

$$
E=[N]\cap(A\cup M\cup D),\qquad G=[N]\setminus E.
$$

The union bound gives

$$
|E|\le k+\binom{k}{2}+k(k-1)
=\frac{3k^2-k}{2}
=:e.
\tag{5.3}
$$

For every $x\in G$, the midpoint alternative in (5.1) is excluded. In a surviving representation $x=a+b-c$, the equality $a=b$ would put $x$ in $D$, so $a\ne b$. Hence $(a,b,c)$ and $(b,a,c)$ are two distinct ordered triples representing $x$. The source probability at $x$ therefore satisfies

$$
p_x\ge\frac2{k^3}\qquad(x\in G).
\tag{5.4}
$$

The triples sampled in Section 1 are ordered and allow repeated entries. The conclusion (5.4) concerns two distinct ordered representations; it does not discard diagonal triples elsewhere in the source distribution.

Since $q_x=1/N$ on $[N]$, (5.4) gives the common-mass lower bound

$$
\begin{aligned}
\sum_{z\in\Omega}\min(p_z,q_z)
&\ge |G|\min\left(\frac1N,\frac2{k^3}\right)\\
&\ge (N-e)\min\left(\frac1N,\frac2{k^3}\right).
\end{aligned}
\tag{5.5}
$$

The second inequality remains valid even when $N-e$ is nonpositive. Combining (5.5) with the strict upper bound (4.11) yields

$$
(N-e)\min\left(\frac1N,\frac2{k^3}\right)
<\frac{1999}{2000},
\qquad e=\frac{3k^2-k}{2}.
\tag{5.6}
$$

This is the finite point at which the moment mechanism strengthens the coverage count.

## 6. From overlap to the unconditional cardinality bound

There are two regimes. All denominators below are positive because $N,k>0$.

**Case 1: $k^3\ge2N$.** The minimum in (5.6) is $2/k^3$. Clearing denominators gives

$$
4000(N-e)<1999k^3.
$$

Substituting $4000e=6000k^2-2000k$ gives

$$
4000N+2000k<1999k^3+6000k^2.
$$

Since $k\ge0$, this implies (T+).

**Case 2: $k^3<2N$.** The minimum in (5.6) is $1/N$. Clearing denominators now gives

$$
N<2000e,
\qquad\text{hence}\qquad
2N<6000k^2-2000k.
\tag{6.1}
$$

The exact count (5.2), multiplied by $1999$, gives

$$
3998N\le1999k^3+1999k.
\tag{6.2}
$$

Adding (6.1) and (6.2) yields

$$
4000N<1999k^3+6000k^2-k,
$$

which is precisely (T+).

Thus (T+) holds in both regimes. It implies the advertised bound (T), since $6000k^2-k\le9999k^2$. This completes the finite proof.

## 7. The liminf inference requires no upper-bound construction

For every $N$, maximal strong Sidon subsets exist: starting from the empty set, repeatedly add an allowable point until none remains. The process stops because $[N]$ is finite. Therefore $s(N)$ is well-defined as a minimum over a finite nonempty family.

Put $k_N=s(N)$. The counting bound (5.2) forces $k_N\to\infty$: if $k_N$ stayed bounded along an unbounded sequence of $N$, then $2N\le k_N^3+k_N$ would fail.

Dividing (T) by $N$ and factoring its right-hand side gives, for $N\ge10$,

$$
4000<
\left(1999+\frac{9999}{k_N}\right)\frac{k_N^3}{N}.
$$

Consequently

$$
\frac{k_N^3}{N}>
\frac{4000}{1999+9999/k_N}.
$$

The expression on the right converges to $4000/1999$. Taking lower limits proves (A). This reasoning also applies to any choice of one maximal strong Sidon set for each $N$; minimality is not needed after the set has been chosen.

## 8. Checks that protect the mechanism

The exact regression checker accompanying this proof uses integer arithmetic and Python's `fractions.Fraction`. The exact-arithmetic regression run completed with exit code zero and the expected coverage:

- Every nonempty $A\subseteq[N]$ for $N=10,11,12$: 7,165 seeds and 1,705,984 ordered triples.
- Exact mean, variance, fourth-moment identity, the $7/3$ inequality, and the TV gap, retaining all signed-triple mass outside $[N]$.
- The exceptional-set and common-mass inequalities, the exact cubic count, and (T+) for every maximal strong Sidon seed found in that enumeration.
- Direct grid moments for $1\le N\le12$, including the exact $N=10$ boundary and the $N=9$ lower-profile falsifier.
- The rational contradiction (4.10).

The checker also covers the separate finite Sidon-extension construction. Those extension checks are independent of the proof above.

Two ablations identify necessary inputs to the moment argument:

1. **Independence.** If $X_1=X_2=X_3=U_{10}$ are completely coupled, then $W=U_{10}$ and the TV distance is zero. The fourth-moment inequality (2.3) fails for this coupling. Product sampling is essential.
2. **The target fourth-moment profile.** For $X$ uniform on $\{-1/6,1/6\}$, its independent signed triple has masses $1/8$ at $\pm1/2$ and $3/8$ at $\pm1/6$. Its variance is $1/12$, its fourth moment is $7/432$, and equality holds in (2.3). Taking this law as its own target gives TV zero. Its first and third moments and variance satisfy the target profile, while $7/432>1/80$. The fourth-moment upper bound cannot be omitted.

These checks are finite regression evidence. The proof of the universal statements is Sections 1–7.

The checked script source is the Git blob `ffde10e05dea7ae9afd20444dc695245f53010d8`.
The script also places its SHA-256 digest in its output report.

## 9. Provenance, scope of the contribution, and formalization status

The historical problem asks for the existence of small inclusion-maximal Sidon sets. Ruzsa's 1998 paper constructs sets of size $O((N\log N)^{1/3})$; the publisher's abstract states that bound. See [Ruzsa, *A Small Maximal Sidon Set*](https://link.springer.com/chapter/10.1007/978-1-4757-4507-8_6), pp. 55–58; the journal version has DOI [10.1023/A:1009757824153](https://doi.org/10.1023/A:1009757824153).

The 2026 manuscript by Howe, Huffman, Kohlmeyer, and Kruer states an $O(N^{1/3})$ upper-bound construction. Its Proposition 1.2 records the weaker lower estimate $|A|\ge(N/3)^{1/3}$, and its linked Lean verification covers the original upper-bound target. See [the primary manuscript, Sections 1 and the verification appendix](https://hexagonmath.org/pdf/2611.00767v1) and [its versioned record](https://hexagonmath.org/2611.00767v1). That record licenses the manuscript under CC BY 4.0.

The stronger elementary count (5.2) is proved in full here. Neither upper-bound construction is used as a premise in this proof. The finite power sums, independence identities, and bounded-test comparison are elementary ingredients. The candidate contribution under review is their quantitative transfer from the shape of the signed-triple distribution to the strict maximal-Sidon lower constant.

Searches for the precise constant, for maximal Sidon sets with moment methods, and for Sidon kurtosis found no matching lower-bound statement. That search result is not a priority certificate. A specialist literature and duplicate review remains appropriate before making a novelty claim.

The Lean source candidates divide the argument into:

- `SignedMoments.lean`: exact independent finite moments and pushforward laws;
- `GridMoments.lean`: exact finite grid moments and profile bounds;
- `TotalVariation.lean`: bounded-test comparison and the rational finite moment barrier;
- `GridBarrier.lean`: the common-support transport and signed-grid TV gap.

The maximality blocker counts, overlap-to-cardinality transfer, and limiting conclusion in Sections 5–7 must be audited against their own formal declarations before being described as Lean-certified. Source availability, mathematical correctness of this written derivation, finite regression success, successful elaboration, and an axiom audit are distinct pieces of evidence.

The intended repository license for this original proof text and the accompanying original code is Apache-2.0, consistent with the project. Referenced papers retain their own licenses and copyright.
