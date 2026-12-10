# Batch 7: torus isolation and subexponential length compression

**Status: written mathematical proof candidate, not Lean-certified or independently
reviewed.** Research only. No priority claim, upstream statement change, full
solution, or Palomar submission.

Parent: 2603fdd6eee92ea434a9185f594006b28408ec6d (Batch 6, PR #28).
Source: FormalConjectures/ErdosProblems/930.lean;
https://www.erdosproblems.com/930.
Analytic dependency: Terence Tao, *Products of consecutive integers with
unusual anatomy*, arXiv:2603.27990v1, Theorem 2.5,
https://arxiv.org/html/2603.27990v1 .
The theorem was checked against the HTML source on 2026-12-10.
The application to multiple disjoint blocks below is our proposed argument,
not a result attributed to Tao. Tao's Lemma 3.1 concerns one interval.

## 1. Exact target and logical direction

For every fixed integer r >= 1 and 0 < eta < 1/2, there exists
H0(r,eta) such that the following holds. Let (N_i,N_i+h_i],
1 <= i <= r, be ordered disjoint intervals of positive integers,
with N_i >= 0 and h_i >= 1 integral. Put H=max_i h_i,
D=max_i(N_i+h_i), Q=product of all their terms. If

    H >= H0(r,eta),  D <= exp((log H)^(3/2-eta)),

then some prime p has v_p(Q)=1. In particular Q cannot be powerful,
and cannot be a perfect power of any exponent >=2.

Corollary: for every fixed r and delta>0, sufficiently large D
in a powerful-product configuration forces

    H <= exp((log D)^(2/3+delta)).

For 0<delta<1/3 choose eta in (0,1/2) so that
(2/3+delta)(3/2-eta)>1. If the corollary fails along D->infinity,
H->infinity and the diameter hypothesis above holds. For delta>=1/3
the corollary is immediate from H<=D (for large D).

This strengthens the O_r(D^theta) compression of Batches 3–4 in
mathematical scope, without their two prime-counting hypotheses.
It is not a proof of the original uniform-in-D conjecture. The
ultra-short regime, in which H can grow arbitrarily slowly with D,
remains. No lower bound on min h_i is required for this new theorem.
The proof uses a compactness contradiction; it does not give a
numerical H0.

## 2. Backwards skeleton and gap list

Target: a valuation-one prime.
- A positive-measure open patch in the limiting prime distribution
  must produce exactly one multiple of p across all blocks.
- Eliminate p^2 multiples in the selected block by a separate marginal
  estimate; this avoids a joint high-dimensional quadratic phase.
- Build the limiting distribution from the saturated lattice of all
  bounded normalized-start relations and Tao's theorem.
- Construct the open patch using primitive characters, disjoint
  intervals of equal character, and the bounded-start boundary case.

Each step is proved in writing below. Lean work remains for the lattice
and torus infrastructure, weak convergence, analytic transfer, geometric
isolation, square-hit exclusion, and composition with the original
statement. The external analytic theorem is not presently a connected
Lean dependency.

## 3. Extract the limiting lattice

Suppose the target is false. Take a sequence of configurations
indexed by n, all with powerful Q_n, H_n -> infinity, and satisfying
the diameter bound. Write H=H_n, N_i=N_{i,n}, h_i=h_{i,n} in formulas.
Pass to a subsequence such that h_i/H -> ell_i in [0,1] for each i
and some ell_i=1. For every k in Z^r, pass by a countable diagonal
subsequence so that k dot N/H converges in the extended real line.
Let L be those k for which this limit is finite, and let lambda(k)
be its limit. L is a subgroup, lambda is additive, and L is saturated:
m*k in L for nonzero integer m implies k in L.

The finitely generated torsion-free group Z^r/L is free, say Z^d.
Choose an isomorphism and let a_i in Z^d be the image of the ith
standard basis vector. Thus k belongs to L iff sum_i k_i a_i=0.
Extend the real-valued additive map lambda from L to Z^r by choosing
a basis of L and complementary basis lifts of the quotient. Denote
the extension's values on the standard basis by b_i in R. Then
lambda(k)=sum_i k_i b_i for k in L.

If a_i=0, N_i/H->b_i>=0. If a_i!=0, N_i/H->+infinity, because the
sequence is nonnegative. If a_i=a_j, (N_j-N_i)/H->b_j-b_i; hence for
i<j the disjointness of the original intervals gives b_i+ell_i<=b_j.

For two nonzero parallel characters a_i,a_j, they cannot point in
opposite directions. Otherwise some positive integers m,m' have
m*a_i+m'*a_j=0, so m*N_i/H+m'*N_j/H has a finite limit, contrary
to both starts tending to +infinity.

## 4. Limiting distribution over primes

Fix any compact band [U,V] with 0<U<V<infinity and V<=2U.
On this band put u=p/H, x_i=N_i/p modulo 1. For a continuous test
f on [U,V] x T^r, where T=R/Z, the claimed limit is

 (log H/H) sum_{UH<=p<=VH} f(p/H,N_1/p,...,N_r/p)
   -> integral_U^V integral_{T^d}
        f(u, (a_i dot z + b_i/u)_i) dz du.                 (A)

Here dz is normalized Haar measure (point mass when d=0).
Proof: first take f=1_J(u)*exp(2*pi*i*k dot x), for J a subinterval.
Apply Tao Theorem 2.5 with P=UH, I=HJ, N=k dot N, M=0, j=1, smooth
periodic real/imaginary parts of exp(2*pi*i*x). The theorem gives
a prime sum versus log-weighted integral error O(H/log^2 H);
its coefficient restriction holds since |k dot N|=O_k(D) and
D<=exp((log H)^(3/2-eta)), with epsilon=eta/2 in Tao's estimate.
Negative coefficients can equivalently be moved into the test.
Constants are fixed for each k and band, and log(Hu)/log H->1
uniformly. After scaling, the continuous integral is

    integral_J exp(2*pi*i*(k dot N/H)/u) du + o(1).

For k in L this tends to integral_J exp(2*pi*i*lambda(k)/u)du.
For k outside L its magnitude tends to zero by integration by
parts, since the derivative of 1/u is bounded away from zero on
the band. Haar orthogonality yields exactly these integrals on
the right of (A). Finite Fourier polynomials in x and step
approximation in u approximate continuous tests uniformly (e.g.
Stone–Weierstrass and uniform continuity); the normalized total
prime mass is bounded by the same theorem for the constant test.
This proves (A). Inclusion of endpoints in J contributes at most
two primes, negligible after normalization.

## 5. Isolate one multiple in the limiting geometry

For a_i != 0, the condition that a block has a multiple of p is
controlled by the fractional start and scaled length. When
h_i/p<1, the block has exactly one multiple iff its fractional
start belongs to [1-h_i/p,1), excluding the special endpoint
case of fractional start zero (where there is no hit).
We use only strict interiors of hit and miss regions and avoid
both boundary points. At the limit, a positive-length block's
strict hit condition is

    a_i dot z mod 1 in (-(b_i+ell_i)/u, -b_i/u) mod 1.     (B)

A zero-length block has only a forbidden boundary hypersurface
a_i dot z + b_i/u = 0 mod 1; away from it, all sufficiently
late blocks miss. The proof seeks an open patch in (u,z) where
one block hits and all others miss with margins. Such a patch
yields a continuous nonnegative test f(u,x) <= 1 supported in
the corresponding open conditions on (u,x) (bounded-start
blocks handled directly). Its right-hand side in (A) is
strictly positive, because the map (u,z)->(u,x) is continuous and
a nonempty open patch has positive product Haar/Lebesgue measure.

### Case A: some ell_i>0 and a_i!=0

Choose a parallel class of nonzero characters containing a
positive-length block. Write its characters m_j*v, where v
is a primitive integer vector and all m_j>0 by Section 3.
Among members with ell_j>0 select i of largest m_j=m.
Take z0 in T^d with v dot z0=1/m modulo 1. Its fiber is connected
since v is primitive (extend v to a unimodular basis). For any
nonparallel character, its restriction to the fiber is nonconstant,
so its zero set is a proper measure-zero subset of the fiber.
Choose z0 off the finitely many such zero sets. If d=1 there
are no nonparallel characters, so this choice is automatic.
At z0 every nonzero parallel character of smaller positive
multiplier has nonzero value modulo 1 (there are none if m=1).

Choose u0 sufficiently large that:
- all bounded-start blocks end strictly below u0 in scaled units;
- all lengths satisfy ell_j/u0<1;
- the shifts and hit widths O((|b_j|+ell_j)/u0) are sufficiently
  small that all nonparallel characters and smaller parallel
  characters with ell_j>0 miss throughout a small neighborhood
  of z0;
- the real intervals in (B) for characters equal to a_i fit
  within one common arc of length <1.

Vary z near z0 along a real lift in a direction with nonzero
v dot direction; the required change is O(1/u0). Choose
a_i dot z strictly inside the hit interval of block i.
This is possible since ell_i>0. Every other positive-length
block with the identical character misses, because the real
offset intervals are disjoint in their interiors by Section 3;
choose a strict interior point, so even touching endpoints
of those intervals are avoided. All other positive-length
nonzero-character blocks miss: they are either nonparallel or
have smaller multiplier in the selected class. Larger multipliers
in that class have length zero by choice of m. Remove all
zero-length nonzero-character forbidden hypersurfaces from this
nonempty open patch; each is a proper measure-zero subset of
T^d. A point remains. By continuity choose a small open band
about u0 and open neighborhood about that point with strict
margins, maintaining all conditions. Bounded-start blocks
contain no multiple since p exceeds their ends.

Thus (A) guarantees >= c H/log H primes with exactly one
multiple across the blocks for some c>0 along the extracted
subsequence. The fixed test may depend on the extracted
limits; no uniform rate in those limits is needed in a
contradiction proof.

### Case B: every positive-length block has a_i=0

There is at least one such block. Choose the last one, i.
Put B=b_i+ell_i>0. Select u0 in (max(b_i,B/2),B), avoiding
all values b_j/m for later bounded-start zero-length blocks j
and positive integers m. In a compact subinterval away from 0
only finitely many such values occur, so such a choice exists.
For all sufficiently late configurations and u near u0:
p lies inside block i and 2p exceeds its end. Earlier blocks
end below p by ordering; later bounded-start blocks miss every
multiple of p by the strict separation just chosen. Later
unbounded-start blocks have zero scaled length; their
nonzero-character forbidden hypersurfaces can all be avoided
at u0, with an open patch of positive Haar measure. If d=0
there are no such blocks. Apply (A) to a test restricting
only the unbounded-start fractional coordinates; all bounded
blocks are handled by direct inequalities. Again obtain
>=c H/log H primes with exactly one multiple, now the
integer p itself. Its valuation is automatically one.

## 6. Exclude squares in Case A

For the chosen block i in Case A and the fixed prime band [U,V],
the previous argument gives c>0 with >=c H/log H singleton-hit
primes. We show that p^2 hits in that block account for
o(H/log H) primes along a further subsequence, without any
assumed independence from the linear reciprocal phases.

Pass to a subsequence on which A_n=N_i/H^2 -> A in [0,+infinity].
If A=0, the block ends below (UH)^2 eventually, so there is
no p^2 hit. If A>0 is finite, a p^2 hit requires the distance
of N_i/p^2 modulo 1 from 0 to be <= h_i/p^2 <=1/(U^2 H).
Thus for any fixed 0<rho<1/8 it lies in the rho-neighborhood
of the integers for sufficiently large H.

Choose a smooth periodic majorant W_rho(x) in [0,1], equal
to 1 at distance <=rho from an integer and zero at distance
>=2rho. Tao Theorem 2.5, with j=2, first parameter 0, second
N_i, and test W(x,y)=W_rho(y), bounds the normalized square-hit
count above by

   integral_U^V W_rho(A_n/u^2) du + o(1).

If A is finite positive, this tends to the same integral with
A; as rho->0 it tends to zero by dominated convergence, since
A/u^2 is strictly decreasing and takes integral values only
at finitely many points of the band. If A=+infinity, the
integral tends to (V-U) times the torus mean of W_rho, which
is <=4rho. Proof: approximate the fixed smooth function by a
finite Fourier polynomial; every nonconstant mode tends to
zero by integration by parts on the band for phase A_n/u^2.
In both cases take limsup in n and then rho->0. This proves
the asserted o(H/log H) bound along the further subsequence.
The remaining singleton-hit primes include one with no p^2
multiple, hence v_p(Q)=1. Contradiction.

This completes the proposed written argument given Tao's stated theorem
and the elementary lattice, Fourier, and measure arguments
above. Every non-powerful product is not a perfect power.

## 7. Verification and remaining frontier

- Source check: arXiv HTML v1 Theorem 2.5 permits fixed smooth
  two-variable periodic tests, any I subset [P,2P], j>=1,
  parameters O(exp(log^(3/2-epsilon) P)), error
  O_{epsilon,A}(||W||_{C^3} P/log^A P).
- The limiting argument deliberately does not require a
  quantitative relation lattice or convergence uniform in
  its basis. A hypothetical infinite counterexample sequence
  fixes all limiting data before the analytic estimates.
- Edge cases: d=0, equal characters and touching intervals,
  opposite character signs, zero scaled lengths, bounded starts,
  and all three limits of N_i/H^2 are addressed above.
- Independent review and Lean replay: NOT RUN. No assertion of
  kernel certification, unconditional formal proof, or novelty.
- Exact finite geometry regression executed in JavaScript (same function
  committed in check_torus_isolation.js; replay with
  `node research/erdos930/check_torus_isolation.js`).
  Output: {"checked":1536,"rank1":1024,"rank2":512,"probes":1301536,
  "u":256,"den":15360,"maxBlocks":8,"zeroLength":546,
  "repeatedCharacter":1823}.
  Every generated configuration had a strict singleton-hit witness,
  evaluated with integer modular arithmetic. Rank one used grid
  enumeration; rank two used seeded grid sampling. The cases include
  equal-character disjoint offsets and zero-length limit blocks.
  This does not prove the geometry in higher rank, (A), the square-hit
  estimate, or the asymptotic theorem.

Highest-leverage remaining mathematical target: the ultra-short
regime D > exp((log H)^(3/2-eta)) for every fixed eta>0 small.
The present argument cannot transfer reciprocal phases over primes
there. A uniform-in-D singleton-prime lemma for that regime may
itself be stronger than #930 (because powerful products are a
larger class than perfect powers). Explore a genuinely
exponent-sensitive obstruction or explicit counterexample to that
stronger target before investing in a full powerfulness attack.
For the original theorem, it is enough to rule out perfect powers
with all h_i tending to infinity, not merely to tighten a
diameter-dependent bound on H.
