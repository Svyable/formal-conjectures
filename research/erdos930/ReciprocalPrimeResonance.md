# Batch 6: reciprocal-prime resonance obstruction

Status: written proof candidate, conditional on imported published analytic results
(Tao Theorem 2.5), not kernel-certified. No claim of novelty or full solution.
Research only. Parent: 8e0a69e4531c9bf3cc62ec7b4f8f6d49e33ff05d.
Source target: FormalConjectures/ErdosProblems/930.lean (unchanged);
https://www.erdosproblems.com/930. Batch 2: PR #25; Batches 4–5: PR #27.

## Exact target

Write the r ordered disjoint positive blocks as (N_i,N_i+h_i], with
integers N_i >= 0, h_i >= 1, H=max h_i, D=max(N_i+h_i), and Q the
product of all their terms. Fix r>=1 and 0<epsilon<1/4. There exist
K_r>=1 and C_r>0 depending only on r, and H_0(r,epsilon), such that
if H>=H_0, D<=exp((log H)^(3/2-2epsilon)), and Q is powerful
(no prime valuation equals 1), then there exists a nonzero integer
vector c with max_i |c_i|<=K_r and |sum_i c_i N_i|<=C_r H.

Every perfect power of exponent >=2 is powerful. The target therefore
reduces counterexamples in this diameter regime to a finite union of
integer slabs, uniformly in the exponent. It does not assert absence
of points in those slabs. The ultra-short regime outside this diameter
condition is not treated. A block with N_i=0 automatically satisfies
the conclusion; this is intentional, not an excluded boundary case.

## Inputs and backwards skeleton

A singleton prime divisor excludes every exponent. To produce it:
1. Find a prime p in J=[3H/2,2H] with a residue hit in a longest block,
   no hit in other blocks, and no p^2 hit in the longest block.
2. Use a smooth nonnegative torus test with those support constraints.
3. Prove its continuous mean is bounded below by a constant times H
   when there is no short relation (uniform oscillatory integral).
4. Transfer the positive mean to primes using Tao's Theorem 2.5,
   applied to finitely many Fourier modes.
5. Contradict powerfulness.

Analytic input: Terence Tao, *Products of consecutive integers with
unusual anatomy*, arXiv:2603.27990v1, Theorem 2.5 and Lemma 3.1:
https://arxiv.org/html/2603.27990v1 .
The paper proves a two-frequency prime-to-integral estimate and uses it
for a single interval. The argument here is a proposed multiblock
application, not a theorem attributed to Tao. Also use elementary
Fourier approximation and the first-derivative oscillatory integral
bound (or the integration by parts proof below). These are not
connected Lean dependencies at present.

## Proof candidate

Relabel a longest block as block 1, h_1=H. For p in J we have
1/2<=H/p<=2/3 and h_i/p<=2/3. Write {x} for fractional part.

Let U(x_1,...,x_r) be the product of fixed smooth nonnegative
1-periodic bump functions of height at most 1: the first supported
in (3/4,7/8), all others supported in (1/8,1/4), each nonzero.
Let mu_r>0 be its torus integral. A positive U(N_i/p) implies
exactly one multiple of p in block 1 and none elsewhere, by
floor((N_i+h_i)/p)-floor(N_i/p).

If N_1 < H^2, no multiple of p^2 lies in block 1, since
N_1+H < (3H/2)^2 for H>=2; set V=1.
Otherwise take a fixed smooth nonnegative 1-periodic V of height
at most 1 supported in (1/100,99/100), equal to 1 on [1/50,49/50].
For H>=100, H/p^2 < 1/100, so positive V(N_1/p^2) excludes
a p^2 multiple in block 1. Set F(t)=U(N_1/t,...,N_r/t)V(N_1/t^2).
Thus F(p)>0 implies v_p(Q)=1 exactly. Powerful Q implies F(p)=0
for all primes in J.

### Uniform continuous lower bound

In the second case set A=N_1/H^2>=1. On J the variable s=N_1/t^2
ranges over [A/4,4A/9], length L=7A/36>=7/36. The set in this
interval with fractional part outside [1/50,49/50] has measure
at most 0.04(L+2) < L/2. The ratio of maximum to minimum |dt/ds|
on this interval is (4/3)^3. Consequently the measure of t in J
where V=1 is >= (H/2)*(1/2)*(3/4)^3 > H/20.
In the first case the bound is immediate. In either case
integral_J V(N_1/t^2) dt >= H/20.

Choose fixed finite Fourier truncations T_U and T_V uniformly
approximating U,V within delta>0. T_U retains its exact constant
coefficient mu_r; T_V=1 in the first case. Smoothness ensures
uniform convergence, with frequencies bounded by some K_r (take
the larger bound from the two cases). The choice delta is sufficiently
small in terms of mu_r; since U,V<=1, the product approximation
error is <= 2delta+delta^2.

For a nonzero U-frequency k, write A_k=sum k_i N_i and B_l=l N_1.
The no-relation hypothesis gives |A_k|>C_r H. Uniformly over every
real B, for |A|/H>=1,
  |integral_J exp(2pi i (A/t+B/t^2)) dt|
     <= O(H sqrt(H/|A|)).
Proof: scale t=Hu, let alpha=A/H, beta=B/H^2, u in [3/2,2].
The phase derivative (without 2pi) is -(alpha*u+2beta)/u^3.
The set |alpha*u+2beta|<=sqrt(|alpha|) has length <=2/sqrt(|alpha|).
Off this set the absolute derivative is >=sqrt(|alpha|)/8; split
at the at most one zero of the second derivative and at the edges
of the removed interval. On each resulting interval the derivative
is monotone and nonzero. Integration by parts (boundary terms and
variation of the reciprocal derivative) bounds the oscillatory
integral by O(1/sqrt(|alpha|)). The removed set contributes at most
its length. Rescaling proves the displayed estimate. No bound on
B is required for this integral step.

Expand T_U*T_V. The k=0 terms integrate to mu_r times the integral
of T_V(N_1/t^2), within mu_r*delta*H/2 of the V integral. All k!=0
terms contribute O_r(H/sqrt(C_r)), since the fixed Fourier coefficient
sum is finite. First choose delta sufficiently small, then C_r
sufficiently large. It follows that integral_J F(t) dt >= mu_r H/40
(for example, choose errors totaling at most mu_r H/40).
As F>=0, its logarithmically weighted integral is >=mu_r H/(40 log(2H)).

### Transfer to primes

For the finite modes of T_U*T_V use Tao Theorem 2.5 with P=H,
I=J, j=2, N=A_k, M=B_l, and W(x,y)=exp(2pi i(x+y))
(real and imaginary parts separately). The theorem's signed
parameters are harmless; if stated only for nonnegative
parameters, absorb signs into the periodic test W. The magnitudes
|A_k|, |B_l| <= O_r(D) satisfy the theorem's growth bound
O(exp((log H)^(3/2-epsilon))) under the assumed diameter regime.
The prime sum minus the weighted integral for the fixed Fourier
polynomial is O_(r,epsilon)(H/log^2 H), choosing A=2 in the
theorem (the exponent A in Tao's error term is unrelated to A_k).

Replacing the polynomial by F costs O(delta H/log H), by the
same theorem for W=1 (prime count) and the size of the weighted
interval. Choose delta initially small enough compared to mu_r
to make this error less than half the continuous lower bound.
For large H the remaining O(H/log^2 H) error is also smaller than
that bound. Thus sum_(p in J) F(p)>0, contradiction. This proves
the written target given the stated analytic input.

## Two-block specialization and bridge to Batch 2

If N_1,N_2>C_2 H, a short relation must involve two nonzero
coefficients with opposite signs. Hence there are 1<=a,b<=K_2
such that |a N_1-b N_2|<=C_2 H. Let t=floor(N_1/b), e_1=N_1-bt
(0<=e_1<b), e_2=N_2-at. Then |e_2|<=(C_2 H+a e_1)/b.
The factors take forms b*t+e_1+i and a*t+e_2+j, with bounded
slopes and offsets O(H). Every cross-block nonzero resultant is
O_r(H). A prime larger than that bound dividing factors in both
blocks must be associated with an exact root collision, as in
Batch 2. This bridge does not prove that a factor with a simple
root possesses a suitable large prime.

## Exact finite arithmetic check

Run python3 research/erdos930/check_reciprocal_resonance.py.
Observed: 709 prime/length pairs; 12023 first-hit residue checks;
12023 other-miss checks; 14612748 square-exclusion checks.
This tests only the local support implications, not the analytic
estimate or asymptotic theorem. No Lean replay was performed.
PR #27 had no returned workflow runs when checked in this session.

## Ranked remaining gaps

1. Independently review this written argument, especially uniformity
   of the Fourier truncation and the published analytic hypotheses;
   formalize the elementary residue and oscillatory estimates.
2. Attack the resonant slabs, starting with two blocks: bounded
   slopes, offsets O(H), and the nonzero-resultant bound. Need a
   uniform obstruction for large-prime valuation in simple-root
   factors, not just finiteness in a fixed affine family.
3. Treat D > exp((log H)^(3/2-2epsilon)), where the analytic
   transfer is unavailable. Do not conflate density-one estimates
   with exclusion of every counterexample.
4. Connect all analytic results in the pinned Lean environment.
   No Palomar or upstream submission until the full unconditional
   source statement is proved and independently replayed.
