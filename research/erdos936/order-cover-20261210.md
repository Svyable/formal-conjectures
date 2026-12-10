# Erdős 936: order covers and finite smooth-ray reduction

Status: research note; elementary derivations and finite computation checked below;
**not Lean-certified, not a solution, not a submission**. Claim/ownership: isolated
research branch research/936-order-cover-20261210, 2026-12-10. This extends the reported
weak-abc and non-Wieferich bridges without editing the compiling proofs or upstream
statement files. No priority/novelty claim.

## Scan / exact specification

Base revision: cd933d82d7f8a05f154689ade02e2e52333f6cce.
Source: https://www.erdosproblems.com/936
Pinned file: FormalConjectures/ErdosProblems/936.lean (blob
4fa77e5bb95a7d3fff31dbd86b3e6bec2030e65f).
Target: Erdos936.erdos_936.variants.two_pow_sub_one:
EventuallyNotPowerful (2 ^ · - 1). The other three exact variants use
two_pow_add_one, factorial_add_one, factorial_sub_one. EventuallyNotPowerful
is Filter.atTop.Eventually of negated Nat.Powerful. Exponents below 2 need
not satisfy the auxiliary lemmas; finiteness is unchanged.

Prior art: https://arxiv.org/abs/1611.01192 (Cushing–Pascoe, factorials);
https://arxiv.org/abs/2005.07321 (CrowdMath, powers);
https://arxiv.org/abs/2612.09531 (Bachmann's recent claimed infinitude of
non-Wieferich primes; not audited or assumed here).
The online problem report at
https://www.erdosproblemaday.com/report/936 discusses the valuation obstruction.
The precise extent of overlap with existing literature is not established.
The user's reported Lean bridges are compiling; their declarations and build
results have not been inspected.

## Define / attack: an exact order cover

For odd prime p let d(p) = ord_p(2), and call p simple if
p^2 does not divide 2^(p-1)-1 (non-Wieferich). For n >= 1 define

    W(n) = {p odd prime : p simple, d(p) divides n, p does not divide n}.

For p dividing 2^n-1, d=d(p) divides n and divides p-1, so p does
not divide d. Odd-prime LTE gives

    v_p(2^n-1) = v_p(2^d-1) + v_p(n).
    v_p(2^(p-1)-1) = v_p(2^d-1).

Thus v_p(2^n-1)=1 iff p is in W(n). Consequently the exact target is
eventual nonemptiness of W(n). This is an equivalent arithmetic covering
formulation, not a proof of coverage.

For a prime q, if 2^q-1 is non-powerful, choose a valuation-one
prime p. Then d(p)=q (order 1 is impossible), p is simple and p>q.
For ANY n whose largest prime divisor is q, d(p) divides n and p
does not divide n. Thus W(n) is nonempty.

**Largest-prime lifting lemma.** If q is prime and 2^q-1 is non-powerful,
then 2^n-1 is non-powerful for every n>=2 with largest prime divisor q.
In particular, non-powerfulness for every prime exponent would imply
non-powerfulness for EVERY exponent n>=2. This stronger target is not
known here. Eventual non-powerfulness for prime exponents alone does not
justify eventual non-powerfulness for arbitrary exponents.

The downstream infinitude bridge follows immediately: infinitely many
prime q with W(q) nonempty yield distinct simple primes of orders q.
Unrestricted infinitude of simple primes does not guarantee those orders.

## Concentrate: an exact finite family of ray obligations

Suppose a prime-tail premise P(Q): all prime q>Q have non-powerful
2^q-1. Put S={primes <=Q}. Every bad exponent n>=2 is then S-smooth
by largest-prime lifting; moreover its largest prime must be among the
exceptional prime exponents.

For a nonempty subset R of S, let r_R be the product of its primes.
Define the fixed-support ray R,q,a by

    n(R,q,a) = r_R * q^a, for q in R and a>=0.

If n|m and both have exactly the same prime support R, then W(n)
is contained in W(m): each witness order still divides m and each
witness p remains outside R. This is support-preserving divisibility
monotonicity, not unrestricted monotonicity.

**Finite smooth-ray theorem.** For any fixed finite S, there are only
finitely many S-smooth n>=2 with 2^n-1 powerful iff for every nonempty
R subset S and every q in R, there exists a>=0 with
W(r_R*q^a) nonempty.

Proof (=>): each ray consists of unbounded distinct S-smooth integers,
so eventually it has a witness.
Proof (<=): choose a_{R,q} and a witness for each ray. For an n with
support R, if v_q(n)>=1+a_{R,q}, then r_R*q^a divides n with identical
support, so W(n) is nonempty. A bad n must therefore satisfy
v_q(n)<=a_{R,q} for ALL q in R. Only finitely many such n exist.
If an a is zero, that support has no bad n. Take the finite union over R.

Hence P(Q) plus the finite ray obligations implies the original minus
variant. Conversely the original variant implies P(Q) for some Q and
all the ray obligations. Supports whose maximal prime has a certified
prime-exponent witness may be omitted. This is a logically correct
reduction with residual open premises, not a solved statement.

A cheaper sufficient (not claimed necessary) ray condition: for each
q in S find an a>=1 and a simple p outside S with d(p)|q^a. Then for
any S-smooth n with v_q(n)>=a the witness persists; bad exponents
are bounded coordinatewise. Searching these escape certificates avoids
enumerating every support. Failure to find a certificate at a finite
search depth does not refute the premise.

## Quantitative shared bridge for all four variants

Define U(N)=product of primes p with v_p(N)=1 for N>=1
(empty product 1), and D(N)=rad(N)^2/N. Primewise,
rad(N)^2 <= N*U(N), hence U(N)>=D(N). Powerful iff U(N)=1.
D(N)>1 suffices but is not necessary for non-powerfulness.

Assume the uniform weak abc inequality c<=C rad(abc)^alpha, C>0,
1<alpha<2, for all coprime positive a+b=c. Set A=2^n or n!,
N=A+1 or A-1, with A>=2. Apply abc to 1+A=N or 1+N=A.
The larger term is >=A, rad(abc)=rad(A)rad(N), and N<=2A.
Therefore

    U(N) >= D(N) >= A^(2/alpha-1)/(2*C^(2/alpha)*rad(A)^2).

For A=2^n the denominator's radical factor is 4, giving exponential
growth. For A=n!, rad(n!) <= 16^n: for integer m>=1 all primes in
(m,2m] divide binom(2m,m)<=4^m; summing dyadic intervals up to
the least power of 2 >=n gives the bound. Meanwhile n! >=
(n/2)^floor(n/2) for n>=2. Hence the surplus tends to infinity
for every fixed alpha<2. This proves all four variants conditionally
and a quantitative lower bound on the product of simple prime factors.
No abc or newly announced proof is discharged. At alpha=2 the
argument loses its growing power of A; this is a threshold for this
argument, not a demonstrated necessity for the conjecture.

## Computational evidence (reproducible)

Ran Python with SymPy 1.14.0, exact integers, no network. Prime
exponents q<=61 each have a valuation-one witness p. All numbers in
this check are <2^64; SymPy primality testing is deterministic in
that range. Table from the executed check:

| q | p |
|---:|---:|
| 2 | 3 |
| 3 | 7 |
| 5 | 31 |
| 7 | 127 |
| 11 | 23 |
| 13 | 8191 |
| 17 | 131071 |
| 19 | 524287 |
| 23 | 47 |
| 29 | 233 |
| 31 | 2147483647 |
| 37 | 223 |
| 41 | 13367 |
| 43 | 431 |
| 47 | 2351 |
| 53 | 6361 |
| 59 | 179951 |
| 61 | 2305843009213693951 |

The largest-prime lemma therefore extends these finite checks to
every 61-smooth n>=2, contingent on formalizing the lemma and
certificate primality/modular checks. This is an unbounded family,
not merely a bound n<=61. Not kernel-certified.

Executed verification (re-run with python and sympy==1.14.0):

~~~python
import sympy as s
assert s.__version__ == "1.14.0"
for q in list(s.primerange(2,62)):
    N=(1<<q)-1
    fs=s.factorint(N)
    p=min(p for p,e in fs.items() if e==1)
    assert N%p==0 and N%(p*p)!=0 and s.isprime(p) and p>q
    print(q,p)
F={n:s.factorint((1<<n)-1) for n in range(1,65)}
S={n:set(s.factorint(n)) for n in F}
count=0; pairs=0
for n,fs in F.items():
    for p,e in fs.items():
        d=int(s.n_order(2,p)); nw=pow(2,p-1,p*p)!=1
        assert (e==1)==(nw and n%p!=0) and n%d==0
        count+=1
    for m,gs in F.items():
        if m%n==0 and S[m]==S[n] and any(e==1 for e in fs.values()):
            assert any(e==1 for e in gs.values());pairs+=1
print("factor occurrences",count,"monotonicity pairs",pairs)
~~~

Observed: 18 prime-exponent witnesses, 248 factor occurrences checked,
107 support-preserving divisibility pairs checked; no failed assertion.
This is numerical corroboration, not proof of the general lemmas.
No Lean/lake executable was available in the working runtime.

## Certify / reduce: precise next gap ledger

Proposed interfaces (mathematical specs, not claimed Lean syntax):
1. For odd prime p, n>=1, valuation one of 2^n-1 iff
   p is non-Wieferich, ord_p(2)|n, and p does not divide n.
   Dependencies: existing multiplicative order for ZMod p, order
   divisibility, padic valuation/LTE, positive natural subtraction.
2. Non-powerful prime exponent q implies any n>=2 with
   greatest prime divisor q is non-powerful. Depends on 1, order q,
   p>q, characterization of Nat.Powerful.
3. Support-preserving divisibility monotonicity of witness sets.
   Depends on 1 and divisibility transitivity.
4. Finite smooth-ray reduction, using finite support and bounded
   valuations; compose with 2 and 3 to recover the exact atTop target.
5. U(N) bound and weak-abc bridge for all four statements; use
   real exponent inequalities and factorial lower/primorial upper bounds.
   Coordinate with the already compiling bridge rather than duplicate it.

Priority frontier: **P(Q), the prime-exponent tail**, since it
concentrates the global problem into a finite number of ray escapes.
Independent secondary attack: find exact finite escape certificates
for any threshold supplied by P(Q). Do not replace P(Q) with bare
non-Wieferich infinitude or assume the new preprint resolves it.
The stronger prime-order assertion requires order exactly q for
every sufficiently large prime q.

No Mathlib API #check, Lean build, #print axioms, or independent
kernel replay performed. Acceptance gate: confirm actual local API,
prove 1–4 without admissions, build with --wfail using pinned
toolchain, audit transitive axioms, replay independently, and only
then label a reduction certified. Keep original statements open.
No upstream PR or Palomar submission intended.
