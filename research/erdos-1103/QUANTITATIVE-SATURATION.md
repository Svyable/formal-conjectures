# Quantitative saturation of squarefree-sum seeds

**Written proof.** Erdős [#1103](https://www.erdosproblems.com/1103) asks how fast an infinite squarefree-sum sequence must grow. Here we impose an additional local requirement and prove that it can be met at a quantitative rate. This is a research note on the fork, not an upstream submission or a resolution of #1103. The [local and finite-prime steps](lean/LocalSaturation.lean) are Lean-checked; the quantitative sieve remains a written proof.

Let A be a nonempty seed of k positive integers, with all sums in A+A squarefree, and write M=max A. For each odd prime p let R_p be its image modulo p², r_p=|R_p|, and h_p=(p²−1)/2. There is an absolute C and an integer x with

    M < x ≤ M + exp(C√k)(1+√M)

such that A∪{x} has squarefree sums and, **simultaneously for every odd prime**,

    r_p(A∪{x}) = min(r_p(A)+1,h_p).

Thus from A={1}, one obtains a sequence minimizing legal-extension density at every prefix and satisfying a_n ≤ exp(O(√n)). In fact any given admissible seed extends to a sequence that is eventually minimizing at every prefix and has the same growth order (with a constant allowed to depend on the initial seed). This does not give the hoped-for exponent √n/log n.

## Local test

At 2, take the seed's common class modulo 4; this preserves oddness and avoids 0 mod 4 for every new sum. For odd p, R_p contains no zero and no opposite pair. If r_p=h_p, impose x mod p² ∈ R_p; these are exactly the legal residues, and the projection remains saturated. Otherwise exclude {0}∪R_p∪(−R_p): this guarantees legal sums and a new residue. The excluded set then has cardinality 1+2r_p<p².

Set F=2k+1, z=ceil(√(2F)), w=4F. At odd p>z saturation is impossible for the seed; there are f_p≤F forbidden classes, and g_p=f_p/p²<1/2. Any violation at such a prime entails p² dividing x, x+a, or x−a, for some a∈A. For M<x≤M+H all these are positive and at most 2(M+H), so only finitely many tail primes can contribute.

## Sieve with a bounded number of forbidden classes

At each prime p≤z fix one allowable class. The Chinese remainder theorem gives a single class modulo W=∏_(p≤z) p². Put P={p prime:z<p≤w}, λ=Σ_(p∈P) g_p, Π=∏_(p∈P)(1−g_p), and Φ=Σ_(p∈P) f_p. Choose m the least odd integer ≥e²λ+3, and set R=Σ_(j=0)^(m+1) Φ^j/j!.

For a subset J of P, the count in the interval and CRT class that land in forbidden classes at every p∈J equals (H/W)∏_(p∈J) g_p with error at most ∏_(p∈J) f_p. Each assignment of residues is one class modulo W∏_(p∈J) p², and the interval count in such a class differs from its expected length by at most one. With a further fixed class at a prime l>w the same estimate holds with W replaced by Wl².

Let S count those passing all p∈P and belonging to the chosen class modulo W. The odd Bonferroni truncation gives

    S ≥ (H/W)(Π − e_(m+1)(g)) − R,

where e_j is the j-th elementary symmetric sum. For the candidates lost at primes l>w with Wl²≤H, use the even truncation m+1 on each of their forbidden residue classes. For Wl²>H, each such class has at most one hit. Together the loss is at most

    F (H/W)(Π+e_(m+2)(g)) Σ_(l>w) l^(-2)
      + F R √H + F √(2(M+H)).

For the product estimates, the independent-event Bonferroni inequalities bracket Π by adjacent truncations. Moreover Π≥exp(−2λ), since each g_p≤1/2, and e_j(g)≤λ^j/j!≤(eλ/j)^j. For j=m+1,m+2 this is at most Π/8. The tail satisfies FΣ_(l>w)l^(-2)≤1/4 by comparison to the sum over all integers. Writing D=W/Π, the legal count is therefore strictly larger than

    H/(2D) − 3 F R √H − (3/2) F √M.

For example H=ceil((24 F R D)²+12 F D √M) yields more than H/(4D) acceptable hits. The same conclusion holds with the start of the window replaced by any X≥M and M replaced by X in this bound.

Finally Chebyshev estimates give log W=O(z) and λ=O(F/(z log z)) (use π(y)=O(y/log y) and partial summation). Thus m=O(√k/log k) as k→∞, Φ=O(F²), log R=O(√k) and log(1/Π)≤2λ. Substitution gives H≤exp(C√k)(1+√M), after enlarging C for bounded k.

## Iteration and what remains

Starting from 1, the local update makes r_p at seed size n exactly min(n,h_p). By the [density calculation](README.md), every prefix is a minimizer. Taking square roots in the gap inequality shows √a_(n+1)−√a_n ≤ exp(C√n) since a_n≥1. Summation yields a_n≤exp(O(√n)).

For an arbitrary initial seed only finitely many primes begin with r_p<min(k,h_p): if p²>M, the seed residues are all distinct. At each exceptional prime the update adds a new residue at every step until h_p is reached. After at most max_p(h_p−r_p) additional steps over these finitely many exceptional primes (zero when none), every local projection is maximal, and all subsequent prefixes minimize the density. The same square-root recursion proves the rate from the initial M.

The switch between preserving a saturated local projection and forbidding both signs until saturation is the added ingredient. The proof does not remove the cost of choosing one CRT class at small primes or the absolute Bonferroni rounding loss. Improving the rate requires a sharper window sieve even under an additional prime-square congruence. The finite replay checks finite prefixes and transition cases, not the asymptotic argument.

References for scope: [van Doorn–Tao](https://arxiv.org/abs/2512.01087) study infinite growth, while [Konyagin (2004)](https://www.mathnet.ru/eng/im486) studies finite extremal size. Comparable growth-rate claims do not by themselves assert prefixwise minimum extension density. No priority claim is made.
