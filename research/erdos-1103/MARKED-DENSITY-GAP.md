# Marked-density gaps and a reserve-prime cleanup for squarefree seeds

**Written theorem.** Let \(\delta_k\) denote the minimum natural density of legal extensions among size-\(k\) squarefree-sum seeds. For every sufficiently large \(k\) there exists a density-minimizing seed \(A\) with \(M=\max A\) and
\[
M\le \exp(O(k/\log k)),\qquad
\min\{x-M:x>M,\ A\cup\{x\}\text{ has squarefree sums}\}
 \gg \frac{k^2}{(\log k)^2}\,\delta_k^{-1}.
\]
In particular a constant times the reciprocal density is **not** a uniform next-term bound, even for seeds that minimize density exactly. A more economical realization has \(M\le\exp(O(\sqrt k\log\log k))\) and a gap \(\exp((4\log(1+\sqrt2)-o(1))\sqrt k/\log k)\). These are finite-seed results, not lower bounds for the greedy sequence or a solution of Erdős #1103. They do not refute a bound with an additional positive power of \(M\).

## 1. The pinned finite sieve

At each odd prime use \(q=p^2\), \(r=\min(k,(q-1)/2)\). Construct a maximal-size local seed profile \(R_p\) by including the marked residue \(1\), then choosing \(r-1\) of the other \((q-3)/2\) opposite pairs uniformly and taking one random sign from each. Use independent choices across primes. Mark the endpoint \(M\equiv1\) at every imposed modulus, and \(M\equiv1\bmod4\). A candidate \(M+j\) passes locally iff \(1+j\) is neither zero nor a negative of a profile residue. Its survival is one when \(q\mid j\), zero when \(1+j\equiv0,-1\bmod q\), and
\[
c_p=1-(r-1)/(q-3)
\]
otherwise. At odd primes this avoids every square dividing a new sum, including the diagonal, through those primes. At \(2\), only \(j=4u\) can pass.

For a finite band \(P\) of imposed odd primes, let \(B(P)=\prod_{p\in P}\big[c_p+(1-c_p)/p^2\big]\). The expected number of survivors among \(j=4,8,\dots,4N\) is at most \(N B(P)\). Indeed, bound each local chance by \(c_p+(1-c_p)\mathbf 1_{p^2\mid u}\), expand over prime subsets, and use \(\lfloor N/\prod p^2\rfloor\le N/\prod p^2\). There is **no** additive rounding error: the divisor counts start at zero because the profile is marked at the endpoint. Consequently \(N=\lfloor(2B(P))^{-1}\rfloor\) already gives a joint choice that leaves zero survivors.

One can select the profiles deterministically by conditional expectation. At each prime weight every currently eligible offset by its exact remaining survival probability at the still-unfixed primes. For each nonmarked opposite pair, choose the sign whose negative excludes the heavier side, then take the \(r-1\) pairs with largest excluded weights. This maximizes the removed weight and cannot exceed the averaged survivor potential. All weights can be compared with a common integer denominator.

Write \(a_p=1-(1+r)/p^2\). This is the true local density of legal extensions of a size-\(r\) profile. Since \(c_p+(1-c_p)/p^2=a_p+O(p^{-2})\) and \(a_p\ge4/9\), the ratio \(B(P)/\prod_{p\in P}a_p\) is bounded by an absolute constant and bounded away from zero. The all-prime minimum is \(\delta_k=\frac14\prod_{p\text{ odd}}a_p\), as in the [density calculation](https://github.com/Svyable/eponym/blob/main/erdos/squarefree-extension-pressure.md). If \(P\) is all odd primes up to \(w\ge\sqrt{2k+1}\), the omitted logarithmic product contribution is \(O(k/(w\log w))\) by the prime-counting upper bound and partial summation. Taking \(w=\sqrt k\log\log k\) preserves the leading exponent of \(\delta_k^{-1}\), namely \(4\log(1+\sqrt2)\sqrt k/\log k\), and proves the economical version after realization below.

## 2. Reserve primes give a polynomial gain beyond reciprocal density

Take \(z=\lfloor k/\log k\rfloor\). Use the marked finite sieve only at odd primes up to \(\lfloor z/2\rfloor\), reserving the \(T\asymp k/\log^2 k\) primes in \((z/2,z]\). All reserved profiles have \(r=k\) for large \(k\). The omitted logarithmic product is \(O(1)\), so \(B(P)\asymp\delta_k\). Choose
\[
N=\left\lfloor (k-1)T/(16B(P))\right\rfloor.
\]
A first-stage choice leaves at most \((k-1)T/16\) survivors.

Every nonzero \(j\le4N\) can be divisible by the squares of at most \(D=\lfloor\log(4N)/(2\log(z/2))\rfloor\) reserve primes. Here \(\log(4N)=O(\sqrt k/\log k)\), so \(D=o(T)\). If at least \(T/2\) reserve primes remain, averaging shows that at least one of them has \(p^2\nmid j\) for at least half the current survivors. At that prime, classes \(1+j\equiv0,-1\) already fail. Group all other nondivisible survivors by the unordered opposite pairs of \(1+j\) modulo \(p^2\); none belongs to the marked pair. For each group we can eliminate the heavier side. With \(k-1\) available pairs, this kills at least the smaller of \(k-1\) and half the nondivisible group, counting the automatic failures too. Fill any unused slots arbitrarily, without opposite pairs. In total one reserve prime eliminates at least \(\min(k-1,S/4)\) from a current survivor population \(S\). To clear the whole population takes at most \(T/16+O(\log k)<T/2\) primes: remove at least \(k-1\) each time above \(4(k-1)\), then decrease by at least one quarter each time. Thus the reserve-prime availability condition is maintained throughout.

Any other prescribed profile can be filled arbitrarily with maximal size and marked residue \(1\). Since \(4N\gg k^2\delta_k^{-1}/\log^2 k\), the required gap is proved at the local level.

## 3. Realize a genuine density minimizer

All imposed moduli are odd primes at most the chosen ceiling \(z\) (or \(w\) in the economical version). Assign \(k\) CRT rows with last residue \(1\) at each imposed prime, using every mandated profile element at least once. This is possible also when \(r=k\): assign the marked residue only in the final row. Prescribe \(1\bmod4\) on each row. Use the row-by-row argument in [Quantitative saturation](QUANTITATIVE-SATURATION.md) as in [the three-modulus construction](THREE-MODULUS-BEAT-GAP.md): put the imposed moduli in the fixed CRT modulus and omit them from further sieve tests. The prescribed rows already satisfy squarefreeness at those primes. Every unprescribed prime exceeds \(\sqrt{2k+1}\), so require that each new residue avoid zero and both signs of all previous entries. The original interval-sieve proof applies with a fixed modulus multiplied by at most \(\exp(O(z))\), giving for every realization step \(a_{j+1}-a_j\le \exp(O(z+\sqrt j))(1+\sqrt{a_j})\). For the first row, the CRT progression has modulus \(W=\exp(O(z))\) and already avoids divisibility by each imposed square. A union bound for the unprescribed prime squares up to \(\sqrt H\) in \([1,H]\) leaves at least \(H/W-1-(H/W)\sum_{p>z}p^{-2}-\sqrt H\) squarefree choices in the progression. Take \(H\) a sufficiently large constant times \(W^2\). Sum the resulting square-root inequalities to get \(M\le\exp(O(z+\sqrt k))\). Replace \(z\) by \(w\) for the economical version.

There are exactly \(\min(k,(p^2-1)/2)\) projected residues at every prime: at prescribed primes by the rows, and outside by the distinct-residue requirement. Thus the global extension density is exactly \(\delta_k\); every locally excluded candidate is truly illegal.

## Replay and limits

Run `node research/erdos-1103/marked-density-gap.mjs`. The replay checks exact rational conditional expectations, profile legality, reserve-stage removal, and direct covering, including 740,093 candidate offsets at \(k=256\) in the reserve variant. Offsets not divisible by 4 are rejected separately. Some cleanup fixtures deliberately stop the initial sieve once its *actual* residue count is small enough, to exercise the reserve step. The code certifies finite profiles; PNT, asymptotics and the quantitative CRT realization are written arguments. See [van Doorn–Tao](https://arxiv.org/abs/2512.01087) for the distinct infinite growth problem. No historical priority or full resolution is asserted.
