# Squarefree extension pressure (Erdős #1103/#1109)

**Written proof of a separate subproblem.** Given a finite nonempty set A of positive integers whose pair sums (including diagonal sums) are squarefree, how sparse can the set of legal one-point extensions be? There is an exact answer for the **minimum over seeds of a given cardinality**, even though Erdős #1103's infinite growth question is open.

For k≥1 let δ(A) be the natural density of integers x>max A such that A∪{x} again has squarefree sums. Put r_p(A)=|A mod p²|. Then

    δ(A) = (1/4) ∏_(p odd prime) [1−(1+r_p(A))/p²],

and the minimum over all admissible seeds A of size k is

    δ_k = (1/4) ∏_(p odd prime) [1−(1+min(k,(p²−1)/2))/p²].

In fact, −log δ_k ∼ 4 log(1+√2) √k/log k as k→∞. One infinite sequence attains the minimum at **every** prefix size k. The density calculation alone does not give a uniform threshold for counting extensions or resolve #1103. A [separate quantitative argument](QUANTITATIVE-SATURATION.md) now constructs a prefixwise minimizer with growth exp(O(√n)) and shows how to repair arbitrary seeds.

## Local counts and passage to actual integers

Because 2a is squarefree, every a is odd and squarefree. Since a+a′ must avoid 0 modulo 4, all elements of a nonempty A have the same residue 1 or 3 modulo 4, and x must match it. For each odd prime p, the residues occupied by A modulo p² avoid 0 and contain at most one from each pair {r,−r}. The forbidden residues for x are 0 (from 2x) and −a for each a in A (from x+a); there are exactly 1+r_p(A). Thus r_p(A)≤min(k,(p²−1)/2), proving the indicated product lower bound once the density formula is established.

For primes up to Y, the Chinese remainder theorem gives exactly the finite product as a periodic density. For larger odd primes, each equation x+a≡0 mod p², with a∈A∪{0}, has at most X/p²+1 solutions up to X. Only p≤√(X+max A) can matter. The discrepancy divided by X is therefore at most (k+1)Σ_(p>Y)p⁻²+o(1) at fixed A and Y. Take X→∞ then Y→∞. This also proves the conditional formula when x is prescribed modulo a fixed product of prime squares, provided the prescribed classes do not violate the corresponding local tests: impose those classes exactly in the finite CRT calculation; the same absolute tail estimate applies.

## Why the product is a minimum

In fact every minimizing seed extends to another one, and therefore minimizers can be nested. Start with A={1}, which minimizes every odd-prime factor for k=1. Suppose a minimizing seed A has size k. It must attain every local maximum for r_p(A): a strict loss at even one prime raises that factor strictly while no other factor can fall below its positive target.

For odd primes with p²≤2k+1, the projection is already saturated. Prescribe x to be in any one occupied class there; this is legal and retains the local maximum for k+1. Prescribe the seed's class modulo 4 as well. For every other odd prime forbid 0 and both ±a modulo p² for each a∈A. Excluding −a preserves squarefree sums; excluding +a ensures x is a new residue. There are at most 2k+1 excluded classes and p²>2k+1, so no prime is obstructed. The conditional CRT-and-tail proof applies to the positive integer translates x, x+a and x−a for x>max A. Beyond a truncation Z, their total discarded density is O(k∑_(p>Z)p⁻²)+o(1), and the conditional Euler product is positive. Hence infinitely many integers make legal extensions satisfying these additional conditions. At each unsaturated prime the new projection size is k+1, exactly its new maximum. All local factors are therefore minimized again, so induction yields an infinite sequence with every prefix minimizing.

For a small exact witness, k=4 is attained by A={1,29,57,85}: all entries are 1 modulo 4, fill classes 1,2,3,4 modulo 9, and have differences 28,56,84, none divisible by an odd prime square. The distinct pair sums including diagonals are 2,30,58,86,114,142,170, all squarefree.

The two-sided logarithmic order follows by splitting at √(2k+2). Up to that cutoff every factor is (p²−1)/(2p²), so the contribution has order π(√(2k+2)). Above the cutoff the sum of negative logs is O(k Σ_(p>√(2k+2))p⁻²)=O(√k/log(k+2)) by partial summation and the prime-counting upper bound.

## Leading constant

Let x=√(2k). The primes p≤x contribute π(x) log 2+O(1), since the extra logarithms of 1−p⁻² are summable. Moving the threshold from √(2k+2) to x costs O(1). Above x, replacing k+1 by k changes the sum by O(1): the logarithm has bounded derivative on the corresponding interval and Σ_p p⁻² converges. Thus the prime number theorem gives, after division by x/log x, the limiting coefficient

    log 2 + ∫_1^∞ −log(1−1/(2t²)) dt.

Indeed on each fixed [1,T], the counting measures of p/x divided by x/log x converge on intervals to Lebesgue measure by the prime number theorem; finite step approximations suffice. The tail t>T is O(1/T) uniformly for large x, by −log(1−1/(2t²))≪t⁻² and the prime-counting upper bound. If b=1/√2, integration by parts evaluates the displayed coefficient as b log((1+b)/(1−b))=√2 log(1+√2). Finally x/log x∼2√(2k)/log k.

## Reusable move and scope

Working name: **finite-prime saturation**. Start with an Euler product of local constraints. Realize the finitely many small-prime extremizers by prescribing residues. Enforce every large-prime extremizer by forbidding collisions as well as the original conflicts, whenever the enlarged excluded set is still smaller than the modulus. Here the conditional positive-density lemma turns this simultaneous prescription into a genuine minimizing seed. This does not give a uniform bound on the size of those seeds or on the first legal extension; that is why it does not give a growth resolution.

Known background: [van Doorn and Tao, §1.3](https://arxiv.org/html/2512.01087v2#S1.SS3) uses opposite-residue exclusion and studies growth; [the first version](https://arxiv.org/html/2512.01087v1#S1.SS3) includes the subexponential construction. [Formal Conjectures PR #8421](https://github.com/google-deepmind/formal-conjectures/pull/8421) already covers the main #1103 statements, so this supplement is distinct. No novelty or Lean verification claim is made. A narrow Lean target is the finite opposite-pair count; the density and sharpness are separate.

## Research-branch handoff

This fork-only directory does not add or edit the indexed problem statements. Keep it separate from upstream #8421. A short, independently checkable helper is the next Lean target: the image A mod p² avoids 0 and its intersection with its negation is empty for odd p, so 2·|A mod p²|≤p²−1. Use the same diagonal-inclusive squarefree-sum predicate as the [existing #1109 entry](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1109.lean). Before moving any compiled lemma into a project module, follow AGENTS.md and build the exact touched scope with warnings as errors. The infinite-product proof is research material, not a proposed long upstream proof or a Palomar registration.

Exact finite examples, including one chain whose first 14 prefixes all minimize:
```sh
node research/erdos-1103/check-minimizing-seeds.mjs
```
The replay tests actual squarefree sums and exact local saturation. For p²>2 max A, all positive entries are distinct modulo p² and the target local cardinality is |A|, so no primes beyond the finite cutoff need testing. The examples are sanity checks, not the proof of arbitrary k or the density formula.

Next analytic question: bound the first valid extension in terms of seed size and height, separating the true extension density from the interval length at which that density becomes informative. A density estimate with an unspecified seed-dependent threshold does not answer Erdős's growth question.

## Lean checkpoint

[`lean/LocalSaturation.lean`](lean/LocalSaturation.lean) proves the opposite-pair update, its application to squarefree-sum seeds, and the simultaneous update at any finite set of odd prime squares above a prescribed bound. Checked with warnings as errors on Lean v4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. All three declarations depend only on `propext`, `Classical.choice`, and `Quot.sound`. This does not formalize the interval sieve or the asymptotic bound.

Replay from the repository root after fetching the pinned Mathlib cache:

```sh
lake env lean -DwarningAsError=true research/erdos-1103/lean/LocalSaturation.lean
```

[`lean/IntervalCount.lean`](lean/IntervalCount.lean) adds the exact count in `[X,X+H)` of one residue class and its strict rounding bound, then the additive rounding bound for any finite set of classes. The three new declarations pass with warnings as errors and the same standard axioms. Run `lake env lean -DwarningAsError=true research/erdos-1103/lean/IntervalCount.lean`. The next step is to index the CRT classes by forbidden-residue tuples and wire these bounds into Bonferroni. The full sieve remains a written proof.
