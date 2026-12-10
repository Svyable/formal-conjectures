# Two disjoint intervals with square product: exact bounded search

2026-12-09. Sven Hardy Benson (Svyable), with AI assistance. Status: externally checked finite computation, not Lean-certified, no bounty or priority claim.

## Scan and spec

Source: https://www.erdosproblems.com/930 and FormalConjectures/ErdosProblems/930.lean (base cd933d82d7f8a05f154689ade02e2e52333f6cce, statement blob 4c374f2ba337099334aa9f38fe7f22548ba5a5ba). Full target requires a uniform length threshold for every fixed positive r, excluding every perfect-power exponent. This experiment treats r=2 and exponent 2 only. Existing branch research/cook-930-valuation-20261209 proposes a parity search; research/930-82-reductions already records a length-four witness. This work executes the bounded search, not an exclusive claim to the target.

For N and k, decide whether there exist 1 <= a <= b < c <= d <= N with both lengths >= k and square product. For each prime p <= N, encode the parity of its valuation as one bit. Let F(t) be the parity vector of t!. The signature of [a,b] is F(b) XOR F(a-1). Two interval products have square product iff their signatures agree.

## Attack and correctness

Enumerate intervals by increasing right endpoint, retaining only the first (earliest-ending) interval for each signature. For any candidate later interval [a,b], if an earlier same-signature interval ends before a, the earliest retained one does too. Conversely a retained match with end < a is a genuine disjoint pair. Thus one interval per signature is sufficient; the test is exact, with no probabilistic hashes used for equality. The threshold predicate is monotone in k, allowing binary search for the largest feasible k. Runtime and memory are quadratic in N in the worst case, ignoring bit-vector width.

## Reproduction and observed output

Run from repository root:

    python3 research/erdos930/two-interval-search/verify.py 100 300 1000 2000

Observed in local Python execution before commit:

    brute cross-check: all N=2..20 and k=1..floor(N/2) passed
    minimum endpoint for min length >=4: 66; witness=(8,14,63,66); square root=17297280
    N=100 max_min_length=4 witness=(8, 14, 63, 66) no_match_at=5
    N=300 max_min_length=4 witness=(8, 14, 63, 66) no_match_at=5
    N=1000 max_min_length=4 witness=(8, 14, 63, 66) no_match_at=5
    N=2000 max_min_length=4 witness=(8, 14, 63, 66) no_match_at=5

The witness product is 17297280 squared. The minimum-endpoint assertion is for minimum length at least four, not exactly four in both intervals. The independent brute force uses direct integer multiplication and integer square roots, not parity signatures. The main search does not enumerate odd prime exponents and is not a proof of any unbounded threshold.

## Concentrate and next gap

For the square subproblem, the exact unresolved lemma is a uniform upper bound on min(b-a+1,d-c+1) over disjoint pairs with F(b) XOR F(a-1) = F(d) XOR F(c-1), or an unbounded family disproving such a bound. General exponents require valuation residues modulo prime q and a threshold uniform in q. Finite searches cannot establish either unbounded result. The earliest-end algorithm reduces disjoint pair search to a single pass over interval signatures; future extensions should exploit primes occurring once in the union and investigate structural families rather than merely increase N.

## Certification

The statement file is unchanged. No Lean executable was available; no kernel check, external submission, or payout is claimed. Prior-art review remains incomplete (including Yildiz and Gurel, DOI 10.1007/s00574-019-00158-9). Keep this branch separate from the upstream statement mirror.
