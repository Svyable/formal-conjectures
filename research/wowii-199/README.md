# WOWII 199: clique-neighborhood obstruction

Source: [FormalConjectures/WrittenOnTheWallII/GraphConjecture199.lean](../../FormalConjectures/WrittenOnTheWallII/GraphConjecture199.lean). The conjecture asks whether a connected nontrivial graph G with T(G) - 2 <= kappa(G) has a Hamiltonian path. Here T is the maximum order of an induced tree. The connectivity-at-most-one case has already been studied in [upstream PR #8949](https://github.com/google-deepmind/formal-conjectures/pull/8949); [issue #8744](https://github.com/google-deepmind/formal-conjectures/issues/8744) reports exhaustive checks through order 11. This is a different, partial obstruction result; priority is not claimed.

## Proposition (written proof)

Suppose G satisfies the conjecture's hypothesis. If I is an independent set and its open neighborhood S = N(I) is a clique, then |I| <= |S| + 1. In particular every subset of the independent side of a split graph satisfies this necessary path condition.

Let c = |S|, m = |I|, d = kappa(G), and suppose m >= c+2. The graph is connected and nontrivial, so d >= 1 and c >= 1. Each vertex i of I has all its neighbors in S, and its neighborhood separates i from another vertex of I; hence s_i = |N(i)| >= d.

Write E for the number of incidences between I and S. Then E >= m*d. For each a in S, a with all its I-neighbors induces a star, so its column degree is at most d+1 (because T <= d+2). Therefore E <= c*(d+1). Together with m >= c+2 this gives 2d <= c.

For distinct a,b in S, a and b are adjacent. The induced subgraph on {a,b} and all i in I adjacent to exactly one of a,b is a tree (a double-star, possibly with no leaves on one or both sides). Its order is two plus the column symmetric-difference size, so that size is at most d.

Sum symmetric-difference sizes over unordered pairs of columns. Vertex i contributes exactly s_i*(c-s_i). Consequently

    d*(m*c-E) <= sum_i s_i*(c-s_i) <= d*c*(c-1)/2.

The lower bound follows from s_i >= d and c-s_i >= 0. Dividing by d > 0 and using E <= c*(d+1) gives

    2*m*c <= 2*E + c*(c-1) <= c*(c+2*d+1).

Cancel c > 0: 2*m <= c+2*d+1 <= 2*c+1, contradicting m >= c+2. QED.

In fact both inequalities m*d <= c*(d+1) and 2*m <= c+2*d+1 hold for any nonempty independent I with clique neighborhood, using minimum row degree d >= 1 and the corresponding induced-tree bound T <= d+2. In the graph application, kappa <= minimum degree supplies the row-degree bound.

## Scope and limitations

Every Hamiltonian path has |I| <= |N(I)|+1, since deleting the neighborhood leaves the independent vertices isolated and deleting c vertices from a path leaves at most c+1 components. The result shows the induced-tree hypothesis already enforces this condition when the neighborhood is a clique. This does NOT prove traceability, even for all split graphs. It does not address nonclique neighborhoods or all other path obstructions.

## Reproduction

Run `python3 check.py` (standard library only). Enumerates all multisets of m=c+2 nonempty row neighborhoods, for c=1,...,4. Permuting independent vertices does not change any bound. For each matrix, computes minimum row degree d, the largest star/double-star order lower bound, and verifies that it is at least d+3. Checks both double-count identities. Actual observed output:

```
c=1 m=3 multisets=1 min_gap=1
c=2 m=4 multisets=15 min_gap=1
c=3 m=5 multisets=462 min_gap=1
c=4 m=6 multisets=38760 min_gap=1
```

Total: 39,238 matrices modulo row permutations. This small enumeration tests the arithmetic argument; the written proof establishes the unbounded claim. No exhaustive claim for arbitrary graphs.

`IncidenceBound.lean` contains the candidate Lean arithmetic bridge (real and natural formulations). Run `lake env lean research/wowii-199/IncidenceBound.lean` in the fork's pinned environment and inspect both printed axiom lists. The graph-to-incidence double count is only written, not formalized here. No Lean/Lake executable or network Git access was available locally; the connected desktop was offline, so the bridge has not been elaborated. No benchmark statement or category changed. AI-assisted derivation, implementation, and checking.
