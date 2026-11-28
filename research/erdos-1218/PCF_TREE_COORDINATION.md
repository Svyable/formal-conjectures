# PCF coordination of prefix-sensitive triangle-free graphs

2026-11-27. Written author proofs; no independent review, novelty determination, Lean verification, or claim of solving 1218. Upstream PR #8492 unchanged. This note investigates the strong-limit case, not the already handled non-strong-limit case.

Let k be singular strong limit, t=cf(k), X⊆2^k of size k⁺, and T the proper-prefix tree of X. Write m(x,y) for the first-difference meet and F(s,u)∈omega for s a strict prefix of u. The lifted triple color is zero iff F on the two distinct lexicographic adjacent meets is zero, otherwise it encodes the F color and orientation. The nonzero monochromatic chain-triangle gate is sufficient to exclude nonzero monochromatic quadruples.

## Theorem: persistent forward interaction is necessary

Assume the lifted coloring forbids nonzero monochromatic quadruples and zero homogeneous sets of size k. Then for all but at most k branches x, at cofinally many levels a<k there is a node s=x|a with unboundedly many nonzero forward neighbors on x:
sup{b>a:F(s,x|b)>0}=k.

### Proof

Suppose k⁺ branches have a tail on which each node has bounded forward nonzero neighbors. Thin to k⁺ branches with a common starting level gamma and a common prefix of length gamma; work on that restricted X. All nodes used below are at or above gamma.

The tree has at most k nodes because k is strong limit. Also k^{<t}=k: for every cardinal d<t, a function d→k has bounded range, and for every infinite m<k the functions into m number at most 2^max(m,d)<k. Summing over k bounds gives at most k functions; the empty-domain case is harmless. Thus at most k subsets A of size <t of pairs (s,b), s∈T and |s|<b<k, exist. Define R_A as the branches extending every s in A and satisfying F(s,x|a)=0 whenever a≥b and (s,b)∈A. For every t-node u write [u] for its cone in X. Remove all sets R_A∩[u] of size ≤k; only k branches in total can be removed. The remainder Y has size k⁺ and any nonempty intersection Y∩R_A∩[u] has size k⁺.

Fix p∈Y. Recursively for i<t choose splitting nodes s_i on p and two cutoffs b_i, b'_i. At stage i let A_i={(s_j,b_j):j<i}, where b_j is a cutoff for p. Choose d_i<k at least gamma, above every earlier splitting length and ≥ all earlier b_j; this is possible by cf(k)=t. Then p∈Y∩R_Ai∩[p|d_i]; choose q_i≠p in this intersection and put s_i=m(p,q_i). Thus |s_i|≥d_i. Let u_i=q_i|(|s_i|+1), the opposite child from p. Because q_i∈Y∩R_Ai∩[u_i], this intersection has size k⁺.

Every branch in that intersection has bounded nonzero forward neighbors of s_i by assumption. Thin to k⁺ branches with a common cutoff b'_i>|s_i|, and then to k⁺ branches Y_i sharing a prefix extending u_i of length ≥b'_i and ≥ every earlier b_j. This uses strong limit and the regularity of k⁺. Independently choose b_i>|s_i| bounding nonzero forward neighbors of s_i along p. These two cutoffs need not agree. Continue the recursion along p with A_{i+1}.

Choose infinite m_i<k cofinal in k. The classical Erdős–Rado bound (2^{2^{m_i}})⁺→(m_i⁺)^3_{m_i}, whose source cardinal is <k, supplies a homogeneous subset H_i⊆Y_i of size m_i, for the lifted triple coloring. Its color is zero since any nonzero homogeneous subset of size ≥4 is forbidden.

The families H_i are disjoint. For i<j, any cross-family meet between H_i and H_j is s_i. Any internal meet v of H_i has length ≥b'_i and ≥b_j for j<i, so F(s_i,v)=0 by the offshoot cutoff and F(s_j,v)=0 by R_Ai for j<i. For i<j, F(s_i,s_j)=0 by the cutoff b_i on p. The union H of the H_i has size k. Triples from one family are zero by construction; triples from two families test one internal meet and the earlier splitting node and are zero by these cutoffs; triples from three families test two trunk nodes and are zero. Contradiction. QED.

When cf(k)>omega, for almost every x there exists a fixed nonzero n_x such that cofinally many s on x have unbounded sets of forward neighbors of color n_x. Apply regular cofinality first to the countable union of bounded neighbor sets, then to the countable union of bounded sets of splitting levels. The particular color can depend on x; by thinning, the same color works for k⁺ branches. This recurrence is necessary in addition to hereditary chromatic number ≥t from BRANCH_CHROMATIC_OBSTRUCTION.md, not a sufficient condition and not an implication of high chromatic number alone.

## Test A: a context-dependent scale-coordinate shift system

Take a standard PCF scale (f_a:a<k⁺) in product_{i<t} k_i, with increasing regular k_i cofinal in k, eventually strictly increasing and cofinal in eventual strict dominance. Set D_i={f_a(i):a<k⁺}. The set of i where sup D_i<k_i is bounded: otherwise define g(i)=sup D_i on the unbounded bad set and zero elsewhere; g cannot be eventually strictly dominated by any f_a. Regularity gives |D_i|=k_i for all sufficiently large i.

The shift graph on increasing pairs from D_i has an edge between (a,b),(c,d) iff b=c or d=a. It is triangle-free: orient edges by endpoint concatenation, and a directed two-edge chain (a,b)→(b,c)→(c,d) cannot have the closing edge; the orientation is acyclic, so a triangle would contain such a directed chain. If a proper coloring uses u colors, let C_a be the set of colors on vertices (a,b) for b>a. For a<b, the color of (a,b) lies in C_a but not C_b because (a,b) is adjacent to every (b,c). Thus the C_a are distinct and |D_i|≤2^u.

Partition the k levels into successive bounded intervals I_i of cardinal k_i. On a good coordinate interval, reserve its initial level for a context bit; for every branch, label the remaining levels bijectively by increasing pairs from D_i, choosing one of two permutations according to the branch bit at the initial level. The label of a node is well-defined from the node itself, because it is above that bit. Choose permutations not both graph automorphisms, to give genuinely prefix-dependent behavior on the full cube. Put F(s,v)=1 if the levels are in the same good interval and their labels are shift-adjacent; put zero otherwise, including reserved levels. On every branch, each block is a copy of its shift graph with possible isolated vertices; the graph is triangle-free and every tail has chromatic number k (for any u<k choose a good later i with k_i>2^u by strong limit). Yet every node has bounded forward neighbors. The theorem proves that the lift cannot witness the target, even on any sparse X of size k⁺.

This uses the scale projections to supply coordinate labels, not deep oscillation properties of the scale. More generally any coordinate-local scheme in which an active coordinate eventually escapes every bounded set of coordinates along each branch, and positive edges require the same active coordinate at both nodes, fails by the same theorem. No implication for arbitrary PCF graph constructions is claimed.

## Test B: finite-coordinate union does not preserve triangle-freeness

At three distinct coordinates i0,i1,i2 of a scale, consider labels for three nodes A,B,C, each an increasing pair of values:

|coordinate|A|B|C|edges|
|---|---|---|---|---|
|i0|(0,1)|(1,2)|(3,4)|AB|
|i1|(3,4)|(0,1)|(1,2)|BC|
|i2|(0,1)|(3,4)|(1,2)|AC|

Each coordinate graph is triangle-free, but their union is K3. These values can be assigned by bounded modifications of six distinct scale functions at three coordinates with k_i≥5. Such modifications preserve the eventual ordering and cofinality of a scale. Consequently eventual domination alone cannot prove that existential union of same-color coordinate shift edges is triangle-free. If t>omega, any countable grouping of a tail of coordinates has a group with ≥3 coordinates; this is a counterexample to unconditional triangle-freeness of the corresponding raw union relation, not a counterexample to every possible priority or witness-selection rule.

Finite regression executed using Python: each row has exactly the indicated single edge, union K3, and every shift graph on increasing pairs from n=2..10 is triangle-free. Reproduce via check_pcf_coordinate_rules.py.

## Test C: eventual shift compatibility loses the coordinate information

If each node s has an increasing pair of scale indices a_s<b_s and its coordinate label at i is (f_{a_s}(i),f_{b_s}(i)), then the rule 'shift-adjacent at all sufficiently large coordinates' is equivalent to b_s=a_v or b_v=a_s. Indeed finitely many distinct scale functions are eventually strictly ordered, so all unequal indices have unequal values eventually. This rule preserves triangle-freeness but reduces to the ordinary shift graph on scale indices; it does not use Gamma oscillation. It has not been ruled out for arbitrary prefix-dependent index assignments.

## Next target

Construct a genuinely cross-coordinate relation using Gamma(ξ,η)=sup{i<t:f_η(i)≤f_ξ(i)}, together with prefix-dependent information, ensuring: (1) no nonzero monochromatic comparable chain triangle, (2) persistent forward interactions and hereditary chromatic ≥t on almost every branch, and (3) actual detection of every k-sized set of leaves. The first two are necessary tests, not a proof of the third. Avoid raw coordinate unions and retiring nodes after a bounded coordinate window.

## Sources

- Eisworth–Shelah, Successors of singular cardinals and coloring theorems I: https://arxiv.org/abs/math/9808138
- Eisworth, A coloring theorem for successors of singular cardinals: https://arxiv.org/abs/1001.0194
- Eisworth, A note on strong negative partition relations (Gamma comparison): https://www.impan.pl/shop/en/publication/transaction/download/product/89088
- Rinot, Transforming rectangles into squares: https://arxiv.org/abs/1103.2838
- Garti–Hayut–Shelah, On a problem of Erdős and Hajnal: https://arxiv.org/abs/2502.16625
- Classical shift graphs and type graphs: https://doi.org/10.1016/j.jctb.2016.10.004
- Corrected Erdős 1218: https://erdosproblems.ai/wiki/problems/set_theory/E1218

Novelty of the exact forward interaction theorem has not been established. No solution to 1218 or a new PCF scale theorem is claimed.
