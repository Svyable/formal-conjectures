# Nonassociative composition gates and inverse-slice threshold

2026-11-28. Written ZFC proof candidates, not independently reviewed, Lean-verified, or established novel. This note extends PCF_EQUALITY_GATE.md, EXACT_TWO_ENDED_MATRIX_CRITERION.md and JOINT_PREFIX_CONE_OBSTRUCTION.md. Corrected Erdős 1218 and its unconditional strengthening remain open.

Let k be singular strong limit, t=cf(k), L=k⁺. A pair label map d:[L]^2→D assigns labels a=d(x,y), b=d(y,z), e=d(x,z) to an increasing triple x<y<z. The two-ended gate uses a pair graph g on D with no nonzero monochromatic triangle, extended by g(a,a)=0: tag L with g(a,e) if positive, otherwise tag R with g(e,b) if positive, otherwise zero. We study additional tests of the full ordered triple (a,b,e). Any number of countably many separately safe tests can be combined by first-applicable priority using disjoint nonzero tags. A quadruple monochromatic in a tag must pass that tag on all four triples, independently of the other tests.

## 1. Exact composition safety criterion

Let F:D×D ⇀ D be a partial binary operation. Give a triple its own nonzero tag if e=F(a,b) (defined). This gate is universally quadruple-safe (for arbitrary pair label maps) if and only if there are no p,q,r with all four operations below defined and

F(p,F(q,r)) = F(F(p,q),r).

Proof: on four increasing vertices w<x<y<z put p=d(w,x), q=d(x,y), r=d(y,z), s=d(w,y), t'=d(x,z), u=d(w,z). The four triples have label patterns (p,q,s), (p,t',u), (s,r,u), (q,r,t'). The gate on all four is exactly s=F(p,q), t'=F(q,r), u=F(p,t')=F(s,r). Conversely any such equation realizes a monochromatic quadruple by assigning these six edge labels; repeated labels allowed. QED.

An explicit new family: identify D with the positive cone of a linearly ordered torsion-free abelian group of cardinality |D| (for infinite D use the finite-support direct sum of |D| copies of Z ordered lexicographically by largest support index). Define F(a,b)=a+2b. The two nested values differ by 2r≠0, so the gate is universally safe. It can detect all-distinct patterns with both endpoint g-tests zero, e.g. labels 1,2,5 inside a copy of the positive integers, if those two endpoint edges are zero. This is a genuine extension of the available algebraic tests, not a proof of large-set detection. The ordinary equality gate a=b≠e is not this operation, but is also covered by the sparse-slice theorem below.

## 2. Sparse inverse-slice absorption theorem

Let D=t carry its ordinal order; suppose g:[t]^2→omega excludes nonzero monochromatic triangles and t-sized zero sets. Call Q(a,b,e) a gate relation. Suppose a family (Q_n:n<omega) satisfies:

(i) Q_n(a,b,b) is false whenever g(a,b)=0 (including a=b);
(ii) for every a,e<t the set {b<t: there exists n with Q_n(a,b,e)} has cardinality <t.

**Theorem (ZFC).** If g admits a bad separated zero-transversal system as in EXACT_TWO_ENDED_MATRIX_CRITERION.md, it admits one whose associated local-injection rank labeling has a k-sized set on which the two-ended gate AND all Q_n vanish. Thus, provided each Q_n is universally quadruple-safe, augmenting the lift with these tags does not change the exact criterion for uniform success over local-injection labelings or uniformly locally small rank labelings. No square or cardinal-arithmetic hypothesis beyond the ambient singular strong-limit assumption is needed.

Proof. Start with nonempty bounded g-zero domains S_i (i<t), strictly separated in ordinal order, with g-zero transversals of every proper initial segment. For a selected domain S put

B(S) = union_{a,e in S} {b<t : exists n Q_n(a,b,e)}.

Each S has size <t; by regularity of t, B(S) has size <t, hence is bounded in t. Recursively choose t rows from the original system, each above the supremum of all B(S) from previous chosen rows as well as all earlier rows. At each stage fewer than t bounded sets are involved. The thinned row family retains the initial-transversal property: any proper initial segment of selected rows is contained in a bounded proper initial segment of the original system; restrict one of its zero transversals.

Choose a transversal through the first j+1 selected rows for each j<t. Use its row-i entry as u_ij for i<j and row-j entry as v_j. Partition k into successive blocks of cardinality k_(min S_i), for an increasing cofinal cardinal sequence k_i as in the exact matrix criterion (choose k_0≥t and k_i>sup_{h<i}k_h so each rank shell has size k_i). On pairs inside block i use v_i, on cross pairs i<j use u_ij. All row and column domains are g-zero; hence the two-ended gate vanishes. For a triple with its first two vertices in the same block, b=e, and g(a,b)=0 since both belong to the same row. Condition (i) excludes all Q_n. This includes triples entirely within one block. Otherwise the first vertex is in an earlier block i than the middle vertex's block j. Both a,e belong to S_i, while b belongs to S_j, whether or not the last two vertices share a block. By thinning b∉B(S_i). Condition (ii) excludes every Q_n. Thus all augmented gates vanish on k.

The rank pattern is realized by local injections e_z:z→k as before: for z in block j, every predecessor block i≤j uses its own designated rank shell of cardinality at least the size of that block, and shells for distinct rows are disjoint. Extend arbitrary injections at z≥k. The reverse implication for uniform success is immediate: the augmented lift contains the original endpoint tests, so if the original lift has no zero k-set neither does the augmented lift. This conclusion concerns uniform success over ALL labels, not existence of a specially coordinated labeling. QED.

Applications:
- Any countable family of affine gates e=a+c_n b on positive cones with integer c_n≥2, allowing arbitrary bijections of the label universe with these cones. Each gate is safe by the composition criterion; inverse slices are singleton or empty, and e≠b. 
- More generally any countable family of partial composition operations with all inverse fibers in the second variable of size <t and with the specified diagonal restriction is absorbed. They need not be affine or injective.
- The middle equality gate a=b≠e is absorbed, as are arbitrary functional middle gates b=F_n(a), e≠b, provided their own safety is established.
- If the auxiliary graph is prefix-local as in PREFIX_CONE_TRANSVERSAL_OBSTRUCTION.md, it has a bad separated system, so these added rules cannot make it uniformly successful.

A necessary requirement on an augmented uniform solution for a fixed g already admitting bad systems is therefore to violate the diagonal restriction on some g-zero pairs, or to use genuinely dense inverse slices of size t. This is not sufficient: dense slices can be harmless and diagonal violations may be unsafe.

## 3. Exact open-path gate classification

There is a second explicit class of safe gates with potentially large inverse slices. Let R⊆D×D be irreflexive, |D|≥3. Define Q(a,b,e) iff R(a,b) and a≠e.

**Theorem (ZFC).** Q is universally quadruple-safe iff every vertex p with at least two distinct R-successors has only sinks as successors (a sink has no R-successor).

Proof: if a quadruple is monochromatic in Q, its four patterns require R(p,q), R(p,t'), R(s,r), R(q,r), with q≠t' from the last triple's a≠e. Thus p has two distinct successors and q is not a sink. Conversely if p has distinct successors q,t' and q has a successor r, take s=q, choose u distinct from p and q (possible since R irreflexive gives p≠q and |D|≥3), and use the six labels p,q,r,s,t',u. Each pattern passes Q. QED.

This includes arbitrary functions with irreflexive graph, and arbitrary directed cuts from sources to disjoint sinks. In particular dense slices are possible, so the preceding absorption theorem cannot be extended merely by declaring all safe gates sparse.

**Chromatic bound.** For countably many safe irreflexive open-path gates R_n, the undirected graph consisting of all their directed edges in either orientation has chromatic number at most 2^aleph_0. Partition D by the countable vector of sink/non-sink status in every R_n, at most 2^aleph_0 classes. Within a class, a sink coordinate has no outgoing edges; for a non-sink coordinate, each vertex has at most one successor in that class by the classification. The union restricted to a class therefore has countable outdegree (use the given directed orientations). It is properly colorable with aleph_1 colors: build a continuous increasing chain of subsets closed under outgoing neighbors by adjoining the next unprocessed point in a fixed well-order and its countable closure. Each new layer is countable, and no edge goes from an earlier layer to a later one. Order vertices by layers and then by any order of each countable layer. Every vertex has at most countably many earlier neighbors (its outgoing neighbors in earlier layers and the earlier vertices of its own layer). Greedy coloring with aleph_1 colors works. Combining with the status vector gives at most 2^aleph_0 colors. No assumption about cardinal arithmetic.

Consequently if t>2^aleph_0 is regular, there is a t-sized label subset on which every R_n is absent. If g is hereditarily hostile, meaning its restriction to every t-sized label subset admits a bad separated zero-transversal system (all prefix-local graphs in the previous notes have this property), restrict to that subset, then apply sparse-slice absorption if desired. The augmented lift still has a k-sized zero set for some local-injection labeling. This argument does not assert that every g admitting a bad system is hereditarily hostile.

## 4. Verification and frontier

Executed check_composition_gates.py using local Python: 4,160 loop-free directed relations on three or four labels (344 safe), exhaustive agreement with the open-path classification; 117,649 six-edge assignments for the affine gate on seven labels, no monochromatic quadruple; finite sparse-slice thinning selected 16 of 30 rows and passed 3,240 cross-slice checks. The finite tests verify algebraic and thinning mechanisms, not the infinite-cardinal arguments. No Lean verification or independent review.

The new constructive candidate space is the class of universally nonassociative partial multivariate rules that can test all-distinct pair labels missed by endpoint comparisons. But a successful uniform construction over a hostile auxiliary graph must escape the sparse inverse-slice theorem; adding ordinary algebraic operations, or the above open-path gates to hereditary hostile graphs, is insufficient. Next target: a genuinely nonlocal dense gate or a special labeling whose actual matrices exclude the separated systems, rather than another sparse operation. We have not proved that either exists.

The corrected source problem assumes GCH (https://erdosproblems.ai/wiki/problems/set_theory/E1218); the stronger unconditional target in this branch still entails the auxiliary pair relation at aleph_(omega+1) in the strong-limit case. Garti–Hayut–Shelah, On a problem of Erdős and Hajnal, arXiv:2502.16625 (https://arxiv.org/abs/2502.16625), provides consistency results, not a general ZFC solution. Upstream PR #8492 and Postprint v0.2 unchanged.
