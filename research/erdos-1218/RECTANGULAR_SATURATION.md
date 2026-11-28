# Rectangular saturation and rainbow ladders in arbitrary 1218 witnesses

2026-11-27. Written ZFC proof candidates, not independently reviewed, Lean-verified, or established historically novel. Extends LINK_DENSITY.md and FINITE_ARITY_FACE_COMPRESSION.md. No solution to corrected Erdős 1218 or its strengthened ZFC form. The conditional sharpness example uses the cited published/preprint stick theorem; the main necessary conditions are unconditional.

Let k be singular strong limit, t=cf(k)>omega, L=k⁺. A witness c:[L]^3→omega has no zero homogeneous set of size k and no nonzero monochromatic quadruple. A<B means every member of A precedes every member of B.

## 1. Regular pair-density lemma

Let g:[t]^2→omega be a negative pair witness (no zero set of size t and no nonzero monochromatic triangle). For n>0 put W_n={i<t: |{j>i:g(i,j)=n}|=t}. Infinitely many n have |W_n|=t.

Otherwise let F be the finite set of such n. Remove union_{n>0,n notin F} W_n, of size <t by regularity and t>omega. Every remaining vertex has <t later neighbors with colors outside F∪{0}, again by regularity. Recursively select t vertices from the remaining set avoiding all such forward neighbors of earlier selected vertices. At each stage fewer than t bounded-cardinality sets are excluded. On this t-sized set only F∪{0} occurs. Merge the finitely many nonzero colors and apply Erdős–Dushnik–Miller t→(t,omega)^2. A nonzero infinite homogeneous set for the merged coloring gives a nonzero monochromatic triangle in the original coloring by finite-color infinite Ramsey; a zero t-set also contradicts the witness property. QED.

## 2. Hereditary rectangular saturation

**Theorem (ZFC).** For every Y⊆L of size L, all but at most k terminals z∈Y admit H⊆Y∩z of order type k such that for every H'⊆H of size k, infinitely many n>0 have the following property for EVERY infinite nu<k: there are A<B⊆H', |A|=nu, |B|=k, with

- c(a,b,b')=n for a∈A, {b,b'}∈[B]^2;
- c(a,a',b)=0 for {a,a'}∈[A]^2, b∈B;
- c restricted to [A]^3 is zero;
- color n does not occur on [B]^3.

The same statements hold with B replaced by B∪{z}, whose order type is k+1. We use the same terminal z for every H' and every configuration. The sets and the infinite collection of colors can depend on H'.

Proof. The triple end-homogeneous extraction in NECESSARY_PAIR_RELATION.md provides H of order type k below each such terminal z, satisfying c(x,y,w)=c(x,y,z) whenever x<y<w in H. Define f(x,y)=c(x,y,z). On H, f excludes nonzero monochromatic triangles by adjoining z and excludes k-sized zero sets by end-homogeneity. Every H' of size k inherits these restrictions.

Apply the pair block-canonization lemma inside H' to f, obtaining successively ordered infinite blocks D_i (i<t) of increasing cardinalities cofinal in k, with constant internal colors and constant cross colors g(i,j). Internal colors must be zero (otherwise three vertices form a nonzero triangle). The cross coloring g is a negative pair witness at t: a nonzero triangle lifts to f, while a zero t-set of indices gives a zero union of cofinally increasing block sizes, of cardinal k.

Apply section 1 to g. For any n with |W_n|=t and any nu<k, choose i∈W_n sufficiently large that |D_i|≥nu. Let A⊆D_i have size nu. Let B be the union of D_j over J={j>i:g(i,j)=n}. Since |J|=t, J is unbounded and |B|=k. Each f-edge from A to B has color n; each internal f-edge of A is zero. No internal f-edge of B has color n, because any such edge would form a nonzero f-triangle with any fixed a∈A. End-homogeneity now gives all four asserted triple conditions. For triples containing z the same conclusions follow directly from the definition of f. QED.

**Corollary (restricted positive relation).** If a triple coloring on L excludes nonzero monochromatic quadruples and for all but finitely many n>0 there is some infinite nu_n<k such that no ordered star A<B of sizes nu_n,k has c(A×[B]^2) constantly n, then the coloring has a zero k-set. This is an actual positive partition theorem for the stated restricted class, not a proof of the unrestricted positive or negative relation. It requires no PCF scale, rank labels, subadditivity, or special form of c.

## 3. Rainbow ladder consequence

Under the same hypotheses as section 2, inside every H' of size k and for every sequence of prescribed infinite cardinals nu_m<k (m<omega), there exist successively ordered disjoint sets A_m of size nu_m and distinct nonzero colors n_m with

f([A_m]^2)= {0}, and f(A_m×A_l)={n_m} for m<l.

Indeed start with H' and repeatedly apply section 2's pair proof to a residual subset of size k. At stage m select a star A_m,B_m with |B_m|=k, then use B_m as the next residual set. The selected color n_m is absent from every f-edge of B_m; hence it cannot be selected again, and all later sets lie in B_m. Induction proves the ladder. For any finite length one may retain the final residual set B of size k, with all previously selected colors absent from its pair link. On the union of the A_m, the original triple color is zero when its first two vertices lie in the same block, and n_m when its first vertex is in A_m and its second in A_l for l>m.

This supplies a countable hierarchy of distinct-color complete rectangular patterns, not simply stars one at a time. It does NOT give a k-sized countable union of small blocks (t>omega), nor a k-sized intersection of all the residual sets. No step at a countable limit is claimed.

## 4. Sharpness at the extracted-link level (conditional example)

The small side cannot automatically be promoted from every nu<k to k using only the negative pair witness properties of the terminal link. For example, let t=mu⁺ where cf(mu)=omega and 2^mu=mu⁺. Garti–Hayut–Shelah, arXiv:2502.16625v2, Theorem 3.3, construct a pair witness g on t under stick (which follows from the stated local arithmetic), with each nonzero color n having <t earlier neighbors at every vertex (indeed bounded by a fixed budget mu_n<mu). Their construction uses backward set mappings and minimum positive color. The source is https://arxiv.org/html/2502.16625v2, Section 3.

Inflate g onto k by partitioning k into t successive blocks of sizes increasing cofinally to k. Give all internal pairs color zero and cross pairs the g-color of their indices. This f is a negative pair witness on k by the usual block inflation lemma. But f has no nonzero monochromatic rectangle A×B with A,B disjoint, both of cardinality k. Indeed each must meet t distinct blocks, since fewer than t blocks have total size <k. Both sets of occupied indices are unbounded. For a fixed nonzero n, choose more than mu_n distinct occupied indices from A below some later index j occupied by B. A monochromatic rectangle would make these indices earlier n-neighbors of j in g, contradicting its degree budget. (Alternatively use t regular to choose a bound on any fixed set of >mu_n indices.) This reasoning is independent of the ordering of A and B.

Transport f via any bijection onto an ordinal of cardinality k such as k·2+1. Define c_0(x,y,z)=f(x,y) for x<y<z. A nonzero monochromatic quadruple would give a nonzero f-triangle on its first three vertices; a zero k-set would, after discarding its possible maximum, be an f-zero set of size k. Neither is possible. Nevertheless there is no ordered star A<B of sizes k,k monochromatic in a nonzero color, since c_0(A×[B]^2)=n would force an f-rectangle between A and B minus its possible maximum.

This is a sharpness example on a domain of cardinality k, where the negative relation is already supplied by the pair witness. It does NOT extend the example to L=k⁺, does not solve 1218, and does not show that every witness on L avoids such stars. It clarifies the limit of deductions using the extracted pair link alone. A construction trying to prohibit all large stars is impossible; prohibiting both-full-size rectangles remains compatible with the local necessary conditions.

## 5. Evidence and next constructive target

The companion finite script check_rectangular_stars.py was actually executed using Python 3.13.5. It enumerated 729 ternary pair assignments on four indices, with 543 satisfying the nonzero triangle gate; inflated each into four three-vertex blocks; checked 1,690 nonempty pivot neighborhoods, 26,892 star triples, 18,036 reverse-zero triples, 8,286 residual-color-exclusion triples and 4,104 ladder triples. All passed. These tests check finite implications only, not the infinitary density lemma or any existence theorem.

The positive relation in section 2 rules out a broad class of rectangular-sparse detectors without assuming a template. The next construction must deliberately allow complete unbalanced rectangles in infinitely many colors, and coordinate their residual color exclusions across large sets. A natural direction is to enforce the needed stars using a vertex-dependent link graph, with the rectangular condition as a necessary regression test, while addressing detection of k-sized sets rather than only L-sized sets. Existing strong-coloring theorems at successors of singulars often target full successor-sized families, so they cannot automatically supply this. No construction satisfying the global detection requirement is claimed here.

References: corrected problem https://erdosproblems.ai/wiki/problems/set_theory/E1218 ; stepping-up https://www.erdosproblems.com/1167 ; pair problem https://www.erdosproblems.com/1168 ; Garti–Hayut–Shelah https://arxiv.org/html/2502.16625v2 (Theorem 3.3); Eisworth, A coloring theorem for successors of singular cardinals, https://arxiv.org/abs/1001.0194. Historical novelty of this exact theorem is not established. Upstream PR #8492 and Postprint v0.2 unchanged.
