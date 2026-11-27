# Branch-chromatic obstruction (ZFC)

2026-11-27. Written author proof; independent specialist review, novelty assessment, and Lean verification pending. No claim of resolution of Erdős 1218, 1167, or 1168. This is a necessary-condition theorem for a restricted family of constructions.

Let k be singular strong limit, t=cf(k), X⊆2^k with |X|=k⁺, and T the proper-prefix tree of X. Let F color comparable distinct nodes, with distinguished zero, and define a triple coloring on lex x<y<z by the value of F on the comparable distinct meets m(x,y), m(y,z), ordered by prefix inclusion; nonzero colors may additionally carry an orientation bit. Only the equivalence between zero of the triple and zero of F matters in this note. Let G_x be the graph on the proper prefixes of x, with an edge iff the comparable-pair F color is nonzero. A tail G_x[α,k) is induced by prefixes of length ≥α.

**Theorem.** If the lifted triple coloring has no zero homogeneous set of cardinal k, then all but at most k branches x∈X satisfy χ(G_x[α,k))≥t for every α<k.

There is no requirement that X be prefix-dense, that F depend only on node lengths, or that proper graph colorings on distinct branches agree. The theorem does not require the nonzero-quadruple gate; it is purely a necessary condition for zero avoidance.

## Proof

1. Small-label pair homogeneity: k⁺→(k)^2_r for every nonzero cardinal r<t. For a pair coloring into r, select the least element at every nonempty node of the usual partition tree, remove it, and split remaining elements by the color of the pair with that representative. At limit depths use nonempty intersections. At level a<k the number of nodes is at most r^|a|≤2^max(aleph_0,r,|a|)<k. Thus only k representatives can have been selected below depth k. A surviving element determines an end-homogeneous branch of length k, on which color of a pair depends only on its earlier element. Since r<cf(k), one color occurs on k earlier elements; they are homogeneous.

2. Endpoint separation: suppose every x∈X has a proper graph coloring h_x of G_x with a fixed nonzero bound u<t (finite allowed). Choose an arbitrary auxiliary well-order ≺ of X. For x≺y, label the pair by d({x,y})=(h_x(m(x,y)),h_y(m(x,y))). The range has cardinal ≤u²<t, also for finite u. By step 1 there is H⊆X of cardinal k with constant pair label (p,q).

For any three members of H, their lex-sorted consecutive meets are a shallow node s and a strictly deeper node v. Exactly two branches of the triple extend v; these constitute the close pair, and the two meets from either close-pair endpoint to the other vertices are s and v. At least one member x of the close pair is an extremum in the auxiliary well-order restricted to the triple. If x is least, homogeneity of d makes h_x(s)=h_x(v)=p; if greatest, it makes both equal q. Since h_x is proper, F(s,v)=0. Every triple from H is zero, contradiction. No coherence of the h_x across branches is used.

3. Tail localization: if >k branches admit a tail G_x[a_x,k) with chromatic bound u_x<t, there are only k possibilities for (a_x,u_x). A fixed pair (a,u) therefore works on k⁺ branches. Among these, some k⁺ share a common prefix of length a because 2^|a|<k. All their pairwise meets have length at least a. Use step 2 with proper colorings of the tail graphs only. This constructs a k-sized zero homogeneous set. QED.

## Corollaries and exact scope

- Any putative prefix-sensitive witness must have high chromatic number on every tail of all but k branches, even on a sparse X of size k⁺.
- If the positive-edge graph on a branch tail is the union of color graphs (G_n:n<omega), proper colorings of each give a proper coloring of their union by the tuple of vertex colors. Therefore χ(G_x[α,k))≤product_n χ(G_n[α,k)) (each graph has a nonempty vertex set). For almost all branches of a witness, every such product is ≥t.
- Under GCH at the cardinal in 1218, t=aleph_{omega+1}. On every tail of almost all branches, sup_n χ(G_n)≥aleph_omega: otherwise pick an infinite m=aleph_j for some finite j bounding every individual chromatic number. The product is ≤m^aleph_0≤2^m=aleph_{j+1}<t, impossible. This does NOT assert that some single G_n has chromatic number ≥aleph_omega, since the supremum need not be attained. In particular any construction with countably chromatic individual color graphs on all tails fails when 2^aleph_0<t.
- If the zero relation along each branch is an equivalence relation (with diagonal added) and nonzero chain monochromatic triangles are forbidden, the number of equivalence classes on each branch is ≤2^r for an infinite edge-color bound r. Otherwise choose one representative from (2^r)⁺ classes and use Erdős–Rado to get a nonzero monochromatic triangle. Class labels give χ≤2^r. Thus when t>2^r no such witness exists even with branch-varying equivalence classes and arbitrary sparse X. This is a broader obstruction than the full-cube level-only classification.
- High chromatic number is necessary, NOT sufficient. For t>2^r, take a triangle-free graph on k vertices of chromatic number k (classical Rado theorem), color pairs of prefix lengths 1 iff adjacent, zero otherwise. Every branch tail still has chromatic number k, since removing <k vertices cannot reduce χ below k; the nonzero chain triangle gate holds. Yet the full-cube delta classification proves failure of zero avoidance. Use this as a conceptual negative control.
- Sharpness in the known positive regime: if t≤2^r with r<k infinite, use the previous block/first-difference witness. The positive-edge graph on every full branch tail is complete multipartite across the remaining t intervals, hence has chromatic number exactly t. Thus the threshold in the theorem cannot in general be increased.

## Reproducible finite check

The companion checker exhaustively validates the close-pair/extremum combinatorial fact at depths 3, 4, and 5, across all relative auxiliary orders: 336 + 3,360 + 29,760 = 33,456 cases. It also gives a negative control for using only the label at the later endpoint of each pair; two endpoint labels are essential to the proof as written. Local Python execution passed all these checks. This is not an infinite-cardinal or kernel verification.

## Next research obligation

Search for a context-dependent F with no nonzero monochromatic chain triangle and no k-sized branch set with all tested comparable meets zero. Require hereditary tail chromatic ≥t on nearly every branch, and explicitly challenge any candidate with the known full-cube level-only sparse comb obstruction. This does not prove that such an F exists, nor that this subclass suffices to resolve arbitrary triple coloring existence.

Context: https://www.erdosproblems.com/1218 ; https://www.erdosproblems.com/1167 ; https://erdosproblems.ai/wiki/research/erdos_1219/connections ; Rado triangle-free graphs of arbitrary infinite chromatic number are discussed in https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/abs/forcing-constructions-for-uncountably-chromatic-graphs/4262BCFDFD7C66B7DC34E4755CF51A43 . Related methods: end-homogeneous extraction and Erdős–Rado pair relation. Historical novelty of the exact branch-dependent obstruction not established. Upstream PR #8492 remains unchanged.
