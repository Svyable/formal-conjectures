# Local block-incidence saturation and minimum-link elimination

2026-11-27. Written ZFC proof candidates, not independently reviewed, Lean-verified, or established historically novel. This note develops the direct terminal-link route of LINK_DENSITY.md and the extraction method of FINITE_ARITY_FACE_COMPRESSION.md. Corrected Erdős 1218 and its stronger unconditional version remain unresolved.

Throughout let k be an infinite singular strong-limit cardinal, t=cf(k), L=k⁺. All sets are ordered as subsets of ordinals. No SCH, GCH, square, stick or scale assumption is used in the theorems below.

## 1. Simultaneous end-homogeneous extraction (including unbounded finite arities)

Let (h_m:m in I) be a countable family of finite-arity colorings of subsets of L, with each arity at least two, and with a common bound rho<k on their range cardinalities. For every Y⊆L of size L, all but at most k terminal vertices z∈Y admit H_z⊆Y∩z of order type k with

h_m(s union {w})=h_m(s union {z})

whenever s is an earlier (arity(h_m)-1)-subset of H_z and w∈H_z is later than all of s. Proof: in the usual least-representative partition tree record all colors for all relevant finite tuples of earlier representatives plus the candidate future vertex. At depth alpha<k, there are at most max(aleph_0,|alpha|) relevant tuples even across countably many finite arities, so the number of paths is at most rho^max(aleph_0,|alpha|)<k (replace rho by max(2,rho) if needed). At most k representatives are removed below depth k. Any surviving terminal provides the branch. This extends the extraction step, not the bounded-arity block-canonization lemma, to countably many unbounded finite arities.

## 2. An unconditional obstruction to local collision/packing designs

A natural constructive proposal is to give each terminal z<L a family A_z of subsets of z of size t, copy an auxiliary negative pair witness on these local blocks, and ensure every k-sized H⊆L is detected by a z∈H and a block A∈A_z with |A∩H∩z|=t. Call this the large-collision condition. It is only a sufficient detection scheme, and consistent overlap and triangle avoidance would still have to be proved for the actual link graphs.

For any finite positive r and s∈[z]^r let

U_z(s)=union {A∈A_z:s⊆A}.

**Theorem A (ZFC).** If for every terminal z in a set Y of size L there is a cardinal b_z<k such that |U_z(s)|≤b_z for every s∈[z]^r, then there is H⊆Y of size k such that |A∩H∩z|≤r for every z∈H and A∈A_z.

Proof. Define h on (r+2)-subsets of Y by h(s union {w,z})=1 exactly when s union {w} is contained in some A∈A_z, with s of size r and max s<w<z. Otherwise h=0. Apply section 1 for h and choose a surviving terminal z*. This gives H0 of order type k below z*, and all relevant h-colors on H0 agree with those using z* as terminal. Choose distinct points of H0 by recursion of length k, avoiding at stage alpha all previously chosen points and U_(z*)(s) for every r-subset s of the earlier chosen set. The forbidden union has size ≤|alpha|+max(1,|alpha|^r)*b_(z*)<k for infinite alpha<k (finite stages are also <k). We need not choose in increasing order; only set containment matters. The resulting H has no (r+1)-subset in any block at z*. For any z∈H, an (r+1)-subset of H∩z inside a block at z would transfer via end-homogeneity to a block at z*, contradiction. QED.

In particular any local linear design (pairs belong to at most one block) with blocks of size t<k fails the large-collision condition, regardless of vertex degrees, triangle-gate coloring, or the dependence of the blocks on z. More generally if all local block sizes are bounded by some a_z<k and every r-face is in at most d_z<k blocks, the product a_z*d_z is <k and the theorem applies. The bounds may vary arbitrarily with the terminal vertex.

**Theorem B (hereditary overlap saturation).** Suppose the large-collision condition holds for arbitrary k-sized H, and for all z all blocks have size ≤t. For every Y⊆L of size L, all but at most k terminals z∈Y admit H_z⊆Y∩z of order type k with the following property simultaneously for ALL positive finite r: for every H'⊆H_z of size k and every cardinal chi<k, there are k pairwise disjoint r-subsets s of H' for which |U_z(s)∩H'|>chi. In particular for chi≥t each such s belongs to more than chi local blocks.

Proof. Apply the countably simultaneous extraction in section 1 to the binary indicator h_r of section 2 for each r. If some H' of size k had no r-face with |U_z(s)∩H'|>chi, repeat the greedy selection using only H' and the uniform bound chi on U_z(s)∩H'. This gives a k-sized H with no more than r earlier vertices in any block at any of its terminals, contradicting large-collision since t is infinite. Recursively select disjoint heavy r-faces: after fewer than k stages the removed points have cardinality <k, leaving a k-sized subset to which the same argument applies. If the number of blocks through s were ≤chi and each had size ≤t≤chi (for infinite chi), their union would have size ≤chi, contradiction. QED.

This is a direct quantitative necessary condition for the local-copy construction. It concerns that collision-based detection requirement, not every possible negative triple coloring. It says why high vertex degree or pairwise intersecting small copies alone are insufficient: every finite-dimensional overlap must remain arbitrarily large on extracted links.

## 3. A second obstruction: a small common alphabet for local copies

**Theorem C (ZFC).** Suppose for each z<L there is a family of maps e_z^h:z→t indexed by h<sigma for one cardinal sigma<k (possibly infinite). Suppose each block A∈A_z admits an injective restriction of at least one such map. Then the large-collision condition fails.

Proof. The pair vector d(x,z)=(e_z^h(x):h<sigma) has range ≤t^sigma<k by strong limit. Extract end-homogeneity on L, obtaining representatives a_beta (beta<k) on which d(a_beta,a_gamma)=q_beta for beta<gamma<k. Thin to successively ordered blocks B_i (i<t) of sizes increasing cofinally to k, each with a constant q-vector, by choosing bounded blocks in remaining tails: for any prescribed m<k, some fiber of the vector coloring in a remaining tail of size k has size >m because the range has cardinality rho<k and rho*m<k; choose its first m points, which lie in a bounded index segment. For any z∈B_i, the incoming vectors on H∩z, H=union B_i, take at most |i+1|<t distinct values. Every coordinate map e_z^h therefore has image of size <t on H∩z. Since some coordinate is injective on each local block, that block meets H∩z in fewer than t points. QED.

No assumption about g is needed. The result permits arbitrary dependence of maps on z and arbitrary overlaps of blocks. It rules out detection based only on hitting a t-sized injectively labeled copy through <k shared rank alphabets; it does not exclude local link colorings using small copies in some other manner.

## 4. Minimum-link elimination: an unconditional positive theorem

Call a color n minimum-star-bounded with bound tau_n if there is no ordered a<B, |B|=tau_n, on which c(a,b,b')=n for every pair b,b'∈B. Equivalently the forward link at every minimum vertex has no complete subgraph of size tau_n in color n. We take tau_n≥3, finite or infinite.

**Theorem D (ZFC).** For any triple coloring c:[L]^3→rho with rho<k and any collection P of colors whose forward links have minimum-star bounds tau_n with sum_{n∈P} tau_n<k, there is a set of order type k+1 on which no color in P occurs. If all nonzero colors are in P, this set is zero homogeneous. There is no assumption about monochromatic quadruples for this result.

Proof. Extract an increasing H0 of order type k with terminal z above it and f(x,y)=c(x,y,z)=c(x,y,w) for all x<y<w in H0. For each x and n∈P, the number of later f-neighbors of color n is strictly below tau_n: otherwise take tau_n of them, and every triple consisting of x and two of those neighbors has color n by end-homogeneity. The union of these later neighborhoods over P has size at most chi=sum tau_n<k (replace chi by max(aleph_0,chi) below k). Greedily choose k increasing representatives from H0, at each step taking the least remaining point and removing it and its later P-neighbors. At each stage alpha<k fewer than k points have been removed because |alpha|*chi<k. All selected pairs avoid P, hence all triples on the selected set together with z avoid P. Its order type is k+1. QED.

For any countable triple coloring in which all positive minimum links are triangle-free, take tau_n=3. This gives the positive ordered relation with zero target k+1, stronger than merely a k-sized zero set. In particular no symmetric K4-minus-free link construction can solve 1218. The graph-theoretic equivalence of K4-minus-freeness and triangle-free links is standard (see The codegree threshold of K4-minus, J. London Math. Soc., https://doi.org/10.1112/jlms.12722). Largest-vertex triangle-free links are different and still a sufficient safety mechanism.

The theorem also eliminates any countable collection of restricted positive tags while leaving other colors unconstrained, on an end-homogeneous extracted set. If c is an actual witness, every H0 obtained from extraction has a k-sized thinning avoiding these tags; its remaining pair link retains the negative pair witness properties. This does not assert that one can delete the tags globally on L without changing witness status.

**Corollary (refinement lower bound).** Assume cf(k)>omega and c is a hypothetical 1218 witness. By RECTANGULAR_SATURATION.md infinitely many of its original positive colors possess complete ordered stars a<B with |B|=k. For every one of these colors, any refinement into rho<k subcolors leaves a monochromatic minimum-star on four vertices (a plus three later vertices). Indeed pick any such pivot a, restrict the refined pair colors c'(a,b,b') to [B]^2, choose an infinite nu≥rho below k, and apply Erdős–Rado (2^nu)⁺→(nu⁺)^2_nu to a subset of B, possible by strong limit. Thus those original classes cannot be decomposed into fewer than k minimum-link-triangle-free subcolors. In particular adding countably many tags cannot turn a hypothetical witness into a globally triangle-free-link hypergraph while preserving all its nonzero edges.

## 5. Scope and constructive target

A direct sufficient construction still consists of local pair graphs g_z:[z]^2→omega excluding nonzero triangles, with every k-set H detected by some z∈H and x<y in H∩z. This gives c(x,y,z)=g_z(x,y) with automatic quadruple exclusion. A local-copy version would require the large-collision condition together with consistent assigned edge colors and absence of mixed-block nonzero triangles. Theorems A–C show that one must permit unbounded overlaps of every finite arity and cannot rely on fewer than k common rank alphabets to detect large copies. Theorem D shows that the maximum-link asymmetry is genuinely necessary for that general strategy, rather than a cosmetic choice. No successful high-overlap local system has been constructed here.

The corrected strong-limit case still implies the auxiliary pair relation at t=aleph_(omega+1), and Garti–Hayut–Shelah, arXiv:2502.16625v2 (25 June 2026), Question 0.2 and the introduction, explicitly leave its ZFC status open. The results above are unconditional reductions and restrictions, not a full proof or claim of independent novelty. Upstream PR #8492 and Postprint v0.2 unchanged.

References: https://arxiv.org/html/2502.16625v2 ; https://erdosproblems.ai/wiki/problems/set_theory/E1218 ; https://www.erdosproblems.com/1168 ; https://doi.org/10.1112/jlms.12722 . Classical finite-arity Erdős–Rado and the earlier repository extraction notes are the mathematical dependencies.
