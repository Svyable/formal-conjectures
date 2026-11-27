# Exact first-difference classification at singular strong limits

2026-11-27. Author-derived written theorem, not independently reviewed, not Lean checked, and historical novelty unestablished. No solution to the full corrected Erdős 1218 or 1167 claimed.

Let k be singular strong limit, t=cf(k), and r an infinite cardinal less than k. Color triples in the full binary cube 2^k with colors from a set of size r and distinguished zero. Call the coloring delta-determined if for lex x<y<z it has the form Phi(Delta(x,y),Delta(y,z)), where Delta is the first differing coordinate, and Phi is arbitrary on ordered pairs of distinct coordinates. Consecutive differences of a lex triple are always distinct, and Delta(x,z)=min(Delta(x,y),Delta(y,z)).

**Theorem.** A delta-determined witness to 2^k ↛ (k,(4)_r)^3 exists iff t≤2^r. Here the r nonzero targets together with zero still give r colors. In fact, the impossibility direction holds on every prefix-dense X⊆2^k (every binary prefix of length <k is extended by a member of X); on the full cube its counterexamples have finite support.

## Sufficiency

Assume t≤2^r. Inject t into 2^r, and let g on pairs of t be the first difference of the images, with its range disjoint from zero. No triangle is monochromatic, since three distinct binary values at a single coordinate are impossible. Partition k into t successive intervals I_i of size <k. Define f on pairs of coordinates to be zero within an interval and g(i,j) across intervals. Nonzero monochromatic triangles are impossible.

Define Phi(a,b)=0 when f({a,b})=0, otherwise the pair consisting of f({a,b}) and the orientation bit a<b. There are at most r colors. For a nonzero monochromatic quadruple, consecutive differences a,b,d must be strictly monotone by the orientation bit. The min identity shows all three pairs {a,b},{b,d},{a,d} receive the same nonzero f-color, impossible.

If H is zero homogeneous and has at least two elements, choose the least first difference s over all its pairs. For any other difference u=Delta(x,y)>s, x and y agree at s and some z in H has the opposite bit at s. The triple of x,y,z tests {s,u}; hence f({s,u})=0 and u is in the same interval as s. All first differences of H lie in one interval I_j; restriction to I_j is injective, so |H|≤2^|I_j|<k by strong limit. This proves the witness exists.

## Necessity

Assume t>2^r and an arbitrary Phi produces no nonzero monochromatic quadruple on the full cube.

For a<b define f({a,b})=(Phi(a,b),Phi(b,a)), with distinguished zero (0,0). At most r colors. If a<b<d form a monochromatic f-triangle with first component nonzero, the lex quadruple with supports empty,{a},{a,b},{a,b,d} has consecutive differences a,b,d and all its triples have that first component. If the second component is nonzero, use supports empty,{d},{b},{a} with decreasing differences. Thus f has no nonzero monochromatic triangle. These witnesses have support at most three.

### Canonization lemma

Recursively choose increasing infinite cardinals m_i (i<t), cofinal in k, with m_i≥max(t,r) and m_i≥sum_{j<i} L_j, where L_i=(2^m_i)^+. Strong limit and cf(k)=t ensure each choice and L_i<k. Partition k into successive intervals A_i of size L_i.

Thin A_i to A_i' of size L_i with a constant type x↦(f({x,y}): y belongs to earlier A_j). Number of types is at most r^m_i≤2^m_i<L_i. For i<j and x∈A_i', let h_j(x) be the constant color from x to A_j'. Thin A_i' to A_i'' of size L_i with constant profile x↦(h_j(x):i<j<t), again at most r^t≤2^m_i types. Thus all cross-products A_i''×A_j'' are monochromatic. Classical Erdős–Rado, (2^m_i)^+→(m_i^+)^2_{m_i}, gives B_i⊆A_i'' of size m_i internally homogeneous. Its color must be zero. Define g(i,j) as the cross color. g has no nonzero monochromatic triangle.

### Zero star lemma

Some j has t later zero neighbors J={i>j:g(j,i)=0}. Otherwise all zero neighborhoods have size <t, and regularity of t allows recursive choice of t vertices avoiding all previously chosen zero neighborhoods. Since t≥(2^r)^+, classical Erdős–Rado gives a nonzero monochromatic triangle on these vertices, a contradiction.

### Sparse comb

For i∈J choose distinct d_i∈B_j (possible since |B_j|≥t). Define H_i={characteristic function of {d_i,b}: b∈B_i}. H=union_i H_i has cardinal k because J is unbounded in t and m_i cofinal. For x∈H_i every first difference with another member of H belongs to B_j∪B_i: within family the difference is in B_i, across families it is min(d_i,d_l) in B_j, since the intervals are successive and i,l>j. f is zero on all pairs in B_j∪B_i. For every lex triple, its middle point belongs to some H_i and both tested differences are in B_j∪B_i, so Phi returns zero. H is a k-sized zero homogeneous set. Each member has exactly two support coordinates.

Thus no delta-determined witness exists if t>2^r. QED.

## Prefix-dense strengthening

If X realizes every bounded prefix, the four-point witnesses in the necessity argument can be replaced by members of X agreeing with their finite-support patterns up to a common length beyond d. This preserves all first differences and lex order. In the comb argument choose for each i a bounded prefix length above sup(A_i) and all trunk coordinates, and replace each characteristic function in H_i by a member of X with that prefix. Each same-family pair still has its old first difference inside B_i, and each cross-family pair its old difference inside B_j. All replacements are distinct. The zero homogeneous comb thus exists in X too. This does not settle arbitrary non-dense or specially selected subsets X of size k⁺.

## Consequences

- For every singular k, if k is not strong limit, the earlier two-order proof gives k⁺ ↛ (k,4)^3. If it is strong limit and cf(k)≤2^aleph_0, the theorem above gives 2^k ↛ (k,(4)_omega)^3 and hence the same on k⁺. No GCH used.
- At the exact k of 1218, t=aleph_{omega+1}. Cantor gives t≤2^{aleph_omega}, so unconditionally k⁺ ↛ (k,(4)_{aleph_omega})^3 by the two cases. This is a relaxation in number of colors, not the requested countable-color theorem.
- Under GCH, at that k the smallest infinite r supporting a full-cube delta-determined witness is exactly aleph_omega. Countably many colors cannot work within this subclass. Any uniform color compression to countably many colors that still depends only on the ordered pair of first differences must fail.
- The no-go theorem does not rule out prefix-dependent, well-order-dependent, multi-order, or general PCF/scale colorings; it also does not rule out delta-determined colorings on arbitrary sparse subsets of size k⁺. It does not imply a positive unrestricted partition relation.

## Verification and sources

Independent finite regression was executed locally on all 729 assignments Phi for 3 binary coordinates and 3 colors, and all 4096 assignments for 4 coordinates and 2 colors. The implication from a nonzero monochromatic f-triangle to a forbidden c-quadruple passed throughout. There were respectively 8 and 705 assignments with such triangles, and 185 and 171 assignments with no forbidden quadruple. These are finite sanity checks, not proof of the infinite result.

Context: https://www.erdosproblems.com/1167 ; https://erdosproblems.ai/wiki/problems/set_theory/E1218 ; https://erdosproblems.ai/wiki/problems/set_theory/E1167/claims/1984_01_01_erdos_hajnal_mate_rado . Classical Erdős–Rado and the block-canonization method are used explicitly. A targeted literature search did not establish historical novelty of this exact restricted classification. The upstream PR #8492 remains unchanged.
