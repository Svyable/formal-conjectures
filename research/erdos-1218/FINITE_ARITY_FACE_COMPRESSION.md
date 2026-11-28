# Finite-arity block canonization and simultaneous face compression

2026-11-27. Written ZFC proof candidates, not independently reviewed, Lean-verified, or established historically novel. Extends the pair/triple compression arguments in TWO_ENDED_ORDINAL_TRANSFER.md. Corrected Erdős 1218, 1167 and 1168 remain unresolved by this work. This is a broader obstruction and a canonization tool, not a constructive solution.

Let k be an infinite singular strong-limit cardinal, t=cf(k), L=k⁺. All sets of ordinals carry their increasing order. For a finite set A, a block pattern is the increasing list of its occupied block indices and the positive multiplicity in each.

## 1. Simultaneous finite-arity block canonization at k

**Lemma (ZFC).** Let X be any set of ordinals of cardinality k. Fix a positive integer m and finitely many colorings f^a:[X]^{r_a}→rho, with 1≤r_a≤m and 1≤rho<k. There are successively ordered disjoint blocks B_i⊆X (i<t) of infinite sizes increasing cofinally in k such that each f^a on the union is determined by the block pattern of its argument.

Multiple colorings of any one arity can be combined in a vector provided their combined range has cardinality <k. In particular any family of <k colorings with a common range of cardinality <k and bounded finite arities can be handled (strong limit bounds the product of their ranges below k). No assertion for unbounded finite arities simultaneously.

### Cardinal preparation

Thin X to order type k. Choose original successive intervals A_i partitioning X, with sizes as follows. Recursively pick an infinite cardinal mu_i<k, at least rho, t and the sum of all earlier original interval sizes, increasing cofinally in k. Such choices are possible because i<t=cf(k). Write N=m*m, T_0=mu_i, T_(h+1)=(beth_(m-1)(2^mu_i+T_h))⁺ for h<N (cardinal sum inside beth). Here beth_0(chi)=chi and beth_(s+1)(chi)=2^beth_s(chi). Choose |A_i|=T_N. Each finite tower and successor is below k by strong limit and singularity. The resulting ordinal sum of interval sizes is k: each partial sum has cardinality <k and is therefore an ordinal below the initial ordinal k, and the total cardinality is k. Choose the mu_i sufficiently increasing to be cofinal.

At block i we can carry out N successive thinnings, each homogenizing a coloring of q-element subsets (1≤q≤m) with at most 2^mu_i colors. Indeed from a set of size T_h apply the classical finite-arity Erdős–Rado bound beth_(q-1)(chi)⁺→(chi⁺)^q_chi with chi=2^mu_i+T_(h-1). Its source is ≤T_h, and its target is ≥T_(h-1); retain exactly T_(h-1) elements. For q=1 the bound is just pigeonhole at a regular successor. Unneeded thinnings can be replaced by arbitrary size reductions. No infinitary Ramsey hypothesis beyond strong limit is used.

### Suffix reduction

Start with each f^a as the reduced function F_(a,empty) on the appropriate finite subsets of X. A suffix sigma is an increasing finite list ((j_1,q_1),...,(j_s,q_s)) of occupied block indices with q_l≥1 and total multiplicity at most r_a. For each such suffix already processed we maintain a reduced function F_(a,sigma) on the (r_a-sum q_l)-element subsets U of the ORIGINAL intervals strictly preceding j_1 (for empty suffix, all of X). Its value represents f^a(U union V_1 union ... union V_s) for arbitrary q_l-element subsets V_l of the current selected interval at j_l. If the remaining arity is zero, the function has domain {empty}. Further thinning of any selected intervals preserves the representation. In particular this invariant is about arbitrary U from the original earlier intervals, not only already selected points.

Process suffix lengths s=0,...,m-1. For each i<t and each q=1,...,m, consider all (a,sigma) of the current length with every index in sigma greater than i and q≤r_a-sum q_l. For each q-subset V of the current selected interval at i, record the vector

(F_(a,sigma)(U union V) : (a,sigma) as above, U⊆union_{j<i} A_j of size r_a-sum q_l-q).

The number of coordinates is at most mu_i: there are only finitely many arities and multiplicities, at most t many finite suffix index patterns, and at most mu_i finite earlier subsets. Consequently the number of possible vectors is at most rho^mu_i≤2^mu_i. Thin the current interval using the prepared Erdős–Rado step so this entire vector is constant on its q-subsets. For each (a,sigma) and U define F_(a,((i,q)) concatenated sigma)(U) by that constant coordinate. The representation holds by the previous invariant, because U union V is an arbitrary subset of original intervals earlier than the old suffix. All prior reductions remain valid after thinning.

At each suffix-length round, different blocks' new reduced functions are defined solely from functions of the PREVIOUS round, so no circular dependency arises. There are at most m*m thinnings at any one block; use the preallocated cardinal tower. After m rounds choose the remaining B_i of size mu_i. Every finite argument has a complete suffix whose remaining arity is zero. Its original color is therefore the value of that reduced function at the empty set, depending only on the block pattern. QED.

This generalizes the two-stage pair canonization used in the previous notes. The proof uses a finite suffix-induction, with arbitrary earlier parameters retained until their own occupied block is homogenized. It does not assume that independent choices of monochromatic blocks automatically give monochromatic cross-products.

## 2. Simultaneous face compression at k⁺

**Theorem (ZFC).** Fix a finite R≥2 and a family F of fewer than k labelings d:[L]^{r_d}→k, 2≤r_d≤R. There are successive blocks B_i, i<t, with sizes increasing cofinally in k, H=union B_i, and H_i=union_{j≤i} B_j, such that for every d∈F and i<t,

sup {d(A): A∈[H]^{r_d}, |A∩H_i|≥r_d-1} < k.

In fact for each arity there are fewer than t distinct compressed rank vectors on all those arguments at once. The bounds on the original labels may depend on d and i. We do not claim a single bound simultaneously for the whole family, or that the family-size cutoff <k is sharp.

Proof. Fix a cofinal increasing sequence of infinite cardinals k_j<k (j<t). Compress each d to r_d^*(A)=min{j<t:d(A)<k_j}. For each arity combine its compressed labelings into one vector coloring c_r. If sigma=|F|<k, each vector range has size ≤t^sigma≤2^max(aleph_0,t,sigma)<k. Choose a common range bound rho<k for all these finitely many arities. We may also include finitely many additional colorings of bounded finite arities with range <k in the vectors, retaining their exact colors, rather than compressing them.

Simultaneous end-homogeneous extraction: on any Y⊆L of size L form the usual tree of remaining subsets. Select the least element in each nonempty node and partition its remaining elements by the vector of c_r-values obtained by adjoining a candidate future element to every (r-1)-subset of the representatives on the path (including the new representative). At limits take intersections. For depth alpha<k, the path has at most |alpha|+aleph_0 relevant finite tuples, even across all the finitely many arities. Its complete code therefore lies in a space of size at most rho^max(aleph_0,|alpha|)<k. There are fewer than k nodes at each such level and at most k selected representatives altogether below depth k. Every z∈Y not selected determines a branch of length k with increasing representatives a_beta<z (beta<k). For each r≥2 and beta_1<...<beta_r<k,

c_r(a_beta1,...,a_betar)=c_r(a_beta1,...,a_beta(r-1),z).

This follows because both the later representative and z survive the split recording the earlier (r-1)-tuple. Define the reduced coloring f_r of arity r-1 on the k representatives by the right-hand side. Apply the simultaneous block canonization lemma in section 1 to these finitely many f_r, whose arities are at most R-1. Obtain B_i with increasing cofinal sizes and let H_i be their initial union. Each H_i has cardinality <k, since i<t, the individual sizes are <k, and cf(k)=t.

If A∈[H]^r has at least r-1 members of H_i, its first r-1 members lie in H_i (all blocks are successively ordered). Its vector color is the value of f_r on those first r-1 points. The number of possible block patterns on indices ≤i is at most (|i+1|+aleph_0)^(r-1) when i is infinite; for finite i it is finite, bounded by a finite function of r and i. In both cases the exact number is <t, including when t=omega (then all i<t are finite). Hence fewer than t compressed vectors occur. Projecting to the coordinate of a fixed d yields fewer than t ranks; regularity of t bounds those ranks by some b<t. Every corresponding original label is <k_b, so their supremum is ≤k_b<k. QED.

The proof gives the same conclusion for all but at most k terminal vertices z in every Y of size L, with a possibly different H and exhaustion for each z.

## 3. Sharpness of the number of unrestricted vertices

The requirement |A∩H_i|≥r-1 cannot generally be weakened to r-2, even for one labeling of a fixed arity r≥2.

For each z<L choose an injection e_z:z→k. Define d(A)=e_(max A)(second-largest member of A). Let H⊆L have size k and take its first r-2 members F (empty when r=2). The tail of H above F has cardinality k. For every b<k choose z in that tail with more than |b+1| earlier members of the tail. Such a z exists since the tail has size k and k is a limit cardinal. Injectivity gives x from these earlier members with e_z(x)>b. Thus d(F union {x,z})>b. As b was arbitrary, the labels on arguments containing F are unbounded in k.

For any increasing exhaustion of H, F is contained in some stage and all subsequent stages. The proposed bound with at least r-2 points in the stage therefore fails. When r=2 this states that no global bound on all pair labels can be guaranteed. This establishes a sharp one-unrestricted-vertex versus two-unrestricted-vertices distinction, not sharpness in the number of labelings.

## 4. Application to arbitrary witnesses of 1218

Let c:[L]^3→omega be any hypothetical witness (no zero k-set and no nonzero monochromatic quadruple). Include c as an EXACT additional color coordinate in the simultaneous end-homogeneous extraction, alongside any chosen family of <k rank labelings of bounded finite arities.

For all but at most k terminal z in any Y of size L, we obtain H⊆Y∩z of size k with the rank bounds above and with c(x,y,w)=c(x,y,z) for x<y<w in H. The pair link f_z(x,y)=c(x,y,z) on H has no nonzero monochromatic triangle (adjoin z, using end-homogeneity for the fourth triple) and no k-sized zero set (all triples in such a set would be c-zero). The simultaneous block canonization keeps f_z constant within each B_i and across each B_i×B_j. The internal color is zero since |B_i| is infinite. The cross colors g(i,j) thus form a negative pair witness at t: a nonzero triangle would lift to one in f_z, and a zero set of t indices is unbounded, giving a k-sized f_z-zero union.

This recovers the necessary pair relation at cf(k) together with the simultaneous rank-compression theorem on the same extracted structure. In particular no family of fewer than k finite-arity rank encodings (with a fixed finite arity bound) can guarantee an unbounded one-variable rank star inside every k-sized set, even when a hypothetical 1218 witness is kept in an exact canonical link form. This is a limitation on a particular detector requirement. It does not rule out comparisons of bounded labels, structured row systems, special coherent maps, or arbitrary c.

At k=aleph_(omega_(omega+1)) in the strong-limit case, t=aleph_(omega+1), so the underlying auxiliary pair obstacle is the relation in Erdős 1168. The new theorem does not prove that relation or contradict the prior persistent-dispersion results: those concern mu-sized recurrent row ranges (mu=aleph_omega), which are bounded below t and entirely compatible with this theorem.

## 5. Evidence and next task

Actual local execution of check_finite_arity_canonization.py under Python 3.13.5: 358 suffix profiles, 612 profile evaluations, 162 complete tuples, and 92,925 initial-segment face-support cases passed. The checker uses a finite synthetic pattern table with preselected interchangeable vertices; it checks the reduction invariant, not an infinite-cardinal Erdős–Rado implementation or arbitrary finite existence of homogeneous blocks. No proof assistant or independent verification performed.

The remaining constructive problem is still to eliminate full-sized separated zero-transversal systems, or select a rank map whose actual matrices cannot realize them. General subadditivity and strong unboundedness were already shown insufficient under the uniform quantifier. The present lemma allows all finite-arity auxiliary labels to be canonized together in an actual hypothetical bad set and clarifies that unbounded one-variable labels cannot be the detection requirement. Investigate constraints relating different bounded row ranges and at least two independently varying vertices, rather than adding more independent rank encodings.

Context: classical Erdős–Rado theorem; corrected 1218 https://erdosproblems.ai/wiki/problems/set_theory/E1218 ; 1168 https://www.erdosproblems.com/1168 ; Garti–Hayut–Shelah https://arxiv.org/abs/2502.16625 ; background on singular canonization and partition relations https://math.bu.edu/people/aki/27.pdf . A targeted literature search did not establish historical novelty of this exact simultaneous formulation. The original 1965 PDF exceeded the web retrieval size limit, so no new claim about its ordinal partition theorems is made. Upstream PR and Postprint v0.2 remain unchanged.
