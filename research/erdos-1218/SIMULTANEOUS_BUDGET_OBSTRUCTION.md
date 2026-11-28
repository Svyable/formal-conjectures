# Simultaneous singular free-transversal obstruction

2026-11-27. Written proof candidates; independent review and novelty assessment pending, not Lean-verified. No solution to corrected Erdős 1218 or its strengthened ZFC version. Extends SMALL_DOMAIN_STICK_TRANSFER.md and EXACT_TWO_ENDED_MATRIX_CRITERION.md at fa5a337.

## 1. Local extension problem

Let mu be an uncountable singular strong-limit cardinal of countable cofinality, and let (mu_n:n<omega) be strictly increasing infinite cardinal budgets cofinal in mu. On a well-ordered set E of cardinality mu, let f_n(x) consist of earlier vertices, with |f_n(x)|≤mu_n, and suppose the undirected graph G_n with edges {x,y} iff x∈f_n(y) (x<y) is triangle-free.

A demand is a family of mu disjoint candidate domains, each of size mu and free for every f_n. Assume even that all candidate domains across all demands are pairwise disjoint. The proposed simultaneous extension lemma would choose one entire domain per demand and cover the selected union by X_n, where |X_n|≤mu_n and X_n is f_n-free. The allocation of vertices to colors may depend arbitrarily on the chosen domains; overlaps between the X_n are allowed. This is the local problem that arose in extending the small-domain stick recursion.

The answer is positive for at most countably many demands, but false in general even with fewer than mu demands. Moreover, at mu=aleph_omega the counterexample can require the G_n to be edge-disjoint.

## 2. Positive result for countably many demands

Choose one candidate per demand arbitrarily. Assign pairwise disjoint infinite subsets I_d of omega to the demands (possible for at most countably many). Each I_d is unbounded in omega, hence sum_{n in I_d} mu_n=mu. Partition the chosen domain of demand d into pieces X_n, n∈I_d, of size at most mu_n. Each piece is free for every f_n, being contained in one candidate. Unused colors have empty pieces. This works without any triangle-free assumption on the maps; internal freeness suffices.

## 3. Elementary negative result: adaptive allocation cannot repair arbitrary overlapping maps

Put nu=(2^aleph_0)^+<mu. Let H be the shift graph on pairs (a,b) with a<b<nu, adjacent when the end of one pair is the beginning of another. Its vertex set V has size nu. It is triangle-free: its natural orientation along increasing indices is acyclic and no directed path of length two has an edge between its endpoints. It has no countable proper coloring: for a hypothetical coloring p, the sets C_a={p(a,b):a<b<nu} distinguish all a<nu, since p(a,b) is in C_a but not C_b. This would inject nu into P(omega), impossible.

Choose n0 with mu_n0≥nu. Form E as the disjoint union of A_(v,a), v∈V, a<mu, each of cardinality mu; well-order E in order type mu. The demand indexed by v consists of all A_(v,a). For a<mu put r(a)=min{n≥n0:a<mu_n}. Inside A_(v,a) fix a layer L_(v,a) of size mu_r(a). For each n, define G_n by joining every vertex of L_(v,a) to every vertex of L_(w,b) exactly when v,w are adjacent in H and r(a),r(b)≤n. No other edges. For n<n0 the graph is empty.

Each G_n projects to the triangle-free graph H; no triangles occur. At most |V|*mu_n*mu_n=mu_n vertices are active for n≥n0, hence every backward degree is at most mu_n. Every candidate domain is independent in all G_n.

Suppose one chooses A_(v,a_v) for every v and covers their union by admissible X_n. For each v write r_v=r(a_v). The layer L_(v,a_v) has size mu_r_v, while union_{n<r_v}X_n has size <mu_r_v (finitely many strictly smaller budgets). Consequently pick n_v≥r_v and a vertex x_v in L_(v,a_v)∩X_(n_v). If adjacent v,w have n_v=n_w=n, their chosen vertices are joined in G_n, contradicting freeness. Thus v↦n_v is a countable proper coloring of H, impossible. This refutes the general simultaneous extension lemma, even with adaptive selections and fewer than mu demands, in ZFC.

## 4. Stronger negative result: exact, edge-disjoint color graphs

The preceding example uses overlapping graphs. Merely subtracting earlier colors from it destroys the obstruction: any edge between layers has least color max(r(a),r(b)); enumerate the selected union in order type mu and assign each vertex x of enumeration rank b(x)=min{n:index(x)<mu_n} to color max(b(x),r(a_x))+1. Capacities hold since each fiber at n lies within the first mu_(n-1) indices. Any pair assigned the same n has both ranks <n, so its least edge color, if present, is <n. The nested example therefore cannot by itself refute an exact-color extension.

We repair this using a published ZFC rectangular strong-coloring theorem, not an additional set-theoretic assumption. For a successor s of an infinite regular cardinal there exists a coloring h:[s]^2→s attaining every color on { {alpha,beta}: alpha∈A, beta∈B, alpha<beta } whenever |A|=|B|=s. See Rinot–Todorčević, Rectangular square-bracket operation for successor of regular cardinals, Fundamenta Mathematicae 220 (2013), 119–128, https://doi.org/10.4064/fm220-2-2; and the historical account in Strong colorings over partitions, section 2, https://doi.org/10.1017/bsl.2020.26.

Assume the budgets mu_n are successors of infinite regular cardinals for all n≥n0. Such a cofinal sequence can always be chosen for a singular strong limit of countable cofinality, and at mu=aleph_omega every strictly increasing sequence of infinite cardinal budgets has this property after omitting finitely many initial terms. Increase n0 so mu_n0≥nu and mu_n0>aleph_0.

For every r≥n0, let p_r:mu_r×mu_r→{n:n≥r} hit every such n on every product P×Q of subsets of size mu_r: take a surjection from mu_r onto the indicated countable set, compose with the rectangular strong coloring when the first input is smaller than the second, and define arbitrarily elsewhere. The cited rectangular property proves the requirement on P×Q.

Use the demands and layers from section 3, and identify each layer of rank r bijectively with mu_r. Only join vertices in layers of EQUAL rank r and adjacent demands v,w in H. Fix an ordering of demands; for v<w use their two layer coordinates alpha,beta and give their edge the single color p_r(alpha,beta). All other pairs are uncolored (zero). Let G_n consist of edges of color n, and f_n be its backward mapping. The G_n are pairwise edge-disjoint, triangle-free because they project to H, and candidates remain free. A color-n edge uses only ranks r≤n; all such layers occupy at most mu_n vertices in total. Thus |f_n(x)|≤mu_n.

Suppose a selection A_(v,a_v) and free cover X_n exist. For each v, deleting union_{n<r_v} X_n from its layer leaves mu_r_v vertices. Since mu_r_v is uncountable regular and there are countably many colors, there is n_v≥r_v with |L_(v,a_v)∩X_(n_v)|=mu_r_v. Map v to the pair (r_v,n_v). If adjacent v,w have equal pair (r,n), the two sets of mu_r coordinates in their layers form a full rectangle; p_r attains n there. Thus two vertices of X_n are adjacent in G_n, contradicting freeness. The map v↦(r_v,n_v) would be a proper countable coloring of H, impossible.

This is a ZFC counterexample to the local extension assertion even using exact disjoint color classes, with arbitrary adaptive allocations and strictly fewer than mu simultaneous demands. It is a construction on an E of size mu, so is compatible with the size of a single stage of the stick recursion. It does not show that every recursively constructed partial coloring contains this obstacle, nor does it refute a special construction that maintains a stronger invariant. It does not refute the desired partition relation or the full-domain blocking property of some specially selected auxiliary witness.

## 5. A stronger residual invariant for the existing small-domain construction

Assume the small-domain theorem of SMALL_DOMAIN_STICK_TRANSFER.md (in particular 2^mu=mu^+, cf(mu)=omega) and choose its auxiliary g on t=mu^+. Suppose a bad separated zero row system exists, with row domains S_i, i<t. Choose a zero transversal a_(i,j)∈S_i (i<j) for every column j<t. Every column's entries are pairwise g-zero. For any unbounded J⊆t define the persistent range
P_i(J)={a∈S_i : {j∈J:j>i and a_(i,j)=a} is unbounded in t}.
Each P_i(J) is nonempty because |S_i|≤mu<t and J is unbounded, t regular. For each i, all sufficiently late columns from J use P_i(J), since the union of the at most mu bounded exceptional fibers is bounded in t.

**Claim.** For every unbounded J, all sufficiently late i satisfy |P_i(J)|=mu. Proof: otherwise t rows have smaller persistent ranges. By regularity of t>omega, thin to t rows with a common bound nu'<mu on those cardinalities. Select mu such rows; their persistent ranges form a family D of pairwise disjoint, nonempty g-zero domains uniformly small. The small-domain theorem supplies a threshold b beyond which every vertex has nonzero edges to all members of one domain in D. The selected row indices and the exceptional-fiber cutoffs have sup below t. Choose j∈J above those bounds, and any further row-index cutoff ensuring the column contains all selected rows. To obtain a later vertex z in the same column, choose a row index l between all selected rows and j with min S_l>b (choose j sufficiently large to allow a predetermined such l). Then z=a_(l,j)>b, and a_(i,j)∈P_i(J) for each selected i. Column homogeneity contradicts the positive edges to a whole D-domain. QED.

If J is stationary, replace "unbounded fiber" by "stationary fiber". Each row has a nonempty stationary support since the nonstationary ideal on t is t-complete. For the mu selected rows intersect fewer than t clubs avoiding the nonstationary fibers, then choose the column j in J intersected with this club above the same bounds. The proof gives mu stationary fibers for all sufficiently late rows. Neither version asserts every fiber is recurrent, or that all rows are full on one common bounded segment of columns.

This residual condition gives a specific alternative constructive route: choose the locally small rank labeling so that every hypothetical bad canonized matrix admits an unbounded column set on which cofinally many rows have fewer than mu persistent values. Such a stabilization theorem would contradict the claim and finish the two-ended construction under the local hypothesis. It is not established here. Generic full-domain free selection is false, so a new argument must exploit coherence of the actual rank labels or a specially maintained coloring invariant.

## 6. Reproduction and evidence

The companion check_simultaneous_budget.py was run locally with Python 3.13.5. It checks the finite chromatic extraction on C5: 32 rank selections, 7,776 vertex assignments, 3,125 admissible high-color assignments, each forcing a conflict. A path gives a positive control; 625 assignments check the least-color escape from the nested construction. The finite model isolates the high-rank representative consequence, not infinite cardinal arithmetic, and does not verify the imported rectangular theorem or the infinite proofs.

References: Garti–Hayut–Shelah, On a problem of Erdős and Hajnal, arXiv:2502.16625v2, 25 June 2026, https://arxiv.org/html/2502.16625v2 (preprint; Lemma 3.2 and Theorem 3.3); Rinot–Todorčević 2013 as cited above; corrected Erdős 1218 https://erdosproblems.ai/wiki/problems/set_theory/E1218. These are dependencies, not claims of originality. Upstream PR #8492 unchanged.