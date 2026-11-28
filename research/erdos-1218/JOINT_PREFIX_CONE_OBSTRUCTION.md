# Finite ensembles of prefix representations still admit hostile transversals

2026-11-27. Written proof candidate, not independently reviewed, Lean-verified or established novel. Extends PREFIX_CONE_TRANSVERSAL_OBSTRUCTION.md. Corrected Erdős 1218 and its strengthened ZFC form remain open.

Let mu be singular strong limit and t=mu⁺. Fix a finite nonempty family indexed by h<q of injective representations xi↦f^h_xi of t into branch spaces of infinite limit lengths eta_h with |eta_h|<mu. Each prefix tree has at most mu nodes and each level has size <mu. Let g_h:[t]^2→omega exclude nonzero monochromatic triangles, and assume each g_h depends only on its own common prefix and unordered pair of distinct first-split values, as in the preceding note. The representations need not be related.

## Theorem (ZFC)

There exist mu pairwise disjoint sets C_a⊆t of size t such that g_h(x,y)=0 for every h<q whenever x∈C_a, y∈C_b, a≠b. Hence there is a separated row system of t many mu-sized sets, simultaneously zero in every g_h, admitting simultaneously zero transversals of every proper initial segment.

Proof.

1. A joint cylinder is the intersection of one prefix cylinder in each of the q representations. There are at most mu^q=mu such intersections. Remove every joint cylinder of size at most mu. The remaining Y has size t and every joint cylinder containing a point of Y meets Y in t points.

2. Form the vector pair coloring g=(g_h:h<q), with zero vector distinguished. There are only countably many colors; a nonzero monochromatic triangle would yield a nonzero monochromatic triangle in some component. End-homogeneous extraction on Y gives a zero homogeneous Z of size mu for the entire vector, as in the preceding note. This does not assume that g excludes t-sized zero sets.

3. On Z define delta_h(x,y)=min{j<eta_h:f^h_x(j)≠f^h_y(j)}. The finite vector of split levels has range of cardinality <mu. Apply the pair block-canonization lemma in FINITE_ARITY_FACE_COMPRESSION.md with singular cardinal mu in place of k. Obtain successive blocks D_i (i<cf(mu)) with sizes increasing cofinally to mu, all at least two, on which the vector of split levels is constant within each block and across each pair of blocks. Denote the internal split of component h in D_i by r^h_i and the cross split for D_i,D_j by u^h_ij.

4. Necessarily u^h_ij≤min(r^h_i,r^h_j). Otherwise, for example if u^h_ij>r^h_i, two distinct points of D_i share the prefix through r^h_i with any fixed member of D_j, contradicting their internal split r^h_i. The other inequality follows symmetrically. This is the key improvement: each block has a fixed prefix depth sufficient for ALL of its cross-block comparisons, in EVERY representation.

5. For each x∈D_i take the joint cylinder K_x specified by the prefixes f^h_x restricted to r^h_i+1 for all h<q. It meets Y in t points. For two distinct points x,y from the same block, the chosen prefixes in each representation already determine their split; for different blocks, the inequality in step 4 proves the same assertion. Thus K_x and K_y are disjoint; for any u∈K_x, v∈K_y, all their split keys are exactly those of x,y. Consequently g_h(u,v)=g_h(x,y)=0 for every h. Since the union of the D_i has size mu, these joint cylinders give the required family. The argument uses only the established pair canonization and avoids invoking Erdős–Tarski for the finite-ensemble extension.

6. Build t separated rows by choosing one point above all previously chosen rows from each of the mu disjoint large cylinders, possible by regularity of t. Each row is zero in every component. For each beta<t, inject beta into mu and choose distinct cylinder indices for the first beta rows. The transversal is zero in every component. QED.

## Consequences for 1218

In particular, no finite collection of such prefix-local auxiliary witnesses can supply uniform success merely by assigning disjoint tags to their endpoint tests. For example, one may use different g_h for the common-source and common-target comparisons, or test both endpoints using all q graphs and return the first nonzero tagged color. A bad simultaneous row system gives, by the reverse matrix construction of EXACT_TWO_ENDED_MATRIX_CRITERION.md, an actual local-injection rank labeling on k⁺ (where k is singular strong limit of cofinality t) on which every test is zero on a k-sized set. The graft theorem extends this to subadditive hostile maps and tails for a suitable base, by choosing the diagonal labels from persistent ranges as before; only simultaneous row/column zero is needed.

The result does not cover arbitrary countably infinite ensembles: a joint condition involving countably many independently selected prefixes can have t many possible profiles, so the rich-cylinder deletion argument may fail. It also does not exclude arbitrary rules depending on later coordinates, the ordinal order of indices, or a specially selected rank labeling.

The small-domain stick witness from SMALL_DOMAIN_STICK_TRANSFER.md cannot be represented by any finite ensemble of hierarchical rules of this kind (where zero means all component colors are zero): selecting one point from each of mu cones, with another cone unused, gives a zero rectangle mu×t, contradicting singleton-demand blocking. This identifies a real structural difference, not a proof of a full-sized-domain blocking theorem.

## Verification

Actual local execution of check_joint_prefix_cones.py: 1,720 finite canonical two-block cases, 58,080 split-key inheritance checks and 64 two-representation cases, all passed. These are finite tests of step 4 and step 5, not a cardinal proof. No independent verification.

Source dependencies: classical Erdős–Rado, our earlier finite-arity block canonization, and the precise auxiliary first-difference mechanism in Garti–Hayut–Shelah arXiv:2502.16625v2 (https://arxiv.org/html/2502.16625v2). Upstream PR #8492 and Postprint v0.2 unchanged.