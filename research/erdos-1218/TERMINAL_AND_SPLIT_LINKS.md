# A triple coloring with zero target κ+1 and a test for removing the endpoint

Let $\kappa$ be singular strong limit, $\theta=\operatorname{cf}(\kappa)$ and $\lambda=\kappa^+$. For an infinite cardinal $u$, let $P(u)$ mean $u\nrightarrow(u,(3)_\omega)^2$. The corrected #1218 has $\theta=\aleph_{\omega+1}$ and asks under GCH for a countable coloring of triples from $\lambda$ with no positive monochromatic quadruple and no zero set of cardinality $\kappa$. Below, $\kappa+1$ is **ordinal** addition. Its final point matters even though its cardinality is $\kappa$.

## 1. An explicit construction on the full successor

**Theorem.** In ZFC, for every singular strong limit $\kappa$,
$$
P(\theta)\quad\Longleftrightarrow\quad
\kappa^+\nrightarrow(\kappa+1,(4)_\omega)^3
$$
where the first target on the right is an order type. In the published GCH setting the premise holds by the classical pair theorem. At this index the local assumption $2^{\aleph_\omega}=\aleph_{\omega+1}$ already gives the pair premise.

Here is the coloring. Take $g$ witnessing $P(\kappa)$ by [block inflation from $P(\theta)$](NECESSARY_PAIR_RELATION.md), and an injection $e_z:z\to\kappa$ for each $z<\lambda$. For $x<y<z$ put
$$
c(x,y,z)=g(\{e_z(x),e_z(y)\}).
$$
Three faces of a quadruple contain its largest point. A common positive color on these three faces would be a positive monochromatic triangle in $g$. A set of type $\kappa+1$ has a largest point $z$ with $\kappa$ predecessors in the set. Their $e_z$-images have size $\kappa$, hence some pair has positive $g$-color. Adjoining $z$ realizes that color. Thus every zero set of size at least $\kappa$ must have order type exactly $\kappa$.

For the converse start with any witness to the ordinal triple relation. The [end-homogeneous extraction](NECESSARY_PAIR_RELATION.md) gives increasing points $(x_i:i\le\kappa)$ whose triple color on indices $i<j<l<\kappa$ equals the color using terminal $x_\kappa$ instead of $x_l$. Set $f(i,j)=c(x_i,x_j,x_\kappa)$. A positive monochromatic triangle of $f$ gives a forbidden quadruple. If $I\subseteq\kappa$ of size $\kappa$ is $f$-zero, the representatives indexed by $I$ **together with** $x_\kappa$ are triple-zero of order type $\kappa+1$. This proves $P(\kappa)$; the [block canonization proof](NECESSARY_PAIR_RELATION.md) gives $P(\theta)$.

## 2. Moving some endpoint-free sets into reach

Assume $P(\theta)$. Fix a club $C\subseteq\lambda$ containing $0$ and partition $\lambda$ into half-open intervals between successive members of $C$. Inject each interval into $\kappa$. Write $v(x)$ for its local index, allowing indices to be reused across intervals. Extend $g$ by zero on the diagonal. Add a second test on $x<y<z$ with value $g(v(x),v(y))$. Give positive results from the two tests disjoint tags and return the first positive result, or zero.

The second test excludes a positive monochromatic quadruple by inspecting the three pairs on its first three points, each occurring as the first two vertices of a face. On an endpoint-free zero set $H$ of size $\kappa$, every pair of points in $H$ has a later third point. Hence $g$ is zero on $v[H]$ and $|v[H]|<\kappa$. Each interval then contains at most $|v[H]|$ points of $H$. It follows by cardinal multiplication that $H$ meets $\kappa$ distinct intervals. Taking one representative per occupied interval gives a zero subset of size $\kappa$ with the same supremum. This supremum $\delta$ is a limit of members of $C$, belongs to $C$, and has cofinality $\theta$ since $H$ has order type $\kappa$.

This also gives a criterion for finishing #1218 under its pair premise. For a countable coloring $d$ excluding positive monochromatic quadruples, form the set of suprema of its zero subsets of order type $\kappa$. If this set is nonstationary in $\lambda$, choose $C$ disjoint from it (adjoin $0$ if needed). Combine $d$ and the two tests with disjoint positive tags. Every surviving zero $\kappa$-set would have supremum both in $C$ and in the recorded set, a contradiction. Conversely a full witness has an empty set of such suprema. Thus it suffices to construct one quadruple-safe coloring for which the exceptional suprema miss a club. No such coloring at the target is produced here.

## 3. A sparse-tree construction using the close pair

Identify the vertices with any $X\subseteq{}^\kappa2$ of size $\lambda$, keeping a separate well-order of type $\lambda$ for the preceding tests. At every proper prefix $s$ and bit $b$ choose a countable pair coloring $h_{s,b}$ on the branches extending $s$ followed by $b$, with no positive monochromatic triangle. At the first split of a triple there are two branches $u,v$ on side $b$ and one on the other side. Return zero if $h_{s,b}(u,v)=0$; otherwise return $(b,h_{s,b}(u,v))$. The coloring may inspect both entire branches of the close pair.

For a quadruple the first split is either two against two, giving different side tags among its faces, or three against one. In the latter case the three faces containing the singleton test all three pairs of the other side in a single $h_{s,b}$. They cannot agree positively. Also, a set $H$ is zero exactly when, at every split occupied on both sides, both child sections of $H$ are zero for their respective pair colorings. Any pair in either section can be tested with any point from the opposite side.

For example, assign a front (a family of incomparable prefixes meeting every branch of that child) to each child, and give its nodes distinct indices in $\kappa$. Pull $g$ back along the map taking a branch to its front index. This detects **every** $H$ meeting $\kappa$ members of the assigned front in one child while occupying the opposite child. The tests at all nodes reuse the same countable palette. The three tests of sections 1–3 can also be combined by disjoint tags.

## 4. What the sparse-tree construction still misses

**Theorem (ZFC).** Suppose the union of the positive edge classes of each $h_{s,b}$ has a proper vertex coloring into $\kappa$. Then the split rule alone has a zero subset of size $\kappa$ in every $Y\subseteq X$ of size $\lambda$. This applies to the front construction and to arbitrary, possibly discontinuous, local label maps into $\kappa$ on which equal labels force zero.

Write $p_{s,b}$ for the proper label maps. There are at most $\kappa$ nodes since $\kappa$ is strong limit. For each prefix cone and each prescription of fewer than $\theta$ equalities $p_{s,b}(x)=a$ consider the subset of $Y$ satisfying them and lying in that cone. Each equality requires $x$ to be in the stated child. There are only $\kappa$ such specifications: $\kappa^{<\theta}=\kappa$ because fewer than $\theta$ ordinals below $\kappa$ are bounded there, and strong limit bounds the number of functions into each bounded initial segment. Delete the union of the specified sets of size at most $\kappa$. In the remaining $Y^*$ every realized specification has $\lambda$ realizations.

Fix a branch $p\in Y^*$. Recursively for $i<\theta$ choose $q_i\in Y^*$ distinct from $p$, agreeing with $p$ on a prefix past all earlier splits and on the labels in all previously recorded spine children. These are fewer than $\theta$ constraints, satisfied by $p$. Let $s_i$ be the meet of $q_i,p$. Record the label of $p$ in its child at $s_i$. On the opposite child take the cone through $q_i$ just past $s_i$, with all previous spine labels prescribed as for $p$ and the new offshoot label prescribed as for $q_i$. This has $\lambda$ realizations. Call this set $Y_i$. The $Y_i$ are disjoint.

Choose infinite $m_i$ cofinal in $\kappa$, with $m_i\ge\aleph_0$. In each $Y_i$ take a zero set $H_i$ of size $m_i$ for the split rule. Indeed the Erdős–Rado triple bound $(2^{2^{m_i}})^+\to(m_i^+)^3_{m_i}$ fits below $\kappa$; a positive homogeneous set of four is excluded. For a triple from more than one $H_i$, consider its earliest occupied block $i$. If it occurs twice, the two close points share the offshoot label. If it occurs once, the two later points share the prescribed spine label. In both cases the split is $s_i$ and the triple is zero. Thus $\bigcup_iH_i$ is zero and has size $\kappa$.

Consequently any successful split rule of this form needs a child whose positive-edge graph on the restricted branches has chromatic number $\kappa^+$, in every $\lambda$-sized restriction. High chromatic number alone does not give the detection property in section 3.

**A failure of arbitrary coordination.** Take any split family as in the theorem and use the block-inflated $g$ from section 1. Thin its zero set to order type $\kappa$ in the auxiliary well-order, calling it $H$. For each $z\in H$, its predecessors within $H$ have size $<\kappa$. Map them into one inflation block large enough to hold them; all pairs inside that block have color zero. Extend to an injection of all of $z$ using the $\kappa$ available indices outside the block. Other terminals are arbitrary. This legitimate choice of charts makes $H$ zero for **both** the terminal and split tests. It explains why proving the two tests safe and combining them does not automatically remove the endpoint. It leaves specially coordinated charts and higher-chromatic split families open.

## Dependencies and verification

The ordinal equivalence specializes the classical partition-tree method and uses the branch's cofinality transfer. The sparse argument adapts the [earlier pruning proof](PCF_TREE_COORDINATION.md) to vertex labels on whole branches in each child. No claim of historical novelty or independent verification. The accompanying [exhaustive finite checker](check_terminal_split.py) covers the terminal lift, both four-branch shapes, their tagged combination, and an endpoint-free example for the combined rules. It does not test the infinite-cardinal theorems.

- [Corrected #1218](https://erdosproblems.ai/wiki/problems/set_theory/E1218)
- [Garti, Hayut and Shelah, Theorem 0.1 and Question 0.2](https://arxiv.org/html/2502.16625v2)
- [Erdős, Hajnal and Rado, Partition relations for cardinal numbers](https://users.renyi.hu/~p_erdos/1965-14.pdf)
