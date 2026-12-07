# List-valued extension bases and stationary finite-reuse obstruction

2026-12-07. Paper-level ZFC implications from the small-domain stick property, which the previous construction obtains under local SCH. No independent review, Lean verification or priority claim. The corrected GCH problem remains open. This note extends SMALL_DOMAIN_STICK_TRANSFER.md, FULL_GATE_MATRIX_AND_EXTENSION_BASIS.md and ACTIVATION_AND_APPROXIMATE_BASES.md.

## 1. Setup

Let mu=aleph_omega, t=mu^+, and let g:[t]^2 -> omega be the pair coloring from SMALL_DOMAIN_STICK_TRANSFER.md, assuming 2^mu=t. Use g for both endpoint gates (this is an intentional restriction of the full matrix criterion). In particular g has no positive monochromatic triangle, no t-sized zero set, and has the following small-domain blocking property SB:

For every family D of mu pairwise disjoint nonempty g-zero sets with sizes uniformly bounded by some nu<mu, there is b_D<t such that for each z>=b_D, some A in D lies below z and g(x,z)>0 for every x in A.

Suppose M=(m_ij:i<=j<t) is a hostile full matrix, with separated bounded g-zero rows R_i and g-zero columns as in FULL_GATE_MATRIX_AND_EXTENSION_BASIS.md. Extra safe gates are allowed but not used in the following implications. In particular m_ll tends to t, and g(m_il,m_ll)=0 for i<l since the labels in different rows are distinct.

## 2. Maximal disagreement with bounded lists

**Theorem 1.** Fix J in [t]^mu. For each i in J choose a nonempty list L_i subset R_i, with sup_{i in J}|L_i|<mu. Then for all sufficiently late columns l,

    |{i in J : m_il notin L_i}| = mu.

Proof. Partition J into mu disjoint pieces J_a, each of size mu. For each a the lists (L_i:i in J_a) form a family of mu disjoint nonempty zero sets because the rows are separated and g-zero. Apply SB to each family. The supremum of the resulting mu bounds is below t by regularity. For l>sup J with m_ll above that supremum, SB supplies one index i in each J_a for which every element of L_i is positive adjacent to m_ll. Since m_il is zero adjacent to m_ll, it is outside L_i. The chosen indices are distinct; there are mu of them. QED.

Empty lists can be replaced by singletons from the corresponding rows, proving the same conclusion for lists that may be empty. If a uniform width bound holds only on a subset J' of J of size mu, the same proof on J' gives maximal disagreement there.

This improves the fixed-reference maximal disagreement lemma for this particular stick coloring: a list of bounded width may specify multiple allowed values per coordinate, with independent choices across coordinates. It is not a result from EB alone.

**Corollary 1.** For any unbounded set C of columns and any fixed J of mu rows, for each nu<mu fewer than mu indices i in J satisfy |{m_il:l in C, l>sup J}|<=nu.

Otherwise restrict to mu such indices and use the displayed value sets as lists; every sufficiently late column in C belongs to all lists, contrary to Theorem 1. In fact for each C and each nu there are fewer than mu such rows on the entire t: otherwise choose mu rows from them, discard the bounded initial part of C, and apply the same argument (the rowwise range is defined using all l in C with l>i). Consequently for each unbounded C all sufficiently late rows have range exactly mu on C. Indeed the countably many possible bounds mu_n cofinal in mu each have fewer than mu exceptional rows; their union has size <=mu<t and is bounded in t. The range is at most mu because every R_i is g-zero and has size <t.

## 3. A list-valued extension-basis criterion

For a separated t-row system of bounded g-zero domains S_i, let a bounded-width list profile on J in [t]^mu be a family of nonempty lists L_i subset S_i with a common bound nu<mu. Say a transversal h is almost carried by this profile if |{i:h(i) notin L_i}|<mu.

**Theorem 2 (sufficient criterion).** Suppose every separated t-row system admits J in [t]^mu and a family B of at most mu bounded-width list profiles on J such that every extendable zero trace at a sufficiently late terminal z contains some g-zero transversal h almost carried by a member of B. Then the uniform two-ended lift with g at both endpoints succeeds (additional safe gates optional).

Proof. For each profile partition J into mu pieces of size mu and use SB on the lists within each piece. Take the supremum of the at most mu*mu=mu bounds over all profiles. Above this bound, a terminal z must be positive adjacent to every member of some list in each piece for each profile. Every transversal inside its zero trace thus misses each profile on mu coordinates, contradiction to the assumed extension-basis condition. In a hostile matrix, the diagonal m_ll gives exactly such an extendable trace on J for sufficiently late l, by column zero-homogeneity. Apply the full matrix equivalence. QED.

Profiles may have different width bounds. Width one recovers an approximate-reference version (intersect reference values with S_i and replace empties by arbitrary singletons). This list notion is genuinely more expressive as a pure covering device: even one width-two profile cannot in general be simulated by mu single-valued references modulo fewer than mu errors. For proof, put two distinct labels in each of mu rows and consider every binary choice function on them. Given <=mu reference functions, allocate disjoint subsets of mu rows, each of size mu, one to each reference, and choose on each allocated subset a label different from that reference value. The resulting choice differs from every reference on mu coordinates. This is a combinatorial separation of covering notions, not a constructed g-zero trace family and not a strict separation of the two sufficient hypotheses for actual auxiliary graphs.

## 4. Stationary obstruction to finite predecessor reuse

**Theorem 3.** Fix J in [t]^mu. There is a club C_J subset t such that whenever l in C_J and F is a nonempty finite set of earlier column indices, all above sup J, then

    |{i in J : m_il notin {m_ij : j in F}}| = mu.

Proof. Each fixed finite F defines a width-|F| list profile on J. By Theorem 1 choose b_F<t above which every column misses this profile on mu rows. For alpha<t put H(alpha)=sup({b_F+1 : F finite nonempty subset alpha, min F>sup J} union {sup J+1}). There are at most max(aleph_0,|alpha|)<=mu such F, so H(alpha)<t. The set of limit closure points l with H(alpha)<l for all alpha<l is club in regular t. At such l any eligible finite F subset l is contained in an alpha<l and b_F<l. QED.

Hence no safe gate system that forces almost-everywhere reuse from finitely many previous columns on a fixed mu-sized set of rows for stationarily many l can admit a hostile matrix. Unlike the fixed-column activation criterion, the predecessors can vary with l and the chosen predecessor can vary with the row. It is sufficient to force such reuse; we do not construct gates doing so.

More generally choose for each alpha<t any family of at most mu subsets F of alpha, each of size <mu, with min F>sup J when nonempty. The same closure argument applies simultaneously to all these prescribed predecessor groups. The lists have width <=|F|<mu. This covers countable reuse when the countable generator sets are captured by the prescribed families, not arbitrary countable subsets of an initial segment of cardinality mu.

If (J_eta:eta<t) is a prescribed sequence of mu-row sets, diagonal intersection of the clubs gives one club on which the conclusions hold for every eta<l simultaneously. Under 2^mu=t, |[t]^mu|=t, so this can index every such row set, but the condition eta<l cannot be dropped.

## 5. Exact barrier to the naive countable upgrade

Assume mu is strong limit with cf(mu)=omega and 2^mu=mu^+. Then mu^omega=mu^+ (König gives >mu; the upper bound follows from 2^mu). There are mu^+ countably infinite subsets of mu: the number of enumerations of each countable set is at most 2^aleph_0<mu, so fewer sets would imply at most mu countable sequences. Each set of size <mu contains fewer than mu countable subsets by strong limit. A family of <=mu small subsets of mu can therefore cover at most mu countable subsets by containment.

Thus at an initial segment of cardinality mu one cannot cover all countable generator sets by <=mu small predecessor groups, as in the proof of Theorem 3. This is a barrier to that proof technique, not a counterexample to the unrestricted countable-reuse conclusion. Each fixed countable predecessor set individually satisfies Theorem 1.

## 6. Concrete next obligations

- Construct safe gates enforcing stationary finite predecessor reuse, or prove the list-basis criterion for a specially designed SB coloring.
- At the critical countable boundary, exploit additional PCF or guessing structure of actual matrix columns rather than attempting to cover all countable subsets of mu by small predecessor groups.
- Independently review the inherited small-domain stick property and these new written arguments. No Lean declarations or official conjecture statuses changed; no claim of resolution.

References: SMALL_DOMAIN_STICK_TRANSFER.md (including its imported Garti–Hayut–Shelah free-transversal lemma, https://arxiv.org/abs/2502.16625); FULL_GATE_MATRIX_AND_EXTENSION_BASIS.md; ACTIVATION_AND_APPROXIMATE_BASES.md; https://www.erdosproblems.com/1218.
