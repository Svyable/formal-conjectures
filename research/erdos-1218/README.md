# Erdős 1218: strong-limit research (2026-11-27)

Research-only branch based on upstream PR [#8492](https://github.com/google-deepmind/formal-conjectures/pull/8492), exact base 53715536c3b358a545b8fd52aa01ab994440597d. No upstream statement or status changes. All infinite arguments below are author-checked candidates, not Lean-verified, independently reviewed, or established novel results.

## Target and provenance

Put β = ω_{ω+1}, κ = ℵ_β, θ = cf(κ) = ℵ_{ω+1}. The corrected question asks under GCH whether κ⁺ ↛ (κ, (4)_ℵ₀)³. Our stronger goal is the same in ZFC. Komjáth's same-cardinal first target κ⁺ is weaker and follows from classical Erdős–Hajnal–Rado results (1965); do not label it a new open conjecture. The September 2026 correction is recorded in the [research index](https://erdosproblems.ai/wiki/problems/set_theory/E1218). Official problem page: https://www.erdosproblems.com/1218 (direct retrieval failed in this session). Related stepping-up question: https://www.erdosproblems.com/1167. Modern related pair-coloring work: https://arxiv.org/abs/2502.16625 (Garti, Hayut, Shelah; not a solution of 1218).

## Reduction to Erdős #1168

A [provability transfer](PROVABILITY_TRANSFER.md) shows that a ZFC proof of the corrected negative triple relation, even assuming GCH only at and above θ, would give a ZFC proof of the unrestricted pair relation in #1168. The argument preserves all subsets of θ while passing to a model in which ℵ_θ is strong limit. The published question assumes global GCH, which already gives the pair relation.

## ZFC partial result

For any infinite μ, well-order the binary cube 2^μ and use lexicographic order as the second order. For lex x<y<z, color 1 iff y precedes both x,z in the well-order. A color-1 quadruple requires its two middle elements to precede one another. A zero homogeneous H splits into points that are lex minima or maxima of their well-order tails. Each part is monotone in the well-order and cannot have size μ⁺: by induction every coordinate of such a monotone μ⁺-sequence eventually stabilizes; regularity of μ⁺ bounds all stabilization stages. Thus |H|≤μ.

If κ is singular and not strong limit, choose cf κ≤μ<κ with 2^μ≥κ. König gives cf(2^μ)>μ≥cf κ, hence 2^μ≥κ⁺. Restriction of the preceding coloring proves κ⁺ ↛ (κ,4)³. With μ=κ it also proves the weaker κ⁺ target without GCH. No novelty asserted.

## Constructed ordinal variant and the remaining endpoint

At the corrected index, the classical pair premise gives an explicit triple coloring on κ⁺ excluding positive monochromatic quadruples and zero sets of order type κ+1. A club interval refinement also excludes endpoint-free κ-sets whose supremum misses a prescribed club. A separate sparse-tree rule tests the two close branches at each split. Its limitation is proved by constructing a zero comb when the positive graph in each child is κ-colorable. [Construction, proofs and finite checks](TERMINAL_AND_SPLIT_LINKS.md).

## Pair premise and its limitation

Under 2^{ℵ_ω}=ℵ_{ω+1}, the classical pair relation θ ↛ (θ,(3)_ℵ₀)² holds (see introduction of Garti–Hayut–Shelah). Partition κ into θ blocks of size <κ. Color within blocks zero and between blocks by the pair witness on θ. A nonzero monochromatic triangle would use three blocks; a zero homogeneous set meets <θ blocks and therefore has size <κ. This proves the pair premise κ ↛ (κ,(3)_ℵ₀)² under the local arithmetic assumption. It does not establish the required triple relation.

For first difference Δ and lex x<y<z, tag a nonzero pair color f({Δ(x,y),Δ(y,z)}) by whether the first difference increases or decreases. A nonzero homogeneous quadruple forces the three consecutive differences to be strictly monotone; the minimum identity for Δ then produces a nonzero f-monochromatic triangle. Zero homogeneous H is equivalent to every D_x(H)={Δ(x,y): y∈H−{x}} being f-zero homogeneous. Merely knowing each D_x has size <κ is insufficient.

The [full-cube classification with auxiliary well-orders](ORDERS_AND_SPARSE_CUBES.md) allows a triple rule to inspect all relative permutations as well as both first differences. Under GCH, even κ initial-type well-orders leave a zero set of size κ whenever positive monochromatic quadruples are excluded. The same note recodes actual meet nodes as first-difference coordinates when the subspace may vary.

## New comb obstruction (ZFC, author proof)

**Theorem.** If κ is singular strong limit and X⊆2^κ has size κ⁺, there is H⊆X of size κ such that for every x∈H, sup D_x(H)<κ.

**Proof.** The set of all proper binary prefixes has cardinal at most κ: for each α<κ its level has size 2^{|α|}<κ. Call a prefix small if at most κ elements of X extend it. Remove all branches through small prefixes, deleting at most κ·κ=κ elements. The remaining Y has size κ⁺, and every prefix of an element of Y has κ⁺ extensions in Y.

Fix p∈Y. Recursively for i<θ choose q_i∈Y and strictly increasing splitting coordinates δ_i=Δ(p,q_i). At stage i the preceding δ_j+1 have supremum <κ by cofinality; the cone of p at that level has κ⁺ extensions, so choose a distinct q_i there. Put Y_i={y∈Y: y extends q_i restricted to δ_i+1}. Each Y_i has size κ⁺, the Y_i are disjoint, and for i<j every cross difference is δ_i.

Choose infinite cardinals μ_i<κ with supremum κ. For every i some level α_i<κ has at least μ_i distinct prefixes of Y_i. Otherwise, restriction to a cofinal sequence of θ levels injects Y_i into a product of θ sets of size ≤μ_i, giving |Y_i|≤μ_i^θ≤2^{μ_i·θ}<κ, a contradiction. Increase α_i beyond δ_i if needed. Choose H_i⊆Y_i of size μ_i with distinct α_i-prefixes.

Then H=⋃_{i<θ} H_i has size κ. For x∈H_i every difference with its own family is <α_i, and every cross-family difference is ≤δ_i. Thus D_x(H)⊆α_i and sup D_x(H)≤α_i<κ. QED.

**Boundary.** This refutes the proposal that sparsifying the cube to κ⁺ branches will force every κ-sized subset to contain a branch with κ many (or cofinally many) splitting coordinates. H is not asserted homogeneous for any given coloring. It does not refute general stepping-up.

## Prefix-sensitive alternative: a sufficient tree-coloring target

Let T be the tree of proper prefixes of X, and write m(x,y) for the common prefix at the first difference. Let F assign natural colors to strictly comparable pairs s⊊t in T. Assume there is no chain s⊊t⊊u for which F(s,t)=F(t,u)=F(s,u)>0.

For lex x<y<z, m(x,y) and m(y,z) are distinct comparable nodes. Give the triple color zero if F of that ordered comparable pair is zero. Otherwise give the pair's nonzero color together with a bit indicating which meet is shorter (encode this countable color set into ω with zero reserved).

**Quadruple gate.** A monochromatic nonzero quadruple x<y<z<w forces the two adjacent-triple orientation bits to agree. The three consecutive meets consequently form a strictly increasing or strictly decreasing prefix chain. The four triple tests include the three comparable pairs of these nodes: for outer meets use m(x,z)=the shorter of m(x,y),m(y,z), and the analogous identity for m(y,w). Thus F has a forbidden monochromatic chain triangle.

**Zero gate.** Put B_x(H)={m(x,y): y∈H−{x}}. H is triple-zero homogeneous iff all comparable pairs inside each B_x(H) are F-zero. Indeed, two distinct meets from x with witnesses y,z determine the two meets in the lex-sorted triple, and conversely the middle element of each lex triple witnesses both meets.

**Remaining sufficient obligation.** Construct F on the proper-prefix tree of some X of size κ⁺, avoiding nonzero monochromatic chain triangles and ensuring that for every H⊆X of size κ there is x∈H and s⊊t in B_x(H) with F(s,t)>0. The level-only construction is the special case F(s,t)=f({len(s),len(t)}). Allowing dependence on prefix content gives genuinely more freedom, but existence of such an F is unproved. This is a sufficient subclass of triple colorings, not an equivalence to the full conjecture.

## Verification ledger

- Classical lex construction and non-strong-limit proof: **Lean-verified** in [LexColouring.lean](LexColouring.lean), with no `sorry` and only the axioms `propext`, `Classical.choice` and `Quot.sound`. The file proves `2^μ ↛ (μ⁺,4)³`, the same-first-target variant in ZFC, and the corrected relation at `β = ω_{ω+1}` whenever `ℵ_β` is not a strong limit. Lean checks `example`s linking these to the repository statements. Run `lake env lean research/erdos-1218/LexColouring.lean`.
- Block inflation: written proof; novelty not assessed.
- Comb obstruction and tree-coloring reduction: written proofs; independent review and Lean formalization pending.
- Finite regression on depth-three full binary tree: exhaustive test of 59,049 three-color assignments on ten comparable pairs; 43,681 satisfy chain gate, none gives a nonzero monochromatic quadruple; 8,424 of 15,368 rejected assignments do give one. All 256 leaf subsets satisfy equality of the triple-tested and branch-tested comparable pair sets.
- Finite results do not validate the infinite-cardinal arguments.
- No claim that corrected 1218 or the strong-limit case is solved. No modification to the upstream PR.
