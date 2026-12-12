# Single-insertion matching rigidity

Written proof, not Lean-certified. No HZ inverse theorem, matched size, or hypothesis on the total number of insertions is needed.

## Statement

Let D ⊂ {0,...,v−1} be a perfect cyclic difference set, m=|D|, v=m²−m+1. Let B be an integer Sidon set in the same interval and suppose x ∈ B∖D. Write d=|D∖B|. For half-open real intervals I ⊆ [0,v), set Δ=max (or supremum) | |D∩I|−m|I|/v |. Then

    d ≥ m/72 − 7Δ/9.

In particular, as m→∞, d ≥ (1/72−o(1))m. This rules out any nonempty insertion into a Singer core after o(m) deletions, independent of |B|. It does not rule out arbitrary near-extremal Sidon sets.

## Proof

For every y∈D the nonzero residue x−y determines a unique ordered pair (u,w)∈D² with u−w=x−y mod v. Thus x+w=y+u mod v. Swapping y and u preserves w and by uniqueness yields an involution y↔u, allowing loops. The witness w is constant on each orbit and distinct across orbits: unordered modular sums of D are unique, since equality of two such sums reduces to equality of two nonzero ordered differences unless the pairs already agree as multisets. Also w differs from y and u (otherwise x∈D). Every witness has at most two preimages y.

Call an orbit intact when y,u,w all belong to B. Each deleted mark spoils at most one endpoint orbit and at most one witness orbit, hence at most four vertices. There are at least m−4d intact vertices.

For an intact orbit, x+w=y+u as integers is impossible by integer Sidon uniqueness of unordered sums (including repeated summands). Consequently exactly one of the following holds:
* y+u=x+w+v, forcing y,u>x;
* y+u=x+w−v, forcing y,u<x.

Define g(y)=2y−x−v for y>x and g(y)=x−2y for y<x. In both cases |g(y)|≤v. On an intact orbit the average of g is respectively w or v−w (also for singleton orbits). In particular the average is nonnegative.

The two extreme witness intervals [0,v/8) and (7v/8,v) contain together at most m/4+2Δ marks (the bound for open ends follows by limits of half-open intervals). At most m/2+4Δ vertices have such a witness, since at most two vertices share a witness. Every other intact orbit has mean g≥v/8. Hence

    Σ_D g ≥ (v/8)(m/2−4d−4Δ) −4dv
          = v(m/16−(9/2)d−Δ/2).

The lower bound still holds if the count estimate is negative, because intact orbit means are nonnegative.

On each side of x, the uniform-density integral of g is zero. Partial summation against the signed measure D minus uniform density bounds the sum on the right by 3(v−x)Δ in absolute value: the endpoint value is v−x and the total variation is 2(v−x); the same argument bounds the left by 3xΔ. The two bounds combine to |Σ_D g|≤3vΔ. Comparing gives the displayed inequality.

## Uniform distribution

For every nontrivial character χ of Z_v, perfect difference coverage gives |Σ_D χ|²=m+Σ_{r≠0}χ(r)=m−1. Fourier expansion of an interval indicator, with geometric series bound |hat(1_I)(k)|≤min(|I|,1/|sin(πk/v)|), implies Δ=O(√m log v+1)=o(m); the +1 accommodates arbitrary real endpoints. This proves the asymptotic conclusion.

## Consequence for the prior attack

The insertion hypothesis alone is far stronger than the earlier critical-scale collision route. Combining it with any independently established endpoint inverse theorem requiring an insertion (e.g. via an endpoint mass exceeding the original Singer concentration bound) rules out o(m)-deletion repairs in that inverse regime. The HZ endpoint transfer is still open; no full Erdős #30 solution is asserted.

## Validation / limitations

Finite Python checks on one perfect set at each q=2,3,4,5,7, all cyclic translates and all x outside each translate, verified involution, witness uniqueness, wrap alternatives, and g-orbit identity (4049 cases total). Some small configurations have zero integer-conflict vertices, consistent with the discrepancy correction. No Lean compilation, independent review, or novelty check. The analytical proof rather than small-size enumeration supplies the asymptotic claim.
