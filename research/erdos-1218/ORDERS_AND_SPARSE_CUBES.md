# First differences with auxiliary well-orders

Let $\kappa$ be singular strong limit, $\theta=\operatorname{cf}(\kappa)$, and $r<\kappa$ infinite. On the full binary cube $X={}^\kappa 2$ write $N=2^\kappa$ for its cardinality. Give $X$ any family of fewer than $\operatorname{cf}(N)$ well-orders, each of order type the initial ordinal $N$. This permits $\kappa$ many orders by König's theorem. For lexicographically increasing $x,y,z$, allow the triple color to be **any** function of

- the two first differences $\Delta(x,y),\Delta(y,z)$, and
- the relative permutation of the three vertices in each auxiliary order.

There are $r$ available nonzero colors and a distinguished zero. The rule may inspect the entire vector of permutations at once.

**Theorem.** A coloring of this form with no zero set of size $\kappa$ and no positive monochromatic quadruple exists exactly when $\theta\le 2^r$. In particular, under GCH at corrected #1218, even $\kappa$ auxiliary well-orders of order type $\kappa^+$ do not make this full-cube construction work with countably many colors.

## Realizing the same permutations in all orders

Every bounded binary prefix has $N$ extensions in $X$. Suppose we have at most $\kappa$ pairwise incompatible bounded prefixes and have well-ordered them in any desired sequence. We can select one extension per prefix so that the extensions occur in that sequence in every auxiliary order. At each step exclude the initial segment through each previously chosen point in each order. Each such segment has size less than $N$. The number of segments is less than $\operatorname{cf}(N)$, since both the number of orders and $\kappa$ are below this cofinality. Their union has size less than $N$. Choose a remaining extension of the current prefix. The argument also works for prefixes in a subspace if each required cone has $N$ points there.

## Proof of the theorem

Fix the permutation vector in which every auxiliary order reverses lexicographic order on the three inputs. Substituting it into the given rule produces an ordinary two-variable rule $\Phi(a,b)$ on distinct first differences. Assume the original coloring excludes every positive monochromatic quadruple.

For any four branches take their prefixes at a common bounded length beyond all six first differences. They are incompatible. Select replacements from these cones in reverse lexicographic sequence by the selection lemma. All six first differences and the lexicographic order are preserved, and the original coloring on the replacements agrees on **all four faces** with the $\Phi$-coloring of the original four branches. Thus the latter coloring excludes positive monochromatic quadruples throughout the full cube.

Suppose $\theta>2^r$. The **sparse comb** in the necessity proof of the [first-difference classification](DELTA_CLASSIFICATION.md#sparse-comb) gives a $\Phi$-zero family $H$ of size $\kappa$ in which every support consists of exactly two coordinates. Both features of that proof matter here:

1. On two-element supports $\{a,b\}$, $a<b$, reverse lexicographic order of the binary branches is ordinary lexicographic order of the increasing pairs $(a,b)$. This is a well-order, so we can use it as the selection sequence even at singular $\kappa$.
2. The prefix through the second support coordinate isolates each member within $H$. Two such prefixes are incompatible: if one extended the other, the longer one would already contain both ones of the shorter and the supports would coincide.

Apply the selection lemma to these isolating prefixes in that well-order. For every pair the replacements retain its first difference and lexicographic comparison. Every auxiliary order reverses lex on the replacements, so all original triple colors on this $\kappa$-sized set are the corresponding $\Phi$-colors, hence zero. This contradicts zero avoidance. For $\theta\le 2^r$, use the sufficiency construction in the same classification and ignore the orders. This proves both directions.

This excludes joint rules involving arbitrary permutation tests, including rules whose individual tests do not themselves exclude a positive quadruple. It leaves open rules reading absolute ordinal ranks, extra information from the branches, and cubes whose required cones are small. The order-type hypothesis controls initial segments in the selection lemma.

## A reduction for the remaining sparse-cube case

There is a reason to retain the quantifier over sparse subspaces. At a singular strong limit, any rule on **the actual two adjacent meet nodes** of a lexicographic triple, on any $Y\subseteq{}^\kappa 2$, is isomorphic to a first-difference rule on some other subspace of the same cube.

Indeed, enumerate the proper prefix nodes of $Y$ by increasing length, well-ordering each level in its initial cardinal order type. Every node has fewer than $\kappa$ predecessors in this enumeration: for length $\alpha$ there are at most $\max(\aleph_0,|\alpha|)2^{|\alpha|}<\kappa$ nodes through that level. Let $e(s)<\kappa$ be the enumeration index. For a branch $x$, put a one at coordinate $e(s)$ of $j(x)$ exactly when $s$ is a prefix of $x$ and the next bit of $x$ is one. Set all other bits to zero.

For distinct $x,y$ with meet $s$, the encodings agree at every earlier level. At the level of $s$ they both give zero at the other nodes. At $e(s)$ they record their different next bits. Hence
$$\Delta(j(x),j(y))=e(s)$$
and $j$ preserves lexicographic order. A rule on ordered adjacent meets now gives a rule on the corresponding two indices, assigning arbitrary values on unused inputs. All triple colors are preserved in both directions by the bijection onto $j[Y]$. For a symmetric chain-pair rule with no positive monochromatic chain triangle, extending the coordinate pair rule by zero on unused or incomparable nodes also preserves the global nonzero triangle exclusion: three pairwise comparable nodes form a chain.

Conversely a rule on lengths already is a rule on meet nodes. Thus, **when the subspace can be chosen**, existence for prefix-dependent rules is equivalent to existence for ordered first-difference rules. The coding need not preserve prefix density; for example, branches in its image cannot have ones at coordinates of two incompatible nodes. The full-cube obstruction above therefore leaves exactly this change of representation available to the prefix approach. Neither result supplies a witness for #1218.

## Verification

The companion [finite check](check_ordered_cubes.py) compares each triple's sufficient input data on the two sides of the replacements and of the node encoding. It also checks the isolating-prefix and well-order formulas on two-element supports. These are checks of the local identities. The cardinal bounds and the sparse comb use the written proofs. Independent review, formal verification, and historical priority remain open.
