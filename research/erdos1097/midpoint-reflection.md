# Erdős #1097 — a finite bound from reflecting progressions

**Status.** Written proof and finite tests only. No Lean verification or priority claim. The [upstream statement and references](https://github.com/google-deepmind/formal-conjectures/blob/eba4bb653e77d345ced35adab1a25d20ca460701/FormalConjectures/ErdosProblems/1097.lean) record the negative answer to the original $O(n^{3/2})$ question. This note bounds the count in terms of the busiest midpoint. Its quadratic corollary gives no improvement to known asymptotic exponents.

## Count the positive steps

Let $A$ consist of $n\ge1$ integers. Let $m$ be the number of distinct positive steps of increasing three-term progressions, $T$ the number of those progressions, and $r$ the maximum number centered at one element of $A$. Then

$$
m\le r(n-r-1),\qquad
2m\le (n-1)r-3r^2+\binom n2.
$$

The signed nonzero count in the upstream definition is $2m$ by reversal. For the empty set the count is zero.

**First inequality.** At the $i$-th smallest mark, each centered progression uses a different left endpoint and a different right endpoint. Thus

$$
m\le T\le\sum_{i=1}^n\min(i-1,n-i,r)=r(n-r-1).
$$

For the last equality count the $n-2j$ possible centers with at least $j$ marks on each side, for $1\le j\le r$.

**Second inequality.** Choose a maximizing center $c$ and let $B=A\cap(2c-A)$. Each of the $r$ centered progressions contributes two distinct reflected marks, so $|B|=2r+1$.

Select one increasing progression for each positive step. Every selected progression $(a,b,d)$ uses the pairs $\{a,b\}$ and $\{b,d\}$. All $2m$ pairs are distinct because a pair determines its positive difference. Each selected progression meeting $A\setminus B$ uses at least one pair outside the pairs of $B$. At most $\binom n2-\binom{2r+1}2$ selections do so.

Among selections contained in $B$, at most $r$ center at $c$. Reflect every other such progression to $(2c-d,2c-b,2c-a)$. The new progression is in $A$ and has the same step but a different center. It was therefore unselected. Reflection is injective, so at most $T-m$ selections remain in this case. Adding the three bounds gives

$$
m\le\binom n2-\binom{2r+1}2+r+T-m.
$$

Substitution of the first bound on $T$ proves the claim.

## Eliminate the midpoint parameter

Write $x=r/n$. Then $0\le x\le 1/2$ and

$$
m/n^2\le\min\left(x-x^2,\frac{x-3x^2+1/2}{2}\right)\le\sqrt3-3/2.
$$

The first function increases up to $x_0=(\sqrt3-1)/2$. The second decreases from $x_0$ to $1/2$. Both take the stated value at $x_0$. Hence the signed count is at most $(2\sqrt3-3)n^2$.

**Remaining gap.** A single reflection only counts one extra witness per selected step. A better exponent would require more control, for example a lower bound on the number of different unselected witnesses obtained across many centers.

## Finite check

The following Python check passed for all 32,767 nonempty subsets of $\{0,\ldots,14\}$.

```python
from itertools import combinations
for n in range(1, 16):
    for A in combinations(range(15), n):
        S = set(A)
        steps = [[x-y for y in A if y < x and 2*x-y in S] for x in A]
        r = max(map(len, steps))
        m = len(set().union(*map(set, steps)))
        assert m <= r*(n-r-1)
        assert 2*m <= (n-1)*r - 3*r*r + n*(n-1)//2
```
