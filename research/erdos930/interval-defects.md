# Erdős #930 — detecting a defect in an interval

**Status.** Written deduction from Erdős and Selfridge, with a finite check. Lean verification and any claim of novelty remain open.

[Problem and exact hypotheses](https://github.com/google-deepmind/formal-conjectures/blob/eba4bb653e77d345ced35adab1a25d20ca460701/FormalConjectures/ErdosProblems/930.lean). The target asks for a length threshold depending only on the number of disjoint intervals that rules out a perfect power. The input below is Theorem 2 of P. Erdős and J. L. Selfridge, *The product of consecutive integers is never a power*, Illinois J. Math. 19 (1975), 292–301, recorded as `erdos_930.variants.consecutive_strong` in the linked file. The argument uses its mathematical statement. No formal proof dependency has been imported.

## Test any comparison interval

Let $A$ be a finite set of positive integers with $\prod_{a\in A}a$ an $\ell$-th power, $\ell\ge2$. Let $J=[b-L+1,b]$ be an integer interval with $L\ge3$ and $b$ at least the smallest prime $\ge L$.

Then some prime $p\ge L$ divides a unique $u\in J$ and satisfies

$$
\sum_{x\in J\setminus A} v_p(x)-\sum_{x\in A\setminus J}v_p(x)
\equiv v_p(u) \not\equiv 0\pmod\ell .
$$

In particular there is an $x\in A\triangle J$ with $\ell\nmid v_p(x)$.

**Proof.** Apply Theorem 2 to $J$. Its witness $p$ occurs in exactly one member because distinct members differ by less than $p$. The signed difference on the left is the valuation of the interval product minus the valuation of the retained product. The latter vanishes modulo $\ell$. If every term in the difference vanished modulo $\ell$, the displayed congruence would be impossible.

## Consequences for any number of blocks

- If every member of $A\setminus J$ has all prime factors below $L$, the unique multiple $u$ must be missing from $A$. Otherwise its entire nonzero residue would survive in the product of $A$.
- Take $J$ to be the full hull. Every admissible hull of a perfect-power union must have a missing integer with a prime factor at least its length, to exponent nonzero modulo $\ell$. For example, $[114,119]\cup[121,123]$ has hull length ten and the only gap is $120=2^3\cdot3\cdot5$. This excludes every exponent, even though the hull contains no prime.
- Take $J$ to be the last block. If its length exceeds every preceding retained element and the endpoint condition holds, a perfect power is impossible. There are no missing integers in this block.

**Remaining gap.** One large prime can account for many successive choices of $J$. The argument supplies no uniform bound on that reuse. Even a very long hull can have gaps with large prime factors. This leaves the unrestricted threshold problem open.

## Finite check

Python with SymPy tested 46,847 eligible triples of a nonempty set, exponent, and comparison interval in the ranges below. All passed the symmetric difference test. This checks a consequence of the congruence.

```python
from collections import Counter
from sympy import factorint, nextprime

n = 15
f = {x:Counter(factorint(x)) for x in range(1,n+1)}
eligible = [(set(range(b-L+1,b+1)),L)
            for L in range(3,n+1)
            for b in range(nextprime(L-1),n+1)]
tests = 0
for mask in range(1,1<<n):
    A = {i+1 for i in range(n) if mask>>i&1}
    e = sum((f[x] for x in A),Counter())
    for k in range(2,11):
        if any(v%k for v in e.values()):
            continue
        for J,L in eligible:
            tests += 1
            assert any(sum(f[x][p] for x in J)%k and
                       any(f[x][p]%k for x in A^J)
                       for p in range(L,n+1))
print(tests)
```
