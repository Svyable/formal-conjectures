#!/usr/bin/env python3
"""E930 Batch 1 — parity-search reproduction.

Claim to reproduce: exact parity search through endpoint 2000 found no
disjoint square collision with both lengths >= 5.

Definitions (stated explicitly; the claim as received did not spell them out):
- A block is an interval [a, b] of consecutive positive integers, length = b - a + 1.
- Endpoint bound: b <= 2000.
- Two blocks collide (square collision) iff the product of all integers in
  both blocks is a perfect square.
- Blocks are disjoint as sets.
- Parity method: for an integer n, let ker(n) be its squarefree kernel
  (product of primes dividing n to odd exponent). A product over a set S is
  a square iff XOR (symmetric difference) of ker over S is empty, i.e. the
  parity vector of prime exponents is zero. For two disjoint blocks B1, B2:
  prod(B1)*prod(B2) is a square iff ker-prod(B1) == ker-prod(B2), where
  ker-prod(B) = product of primes occurring to odd total exponent in B
  (equivalently the squarefree part of prod(B)).
- Prefix parity: P(n) = ker-prod of {1..n} = XOR of ker(i) for i <= n.
  ker-prod([a,b]) = P(b) XOR P(a-1) (symmetric difference), since ker is a
  squarefree integer and XOR = multiply/divide by gcd^2 (symmetric difference).
  Represented as Python ints with bit i = prime i (primes <= 2000).

Search: enumerate every interval [a,b], 1 <= a <= b <= 2000, length >= 5;
group by ker-prod; report any group containing two disjoint intervals.
Also verify the regression witness [8,14] x [63,66] = 17297280^2.
"""
import math
from collections import defaultdict

N = 2000

# sieve smallest prime factor
spf = list(range(N + 1))
for i in range(2, int(N ** 0.5) + 1):
    if spf[i] == i:
        for j in range(i * i, N + 1, i):
            if spf[j] == j:
                spf[j] = i

primes = [p for p in range(2, N + 1) if spf[p] == p]
pidx = {p: i for i, p in enumerate(primes)}

def ker(n):
    """Squarefree kernel of n as a bitmask over primes."""
    m = 0
    while n > 1:
        p = spf[n]
        e = 0
        while n % p == 0:
            n //= p
            e ^= 1  # only parity matters
        if e:
            m |= 1 << pidx[p]
    return m

# prefix parity P(n) = XOR_{i<=n} ker(i)
P = [0] * (N + 1)
acc = 0
for i in range(1, N + 1):
    acc ^= ker(i)
    P[i] = acc

def block_kernel(a, b):
    return P[b] ^ P[a - 1]

# --- regression witness ---
b1 = math.prod(range(8, 15))
b2 = math.prod(range(63, 67))
assert b1 == 17297280, b1
assert b2 == 17297280, b2
assert b1 * b2 == 17297280 ** 2
assert math.isqrt(b1 * b2) ** 2 == b1 * b2
w_k1, w_k2 = block_kernel(8, 14), block_kernel(63, 66)
assert w_k1 == w_k2, "witness kernels differ!"
print(f"witness OK: prod[8,14]={b1}, prod[63,66]={b2}, "
      f"product={b1*b2}=17297280^2, kernels equal: {w_k1 == w_k2}")
print(f"witness lengths: 7 and 4 (one block < 5, so it does not "
      f"contradict the >=5 claim)")

# --- exhaustive parity search ---
groups = defaultdict(list)
n_intervals = 0
for a in range(1, N + 1):
    # b ranges so length >= 5 and b <= N
    for b in range(a + 4, N + 1):
        k = block_kernel(a, b)
        groups[k].append((a, b))
        n_intervals += 1
print(f"intervals enumerated (len>=5, end<=2000): {n_intervals}")
print(f"distinct kernels: {len(groups)}")

collisions = []
for k, ivs in groups.items():
    if len(ivs) < 2:
        continue
    # within a kernel group, look for a disjoint pair
    # intervals sorted by start; check disjointness (non-overlapping)
    for i in range(len(ivs)):
        a1, b1 = ivs[i]
        for j in range(i + 1, len(ivs)):
            a2, b2 = ivs[j]
            if b1 < a2 or b2 < a1:  # disjoint
                collisions.append(((a1, b1), (a2, b2)))
                # verify by direct integer arithmetic (independent check)
                p = math.prod(range(a1, b1 + 1)) * math.prod(range(a2, b2 + 1))
                r = math.isqrt(p)
                assert r * r == p, f"parity said square but direct check fails: {(a1,b1),(a2,b2)}"
        # only need first collision per group to report; but keep scanning all
        # (cheap enough: groups with >=2 are few)

print(f"disjoint square collisions with both lengths >= 5: {len(collisions)}")
for c in collisions[:20]:
    print("  collision:", c)
if not collisions:
    print("REPRODUCED: no disjoint square collision with both lengths >= 5 "
          "through endpoint 2000.")
