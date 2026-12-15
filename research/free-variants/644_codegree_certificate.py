"""Exact incidence certificates. All checks remain active under python -O."""
from fractions import Fraction
from itertools import combinations


def require(condition, message):
    if not condition:
        raise ValueError(message)


def check(stars, q, lam, local):
    stars = [frozenset(s) for s in stars]
    universe = frozenset(range(q))
    require(q > 0 and 0 <= local <= q and lam >= 0, "invalid parameters")
    require(len(set(stars)) == len(stars), "duplicate stars")
    require(all(s <= universe for s in stars), "label outside universe")
    require(set().union(*stars) == universe, "empty edge")
    edges = [{v for v, s in enumerate(stars) if e in s} for e in range(q)]
    require(len({frozenset(e) for e in edges}) == q, "duplicate edge contents")
    require(all(len(a & b) <= lam for a, b in combinations(stars, 2)),
            "pair-codegree exceeded")
    unions = [a | b for a, b in combinations(stars, 2)]
    require(universe not in unions, "global two-point transversal")
    require(all(any(set(labels) <= s for s in unions)
                for labels in combinations(range(q), local)),
            "local two-point transversal missing")
    return len(stars), q, lam, local


def add(a, b):
    return 3 * ((a // 3 + b // 3) % 3) + (a % 3 + b % 3) % 3


def rejects(stars, q, lam, local):
    try:
        check(stars, q, lam, local)
    except ValueError:
        return
    raise RuntimeError("An invalid certificate was accepted")


fano = {tuple(sorted((a - 1, b - 1, (a ^ b) - 1)))
        for a, b in combinations(range(1, 8), 2)}
print("Fano", check(fano, 7, 1, 5))
squares = {1, 2, 3, 6}
nonsquares = {4, 5, 7, 8}
stars9 = [{add(i, x) for x in s} for i in range(9) for s in (squares, nonsquares)]
print("F9", check(stars9, 9, 2, 8))
for q in (13, 17, 29, 37, 41):
    squares = {x * x % q for x in range(1, q)}
    nonsquares = set(range(1, q)) - squares
    stars = [{(i + x) % q for x in s} for i in range(q) for s in (squares, nonsquares)]
    print("prime field", check(stars, q, (q - 1) // 4, q - 1))

rejects(stars9 + [stars9[0]], 9, 2, 8)
rejects(stars9, 9, 1, 8)
rejects(stars9, 9, 2, 9)
perturbed = [set(s) for s in stars9]
perturbed[0].add(0)
rejects(perturbed, 9, 2, 8)
rejects([set(range(9)), set(range(8))], 9, 9, 8)

# Dropping the unit-sign assumption invalidates kernel-to-switching.
x = [Fraction(2), Fraction(1)]
sigma = [[0, Fraction(2)], [Fraction(1, 2), 0]]
require(all(sum(x[i] - sigma[i][j] * x[j] for j in range(2) if i != j) == 0
            for i in range(2)), "nonunit-sign kernel fixture")
require(sigma[0][1] ** 2 != 1, "nonunit fixture accidentally unit")
# With all three edge signs -1, no vertex signs realize the triangle.
require((-1) * (-1) * (-1) != 1, "unbalanced triangle fixture")
print("PASS: five rejected incidence mutants; two bridge-hypothesis falsifiers")
