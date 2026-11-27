"""Finite sanity checks for DELTA_CLASSIFICATION.md; not an infinite proof."""
from itertools import combinations, product


def check(n, r):
    vertices = list(product(range(2), repeat=n))
    pairs = [(a, b) for a in range(n) for b in range(n) if a != b]
    index = {p: i for i, p in enumerate(pairs)}

    def delta(x, y):
        return next(i for i in range(n) if x[i] != y[i])

    def triple(x, y, z):
        return index[delta(x, y), delta(y, z)]

    quads = [
        [triple(*u) for u in combinations(q, 3)]
        for q in combinations(vertices, 4)
    ]
    triangles = [
        [(index[a, b], index[b, a]) for a, b in combinations(t, 2)]
        for t in combinations(range(n), 3)
    ]
    good = bad = 0
    for c in product(range(r), repeat=len(pairs)):
        forbidden = any(
            c[q[0]] != 0 and all(c[i] == c[q[0]] for i in q)
            for q in quads
        )
        ftriangle = any(
            len({(c[i], c[j]) for i, j in t}) == 1
            and (c[t[0][0]], c[t[0][1]]) != (0, 0)
            for t in triangles
        )
        assert not ftriangle or forbidden
        good += not forbidden
        bad += ftriangle
    print(
        f"n={n} colors={r} assignments={r ** len(pairs)} "
        f"no_quad={good} nonzero_pair_triangle={bad} implication=PASS"
    )
    return good, bad


if __name__ == "__main__":
    assert check(3, 3) == (185, 8)
    assert check(4, 2) == (171, 705)
