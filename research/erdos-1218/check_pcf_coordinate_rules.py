"""Finite shift graph checks; not verification of an infinite-cardinal theorem."""
from itertools import combinations

ROWS = [
    [(0, 1), (1, 2), (3, 4)],
    [(3, 4), (0, 1), (1, 2)],
    [(0, 1), (3, 4), (1, 2)],
]


def adjacent(a, b):
    return a[1] == b[0] or b[1] == a[0]


def check():
    edges = [
        {(a, b) for a, b in combinations(range(3), 2)
         if adjacent(row[a], row[b])}
        for row in ROWS
    ]
    assert edges == [{(0, 1)}, {(1, 2)}, {(0, 2)}]
    assert set.union(*edges) == set(combinations(range(3), 2))
    for n in range(2, 11):
        vertices = list(combinations(range(n), 2))
        assert not any(adjacent(a, b) and adjacent(b, c) and adjacent(a, c)
                       for a, b, c in combinations(vertices, 3))
    print("coordinate edge sets:", edges)
    print("union is K3; shift graph triangle-free for orders 2..10")


if __name__ == "__main__":
    check()
