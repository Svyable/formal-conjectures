"""Finite checks for the terminal and split constructions. Run with Python 3."""
from itertools import combinations, permutations, product


def tagged(side, value):
    return (side, value) if value else None


def forbidden(faces):
    return faces[0] is not None and len(set(faces)) == 1


def check_split_shapes():
    # In a 3+1 split the three outer faces read three different edges of
    # one graph. The internal face can have any tag.
    internal = [None] + list(product((0, 1), (1, 2)))
    cases = 0
    for b in (0, 1):
        for edges in product(range(3), repeat=3):
            if edges[0] and len(set(edges)) == 1:
                continue
            for fourth in internal:
                assert not forbidden([tagged(b, n) for n in edges] + [fourth])
                cases += 1
    for left, right in product(range(3), repeat=2):
        assert not forbidden([tagged(0, left)] * 2 + [tagged(1, right)] * 2)
        cases += 1
    # Dropping the side bit fails even for one edge on each side.
    assert forbidden([1, 1, 1, 1])
    return cases


def check_terminal():
    # All local pair witnesses on four labels with zero target three.
    pairs = list(combinations(range(4), 2))
    triples = list(combinations(range(4), 3))
    count = 0
    for values in product(range(3), repeat=len(pairs)):
        g = dict(zip(pairs, values))
        if any(len({g[p] for p in combinations(t, 2)}) == 1 for t in triples):
            continue  # Either a positive triangle or a zero triple.
        for chart in permutations(range(4), 3):
            edges = [g[tuple(sorted(pair))] for pair in combinations(chart, 2)]
            assert any(edges)
            for fourth in range(3):
                assert not forbidden([tagged(0, n) for n in [*edges, fourth]])
            count += 1
    assert count
    return count


def check_combined():
    vertices = range(7)
    target = (0, 1, 4, 5)
    charts = []
    for z in vertices:
        before = list(range(z))
        if z in target:
            before.sort(key=lambda x: x not in target)
        charts.append({x: rank for rank, x in enumerate(before)})

    def g(x, y):
        return int((x < 3) != (y < 3))

    def tests(face):
        x, y, z = face
        terminal = tagged("terminal", g(charts[z][x], charts[z][y]))
        interval = tagged("interval", g(x % 4, y % 4))
        # Read from most to least significant bit. At the first split,
        # label each branch in the majority child by its next bit.
        bit = (x ^ z).bit_length() - 1
        side = (y >> bit) & 1  # lexicographic middle is in the majority
        close = [v for v in face if (v >> bit) & 1 == side]
        assert len(close) == 2 and bit >= 1
        split = tagged(("split", side), ((close[0] ^ close[1]) >> (bit - 1)) & 1)
        return terminal, interval, split

    # Check each combination priority. The priority may mask a given positive
    # test, but cannot introduce a positive quadruple or turn a positive face zero.
    cache = {t: tests(t) for t in combinations(vertices, 3)}
    assert all(any(v[i] for v in cache.values()) for i in range(3))
    for order in permutations(range(3)):
        color = {t: next((v[i] for i in order if v[i] is not None), None)
                 for t, v in cache.items()}
        assert all(color[t] is None for t in combinations(target, 3))
        for quad in combinations(vertices, 4):
            assert not forbidden([color[t] for t in combinations(quad, 3)])
        for five in combinations(vertices, 5):
            assert any(color[t] is not None for t in combinations(five, 3))


if __name__ == "__main__":
    print("split configurations:", check_split_shapes())
    print("terminal witness/chart configurations:", check_terminal())
    check_combined()
    print("seven vertices: all 6 priorities, zero four-set, no zero five-set: passed")
