"""Check the finite identities used in ORDERS_AND_SPARSE_CUBES.md."""
from itertools import combinations, product
from math import comb as binomial
from random import Random


def meet(x, y):
    i = next(i for i, (a, b) in enumerate(zip(x, y)) if a != b)
    return x[:i]


def split_signature(triple):
    x, y, z = sorted(triple)
    return len(meet(x, y)), len(meet(y, z))


def check_encoding(leaves):
    nodes = sorted({x[:i] for x in leaves for i in range(len(x))},
                   key=lambda s: (len(s), s))
    index = {s: i for i, s in enumerate(nodes)}
    encoded = {x: tuple(x[:len(s)] == s and x[len(s)] for s in nodes)
               for x in leaves}
    assert sorted(leaves, key=encoded.get) == sorted(leaves)
    for x, y in combinations(leaves, 2):
        assert len(meet(encoded[x], encoded[y])) == index[meet(x, y)]
    for x, y, z in combinations(sorted(leaves), 3):
        assert split_signature((encoded[x], encoded[y], encoded[z])) == (
            index[meet(x, y)], index[meet(y, z)])
    return binomial(len(leaves), 3)


def check_replacements(leaves):
    # Each of eight rounds offers every prefix. Orders disagree within rounds.
    rounds = list(product((0, 1), repeat=3))
    ranks = []
    for seed in (1218, 1168, 1167):
        rng = Random(seed)
        order = []
        for suffix in rounds:
            band = [x + suffix for x in leaves]
            rng.shuffle(band)
            order.extend(band)
        ranks.append({x: i for i, x in enumerate(order)})

    def replace(points):
        last = [-1] * len(ranks)
        chosen = {}
        for prefix in sorted(points, reverse=True):
            for suffix in rounds:
                x = prefix + suffix
                if all(rank[x] > bound for rank, bound in zip(ranks, last)):
                    chosen[prefix] = x
                    last = [rank[x] for rank in ranks]
                    break
            else:
                raise AssertionError("test cones ran out of common later points")
        for triple in combinations(sorted(points), 3):
            images = tuple(chosen[x] for x in triple)
            assert images == tuple(sorted(images))
            assert split_signature(triple) == split_signature(images)
            assert all(rank[images[0]] > rank[images[1]] > rank[images[2]]
                       for rank in ranks)

    for quad in combinations(leaves, 4):
        replace(quad)
    comb = [x for x in leaves if sum(x) == 2]

    def support(x):
        return tuple(i for i, bit in enumerate(x) if bit)

    assert sorted(comb, reverse=True) == sorted(comb, key=support)
    for x in comb:
        prefix = x[:support(x)[-1] + 1]
        assert [y for y in comb if y[:len(prefix)] == prefix] == [x]
    replace(comb)
    return binomial(len(leaves), 4), len(comb)


if __name__ == "__main__":
    leaves = list(product((0, 1), repeat=4))
    checked = check_encoding(leaves) + check_encoding(leaves[::3])
    quads, comb_size = check_replacements(leaves)
    print(f"{checked} encoded triples, {quads} quadruple replacements, "
          f"{comb_size} two-point supports: passed")
