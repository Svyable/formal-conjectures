"""Exhaustive finite regression, not an infinite-cardinal proof."""
from itertools import combinations, product
from functools import lru_cache


def meet(x, y):
    return next(x[:i] for i in range(len(x)) if x[i] != y[i])


def proper_prefix(s, t):
    return len(s) < len(t) and t.startswith(s)


def run():
    leaves = [''.join(bits) for bits in product('01', repeat=3)]
    nodes = sorted({meet(x, y) for x, y in combinations(leaves, 2)})
    edges = [(s, t) for s in nodes for t in nodes if proper_prefix(s, t)]
    index = {edge: i for i, edge in enumerate(edges)}
    chains = [(index[s, t], index[t, u], index[s, u])
              for s in nodes for t in nodes for u in nodes
              if proper_prefix(s, t) and proper_prefix(t, u)]

    @lru_cache(None)
    def triple(x, y, z):
        a, b = meet(x, y), meet(y, z)
        assert a != b
        if proper_prefix(a, b):
            return index[a, b], 1
        assert proper_prefix(b, a)
        return index[b, a], 0

    quads = [[triple(*t) for t in combinations(q, 3)]
             for q in combinations(leaves, 4)]
    for mask in range(1 << len(leaves)):
        H = [x for i, x in enumerate(leaves) if mask >> i & 1]
        triple_edges = {triple(*t)[0] for t in combinations(H, 3)}
        branch_edges = set()
        for x in H:
            d = sorted({meet(x, y) for y in H if y != x}, key=len)
            branch_edges.update(index[s, t] for s, t in combinations(d, 2))
        assert triple_edges == branch_edges

    passed = rejected = rejected_with_bad_quad = 0
    for coloring in product(range(3), repeat=len(edges)):
        gate = not any(coloring[a] == coloring[b] == coloring[c] != 0
                       for a, b, c in chains)
        bad = any(all(coloring[e] == coloring[q[0][0]] != 0 and side == q[0][1]
                      for e, side in q) for q in quads)
        if gate:
            assert not bad, (coloring, 'monochromatic quadruple')
            passed += 1
        else:
            rejected += 1
            rejected_with_bad_quad += bad
    assert passed + rejected == 3 ** len(edges)
    assert rejected_with_bad_quad > 0
    print(f'leaves={len(leaves)} nodes={len(nodes)} comparable_pairs={len(edges)} chains={len(chains)}')
    print(f'colorings={passed+rejected} gate_passed={passed} gate_rejected={rejected}')
    print(f'gate_rejected_with_nonzero_quadruple={rejected_with_bad_quad}')
    print(f'zero_characterization_subsets={1<<len(leaves)} PASS')


if __name__ == '__main__':
    run()
