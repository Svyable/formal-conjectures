"""Finite checks for the endpoint separator lemma, not infinite-cardinal proof."""
from itertools import combinations, permutations, product


def meet(x, y):
    return x[:next(i for i, (a, b) in enumerate(zip(x, y)) if a != b)]


def check(n):
    leaves = [''.join(bits) for bits in product('01', repeat=n)]
    cases = 0
    for triple in combinations(leaves, 3):
        a, b, c = triple
        s, t = meet(a, b), meet(b, c)
        assert s != t and (s.startswith(t) or t.startswith(s))
        deep, shallow = sorted((s, t), key=len, reverse=True)
        close_pair = [x for x in triple if x.startswith(deep)]
        assert len(close_pair) == 2
        for order in permutations(triple):
            extremes = (order[0], order[2])
            witnesses = [x for x in extremes if x in close_pair]
            assert witnesses
            for x in witnesses:
                others = [y for y in triple if y != x]
                assert {meet(x, y) for y in others} == {deep, shallow}
            cases += 1
    print(f'depth={n} leaves={len(leaves)} triple_order_cases={cases} PASS')
    return cases


def one_sided_negative_control():
    x, y, z = '000', '001', '100'  # well-order x<y<z
    deep, shallow = meet(x, y), meet(x, z)
    assert meet(y, z) == shallow
    labels = {x: {deep: 0, shallow: 1},
              y: {deep: 0, shallow: 1}, z: {shallow: 0}}
    # F(shallow, deep)>0; labels separate this edge on both branches containing it.
    for branch in (x, y):
        assert labels[branch][deep] != labels[branch][shallow]
    pairs = [(x, y), (x, z), (y, z)]
    later_only = [labels[b][meet(a, b)] for a, b in pairs]
    both = [(labels[a][meet(a, b)], labels[b][meet(a, b)]) for a, b in pairs]
    assert len(set(later_only)) == 1
    assert len(set(both)) > 1
    print('one_sided_negative_control=PASS')


if __name__ == '__main__':
    assert check(3) == 336
    assert check(4) == 3360
    assert check(5) == 29760
    one_sided_negative_control()
