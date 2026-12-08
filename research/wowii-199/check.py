from itertools import combinations, combinations_with_replacement
from math import comb


def check(c):
    m = c + 2
    pairs = list(combinations(range(c), 2))
    count = 0
    minimum = None
    for rows in combinations_with_replacement(range(1, 1 << c), m):
        d = min(r.bit_count() for r in rows)
        e = sum(r.bit_count() for r in rows)
        cols = [sum(bool(r & (1 << j)) for r in rows) for j in range(c)]
        cuts = [sum(bool(r & (1 << a)) != bool(r & (1 << b)) for r in rows) for a,b in pairs]
        assert sum(cols) == e
        assert sum(cuts) == sum(r.bit_count() * (c-r.bit_count()) for r in rows)
        lower = max([1 + max(cols)] + [2 + x for x in cuts])
        gap = lower - (d + 2)
        assert gap >= 1, (c, rows, d, lower)
        minimum = gap if minimum is None else min(gap, minimum)
        count += 1
    assert count == comb((1<<c)-1+m-1,m)
    return count, minimum


if __name__ == '__main__':
    for c in range(1, 5):
        count, minimum = check(c)
        print(f'c={c} m={c+2} multisets={count} min_gap={minimum}')
