#!/usr/bin/env python3
"""Definition-level replay of the union ledger; finite tests are not a proof."""
from itertools import combinations

def choose2(n):
    return n * (n - 1) // 2

def defect(a):
    return choose2(len(a) + 1) - len({x + y for x in a for y in a})

def witnesses(a, d):
    starts = sorted(x for x in a if x + d in a)
    return {(x, y + d) for x, y in combinations(starts, 2)}

cases = pairs = 0
universe = list(range(-4, 5))
for mask in range(1 << len(universe)):
    a = {x for i, x in enumerate(universe) if mask & (1 << i)}
    diffs = {x - y for x in a for y in a if x > y}
    by_shift = {d: witnesses(a, d) for d in diffs}
    all_witnesses = set().union(*by_shift.values()) if by_shift else set()
    assert len(all_witnesses) == defect(a), (a, all_witnesses, defect(a))
    for d, e in combinations(range(1, 9), 2):
        wd, we = witnesses(a, d), witnesses(a, e)
        assert len(wd) + len(we) - len(wd & we) <= defect(a), (a, d, e)
        pairs += 1
    cases += 1

a = {0, 1, 2, 3}
assert witnesses(a, 1) & witnesses(a, 2) == {(0, 3)}
assert len(witnesses(a, 1) | witnesses(a, 2)) == defect(a) == 3
assert len(witnesses(a, 1)) + len(witnesses(a, 2)) == 4
assert defect({0, 1, 4, 10, 90, 96, 99, 100}) == 3
assert defect({0, 1, 3, 7, 15, 31}) == 0
print(f"Exact all-shift ledger: {cases} finite sets PASS")
print(f"Two-shift overlap correction: {pairs} finite cases PASS")
print("Double charging, repeated-center, and dilation counterexamples: PASS")
