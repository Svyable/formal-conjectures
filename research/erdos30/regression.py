"""Exact bounded regressions; not a proof of unrestricted statements."""
from itertools import combinations

def main():
    sets = widths = strips = 0
    for v in range(13):
        for m in range(v + 1):
            for A in combinations(range(v), m):
                D = [b - a for a, b in combinations(A, 2)]
                if len(D) != len(set(D)):
                    continue
                sets += 1
                for H in range(v + 3):
                    covered = {d for d in D if d < H}
                    missing = set(range(1, H)) - covered
                    assert (sum(H - d for d in D if d < H)
                            + sum(H - d for d in missing)
                            == sum(H - d for d in range(1, H)))
                    widths += 1
                for s in range(v // 2 + 1):
                    L = [a for a in A if a < s]
                    R = [b for b in A if b >= v - s]
                    reflected = {v - (b - a) for b in R for a in L}
                    covered = {d for d in D if d < 2 * s}
                    missing = set(range(1, 2 * s)) - covered
                    assert len(reflected) == len(L) * len(R)
                    assert reflected <= set(range(1, 2 * s))
                    assert len(L) * len(R) <= len(missing) + len(reflected & covered)
                    strips += 1
    print(f"{sets=} {widths=} {strips=}")

if __name__ == "__main__":
    main()
