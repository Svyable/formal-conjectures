"""Finite structural test only: not a cardinal proof."""
from itertools import combinations, product


def run():
    m = 4
    edges = list(combinations(range(m), 2))
    V = [(i, j) for i in range(m) for j in range(3)]
    valid = pivots = star_checks = reverse_checks = tail_checks = ladder_checks = 0
    for vals in product(range(3), repeat=len(edges)):
        g = dict(zip(edges, vals))
        if any(g[a,b] == g[a,c] == g[b,c] != 0
               for a,b,c in combinations(range(m), 3)):
            continue
        valid += 1
        def f(x,y):
            i,j = sorted((x[0], y[0]))
            return 0 if i == j else g[i,j]
        def c(x,y,z):
            a,b,_ = sorted((x,y,z))
            return f(a,b)
        for i in range(m):
            A = [x for x in V if x[0] == i]
            for n in (1,2):
                J = {j for j in range(i+1,m) if g[i,j] == n}
                if not J:
                    continue
                pivots += 1
                B = [x for x in V if x[0] in J]
                for a in A:
                    for b,bp in combinations(B, 2):
                        assert c(a,b,bp) == n
                        star_checks += 1
                for a,ap in combinations(A, 2):
                    for b in B:
                        assert c(a,ap,b) == 0
                        reverse_checks += 1
                for t in combinations(B, 3):
                    assert c(*t) != n
                    tail_checks += 1
                for j,k in combinations(sorted(J),2):
                    q = g[j,k]
                    if q == 0:
                        continue
                    assert q != n
                    for a,b,d in product(A,[x for x in V if x[0]==j],[x for x in V if x[0]==k]):
                        assert c(a,b,d)==n
                        ladder_checks += 1
    print(f'pair_assignments=729 triangle_gate_safe={valid} pivots={pivots}')
    print(f'star_checks={star_checks} reverse_checks={reverse_checks} tail_checks={tail_checks} ladder_checks={ladder_checks} PASS')

if __name__ == '__main__':
    run()
