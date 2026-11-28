"""Finite regression of exact matrix obligations, not a cardinal proof."""
from itertools import combinations, permutations, product
from random import Random


def patterns(p, q, r, s, v, u):
    return ((p,q,s), (p,v,u), (s,r,u), (q,r,v))


def test_order_patterns():
    checks=0
    for order in permutations(range(3)):
        def Q(a,b,e):
            x=(a,b,e)
            return x[order[0]]<x[order[1]]<x[order[2]]
        witness=next(w for w in product(range(6),repeat=6)
                     if all(Q(*t) for t in patterns(*w)))
        assert all(Q(*t) for t in patterns(*witness))
        checks+=1
    print(f'order_patterns_with_forbidden_quadruple={checks}')


def test_interacting_gate():
    # Types P,S,U,Q,V,R,W: the last two slices have disjoint middles.
    allowed={(0,3,1),(0,4,2),(1,5,2),(3,6,4)}
    def Q(a,b,e): return (a,b,e) in allowed
    assert {(0,1),(0,2),(1,2),(3,4)}=={(a,e) for a,b,e in allowed}
    assert Q(0,3,1) and Q(0,4,2) and Q(1,5,2) and Q(3,6,4)
    count=0
    for w in product(range(7),repeat=6):
        assert not all(Q(*t) for t in patterns(*w))
        count+=1
    print(f'interacting_gate_quadruple_checks={count}')


def test_matrix():
    rows=((0,1),(2,3),(4,5))
    # 3 vertices in each block, so all multiplicities are represented.
    V=tuple(product(range(3),range(3)))
    rng=Random(1218)
    matrices=checks=zero=0
    for cols in product(*(tuple(product(*rows[:j+1])) for j in range(3))):
        def d(i,j): return cols[j][i]
        for _ in range(20):
            true={t for t in product(range(6),repeat=3) if rng.randrange(12)==0}
            # Include arbitrary gates to test equivalence independently of safety.
            expected=all((d(i,j),d(j,l),d(i,l)) not in true
                         for i,j,l in combinations_with_replacement3())
            actual=all((d(x[0],y[0]),d(y[0],z[0]),d(x[0],z[0])) not in true
                       for x,y,z in combinations(V,3))
            assert expected==actual
            matrices+=1;checks+=84;zero+=actual
    assert 0<zero<matrices
    print(f'matrix_gate_cases={matrices} vertex_triple_cases={checks} zero_cases={zero}')


def combinations_with_replacement3():
    return [(i,j,l) for i in range(3) for j in range(i,3) for l in range(j,3)]


if __name__=='__main__':
    test_order_patterns();test_interacting_gate();test_matrix()
