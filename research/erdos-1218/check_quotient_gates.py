"""Finite regression tests; no infinite partition relation is proved by these tests."""
from itertools import product, combinations


def patterns(p,q,r,s,v,u):
    return ((p,q,s),(p,v,u),(s,r,u),(q,r,v))


def check_safety():
    # Three quotient classes with two distinct representatives in each.
    D=range(6)
    def pi(a):return a//2
    def Q(a,b,e):return pi(a)==pi(b)!=pi(e)
    count=0
    for w in product(D,repeat=6):
        assert not all(Q(*t) for t in patterns(*w))
        count+=1
    assert Q(0,1,2) and Q(0,1,3)
    print(f'quotient_safety_assignments={count} PASS')


def check_matrix():
    # All three-class edge colorings of four ordered indices.
    edges=tuple(combinations(range(4),2))
    count=transitive=0
    for vals in product(range(3),repeat=len(edges)):
        m=dict(zip(edges,vals))
        safe=all(not(m[i,j]==m[j,l]!=m[i,l]) for i,j,l in combinations(range(4),3))
        relations=[{e for e in edges if m[e]==v} for v in range(3)]
        tr=all((i,l) in R for R in relations for i,j,l in combinations(range(4),3) if (i,j) in R and (j,l) in R)
        assert safe==tr
        # If j belongs to the forward class-v neighborhood of i, its
        # own forward class-v neighborhood is contained in that of i.
        if safe:
            for v in range(3):
                N={i:{j for j in range(i+1,4) if m[i,j]==v} for i in range(4)}
                assert all(N[j]<=N[i] for i in N for j in N[i])
        count+=1;transitive+=safe
    assert 0<transitive<count
    print(f'quotient_matrix_cases={count} transitive_cases={transitive} PASS')


def check_activation_absorption():
    # Exhaust all directed relations on three classes (loops allowed).
    # If relation is transitive-triple-free, orientation-tagged pair
    # projections are triangle-safe; the original gate implies one tag.
    V=range(6)
    safe_relations=triples=implications=0
    for bits in product((0,1),repeat=9):
        def R(i,j):return bits[3*i+j]
        if any(R(i,j) and R(i,k) and R(j,k) for i,j,k in product(range(3),repeat=3)):
            continue
        safe_relations+=1
        def pair(x,y):
            x,y=sorted((x,y))
            if x==y:return 0
            return 1 if R(x//2,y//2) else 2 if R(y//2,x//2) else 0
        for x,y,z in combinations(V,3):
            assert not(pair(x,y)==pair(x,z)==pair(y,z)>0)
            triples+=1
        for a,b,e in product(V,repeat=3):
            if a!=e and a//2==e//2 and R(a//2,b//2):
                assert pair(e,b)>0
                implications+=1
    assert safe_relations and implications
    print(f'activation_relations={safe_relations} projection_triangle_checks={triples} activation_implications={implications} PASS')


if __name__=='__main__':
    check_safety();check_matrix();check_activation_absorption()
