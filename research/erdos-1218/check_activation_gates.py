"""Finite regressions for activation gates and approximate stabilization.
Not verification of infinite-cardinal arguments.
"""
from itertools import product, combinations


def patterns(w):
    p,q,r,s,v,u=w
    return ((p,q,s),(p,v,u),(s,r,u),(q,r,v))


def activation():
    # Three classes, three representatives each. Class patterns suffice:
    # p,s,u must be in one class, q,v in a second class, r in a third.
    # With 3 representatives, all required inequalities can be realized.
    C=range(3); V=tuple(product(C,range(3)))
    relations=safe=0
    for bits in product((0,1),repeat=9):
        def R(i,j): return bits[3*i+j]
        predicted=not any(R(i,j) and R(i,k) and R(j,k) for i,j,k in product(C,repeat=3))
        # Enumerate 3^6 class assignments, then use the necessary and
        # sufficient inequality feasibility: p,s,u distinct; q != v.
        actual=not any(all(a==e and R(a,b) for a,b,e in patterns(w)) for w in product(C,repeat=6))
        assert predicted==actual
        if not predicted:
            i,j,k=next((i,j,k) for i,j,k in product(C,repeat=3) if R(i,j) and R(i,k) and R(j,k))
            w=((i,0),(j,0),(k,0),(i,1),(j,1),(i,2))
            assert all(a!=e and a[0]==e[0] and R(a[0],b[0]) for a,b,e in patterns(w))
        relations+=1; safe+=actual
    # Check every actual six-label assignment for one genuinely dense cut.
    def Q(a,b,e): return a!=e and a[0]==e[0]==0 and b[0]==1
    checks=0
    for w in product(V,repeat=6):
        assert not all(Q(*t) for t in patterns(w))
        checks+=1
    print(f'activation_relations={relations} safe={safe} concrete_six_label_checks={checks} PASS')


def approximate():
    # Partition 12 coordinates into four disjoint three-element sets.
    # With fewer than four changed coordinates some block is untouched.
    I=range(12); blocks=[set(range(i,i+3)) for i in range(0,12,3)]
    checks=0
    for r in range(4):
        for F in combinations(I,r):
            assert any(not set(F)&B for B in blocks)
            checks+=1
    print(f'approximate_agreement_patterns={checks} PASS')


if __name__=='__main__':
    activation(); approximate()
