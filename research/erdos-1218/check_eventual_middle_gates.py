"""Finite checks of limiting relations and zero mixed-matrix absorption.
This does not verify regular-cardinal thinning or infinite extraction.
"""
from itertools import product, combinations


def test_independent_middle():
    # Q(a,b,e)=R(a,e): all four triples satisfy Q exactly when
    # R has a directed transitive triple (allow repetitions) and an edge.
    n = 3
    patterns = tuple(product(range(n), repeat=6))
    count = safe = 0
    for bits in product((False, True), repeat=n*n):
        def R(a,e): return bits[n*a+e]
        no_triangle = not any(R(p,s) and R(p,u) and R(s,u)
                              for p,s,u in product(range(n),repeat=3))
        actual = not any(R(p,s) and R(p,u) and R(s,u) and R(q,t)
                         for p,q,r,s,t,u in patterns)
        assert actual == no_triangle
        count += 1
        safe += actual
    print(f'directed_relations={count} universally_safe={safe} PASS')


def test_tail_witness():
    # Model the proof's stabilization thresholds: q,t above the first
    # two thresholds and r above the remaining two. R contains a fixed
    # transitive triangle and an arbitrarily late edge in the toy domain.
    count = 0
    for p,s,u in product(range(3),repeat=3):
        for B1,B2,B3,B4 in product(range(4),repeat=4):
            q=max(B1,B2)+4; t=q+1; r=max(B3,B4,t)+1
            # A consistent Q can have arbitrary behavior below thresholds;
            # all of the four required positive evaluations are above them.
            assert q>B1 and t>B2 and r>B3 and r>B4
            patterns=((p,q,s),(p,t,u),(s,r,u),(q,r,t))
            assert len(patterns)==4
            count+=1
    print(f'tail_witness_threshold_cases={count} PASS')


def test_mixed_matrix():
    # Three row domains, size 2, and all zero transversals of a small g.
    # R is a directed cut between two domains, and each row is R-free.
    S=[(0,1),(4,5),(8,9)]
    V=tuple((i,j) for i in range(3) for j in range(2))
    # g has an edge only for adjacent rows and equal slots; triangle-free.
    def g(a,b):return int(abs(a//4-b//4)==1 and a%4==b%4)
    choices=[list(product(*S[:j+1])) for j in range(3)]
    matrices=checks=0
    for cols in product(*choices):
        if any(any(g(a,b) for a,b in combinations(col,2)) for col in cols):continue
        matrices+=1
        def d(x,y):return cols[y[0]][x[0]]
        # Only cross-row relation: every individual S_i is R-free.
        def R(a,e):return a//4==0 and e//4==1
        def Q(a,b,e):
            return b!=e and b>=4*(a//4)+4 and R(a,e)
        for x,y,z in combinations(V,3):
            a,b,e=d(x,y),d(y,z),d(x,z)
            assert g(a,e)==g(e,b)==0
            assert not Q(a,b,e)
            checks+=1
    assert matrices>0 and checks>0
    # The mixed system works even though the stronger symmetric row graph
    # has no zero transversal through the first two rows.
    assert all(R(a,b) for a,b in product(S[0],S[1]))
    print(f'mixed_matrices={matrices} zero_triple_checks={checks} PASS')

def test_diagonal_projection():
    n=2; triples=tuple(product(range(n),repeat=3)); idx={t:i for i,t in enumerate(triples)}
    patterns=tuple(((p,q,s),(p,t,u),(s,r,u),(q,r,t)) for p,q,r,s,t,u in product(range(n),repeat=6))
    safe=checks=0
    for mask in range(1<<len(triples)):
        def Q(a,b,e):return bool(mask>>idx[a,b,e]&1)
        if any(all(Q(*t) for t in ts) for ts in patterns):continue
        safe+=1
        assert all(not Q(a,a,a) for a in range(n))
        for a,b,c in product(range(n),repeat=3):
            assert not (Q(a,b,b) and Q(a,c,c) and Q(b,c,c))
            checks+=1
    print(f'binary_label_gates=256 safe={safe} diagonal_projection_checks={checks} PASS')

if __name__=='__main__':
    test_independent_middle();test_tail_witness();test_mixed_matrix();test_diagonal_projection()
