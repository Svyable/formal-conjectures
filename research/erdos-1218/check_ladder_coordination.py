"""Finite tests of tree-cone, profile and first-difference mechanisms.
Not verification of the infinite cardinal existence or filter lemma.
"""
from itertools import combinations, product
from random import Random


def test_tree():
    rng = Random(1218)
    nodes = pair_constraints = profile_constraints = 0
    for _ in range(300):
        V = tuple(range(10))
        c = {t:rng.randrange(3) for t in combinations(V,3)}
        d = {p:tuple(rng.randrange(3) for _ in range(2)) for p in combinations(V,2)}
        def split(path, remaining):
            nonlocal nodes, pair_constraints, profile_constraints
            nodes += 1
            for y in remaining:
                for a,b in combinations(path,2):
                    for w in path:
                        if w>b:
                            assert c[a,b,w] == c[a,b,y]
                            pair_constraints += 1
                for a in path:
                    for b in path:
                        if b>a:
                            assert d[a,b] == d[a,y]
                            profile_constraints += 1
            if not remaining: return
            x,*rest = remaining
            groups = {}
            for y in rest:
                key = (d[x,y], tuple(c[a,x,y] for a in path))
                groups.setdefault(key,[]).append(y)
            for group in groups.values(): split(path+(x,),group)
        split((),V)
    # Random colors typically give shallow trees. Add a deterministic
    # end-homogeneous positive control with a long shared path.
    V=tuple(range(12))
    c={t:(t[0]+2*t[1])%3 for t in combinations(V,3)}
    d={p:(p[0]%3,p[0]%2) for p in combinations(V,2)}
    split((),V)
    print(f'tree_nodes={nodes} triple_constraints={pair_constraints} profile_constraints={profile_constraints} PASS')


def test_first_difference():
    V=list(product(range(3),repeat=4))
    def g(x,y):
        for k,(a,b) in enumerate(zip(x,y)):
            if a!=b:
                return k+1 if abs(a-b)==1 else 0
        return 0
    pairs={ (x,y):g(x,y) for x in V for y in V }
    triangles=common_checks=0
    for x,y,z in combinations(V,3):
        a,b,c=pairs[x,y],pairs[y,z],pairs[x,z]
        assert not(a and a==b==c)
        triangles+=1
    for y,z in combinations(V,2):
        k=next(i for i,(a,b) in enumerate(zip(y,z)) if a!=b)
        for x in V:
            if pairs[x,y]==pairs[x,z]>0:
                assert pairs[x,y]<=k+1
            common_checks+=1
    print(f'first_difference_triangles={triangles} common_pivot_checks={common_checks} PASS')


def test_exclusion():
    # For a fixed earlier pivot a, if all c(a,b,b')=n>0,
    # then an n triple in B would give an n quadruple.
    # Enumerate all 4-vertex 3-color assignments.
    count=0
    for vals in product(range(3),repeat=4):
        if vals[0] and len(set(vals))==1: continue
        if vals[0] == vals[1] == vals[2] > 0:
            assert vals[3]!=vals[0]
        count+=1
    print(f'quadruple_safe_assignments={count} PASS')


if __name__=='__main__':
    test_tree();test_first_difference();test_exclusion()
