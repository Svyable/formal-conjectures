"""Finite checks of slice safety and diagonal avoidance, not cardinal proofs."""
from itertools import product
from random import Random


def slice_safe(S, n):
    # A forbidden tetrahedron is equivalent to one nonempty intersection.
    return not any(S[s,u] & S[q,v]
                   for p,s,u in product(range(n), repeat=3)
                   for q in S[p,s] for v in S[p,u])


def direct_safe(S, n):
    return not any(q in S[p,s] and v in S[p,u] and
                   r in S[s,u] and r in S[q,v]
                   for p,q,r,s,v,u in product(range(n), repeat=6))


def main():
    cases=safe=0
    pairs=list(product(range(2),repeat=2))
    subsets=[{i for i in range(2) if mask>>i&1} for mask in range(4)]
    for profile in product(subsets,repeat=4):
        S=dict(zip(pairs,profile))
        actual=slice_safe(S,2)
        assert actual==direct_safe(S,2)
        cases+=1;safe+=actual
    print(f'binary_slice_profiles={cases} safe={safe}')
    # Arbitrary middle masks subordinate to a transitive-triple-free
    # directed graph. Exhaust all masks on three labels.
    n=3; pairs=list(product(range(n),repeat=2))
    masks=[{i for i in range(n) if m>>i&1} for m in range(1<<n)]
    graphs=refinements=0
    for bits in product((0,1),repeat=len(pairs)):
        R={p for p,b in zip(pairs,bits) if b}
        if any((a,b) in R and (a,c) in R and (b,c) in R
               for a,b,c in product(range(n),repeat=3)):
            continue
        graphs+=1
        for profile in product(masks,repeat=len(R)):
            S={p:set() for p in pairs}; S.update(zip(sorted(R),profile))
            assert slice_safe(S,n)
            refinements+=1
    print(f'transitive_triangle_free_graphs={graphs} arbitrary_middle_refinements={refinements}')
    # Finite analogue of avoiding cylinders: <=4 constraints, each
    # prescribing 4 of 8 coordinates. Choose a fresh coordinate per demand.
    rng=Random(1218); checked=0
    for _ in range(2000):
        demands=[{i:rng.randrange(2) for i in rng.sample(range(8),4)}
                 for _ in range(4)]
        code={}
        for D in demands:
            j=next(i for i in D if i not in code)
            code[j]=1-D[j]
        assert all(any(code.get(i)==1-v for i,v in D.items()) for D in demands)
        checked+=len(demands)
    print(f'cylinder_avoidance_constraints={checked} PASS')


if __name__=='__main__': main()
