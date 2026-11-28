"""Finite regression of incidence thinning and minimum-link elimination.
This checks only finite mechanisms, not infinite-cardinal existence.
"""
from itertools import combinations, product


def incidence():
    V = set(range(6))
    triples = list(combinations(sorted(V), 3))
    cases = steps = transfers = 0
    for mask in range(1 << len(triples)):
        # Exhaust a deterministic slice of 2^10 local families, including
        # the empty and full families of triples on five vertices.
        if mask >= (1 << 10):
            break
        W = set(range(5))
        blocks = [set(t) for i,t in enumerate(combinations(sorted(W),3))
                  if mask & (1 << i)]
        U = {s: set().union(*(A for A in blocks if set(s)<=A))
             for s in combinations(sorted(W),2)}
        bound = max(map(len,U.values()), default=0)
        H = []
        while True:
            forbidden = set(H).union(*(U[s] for s in combinations(H,2)))
            assert len(forbidden) <= len(H) + len(H)*(len(H)-1)//2*bound
            available = W-forbidden
            if not available:
                break
            H.append(min(available))
            assert all(len(A & set(H))<=2 for A in blocks)
            steps += 1
        # Terminal systems obtained by restricting the same family to z.
        for z in H:
            for A in blocks:
                assert len(A & set(H) & set(range(z)))<=2
                transfers += 1
        cases += 1
    print(f'incidence_families={cases} greedy_steps={steps} terminal_block_checks={transfers} PASS')


def minimum_links():
    # End-homogeneous triples on five earlier vertices and one terminal.
    V = tuple(range(5))
    pairs = list(combinations(V,2))
    checked = safe = greedy = 0
    for colors in product(range(3),repeat=len(pairs)):
        f = dict(zip(pairs,colors))
        checked += 1
        # Each selected positive tag must occur on at most one forward
        # edge from a pivot iff the induced triple coloring avoids a
        # minimum-rooted monochromatic star (including the terminal).
        gate = all(not(f[x,y] == f[x,z] > 0)
                   for x,y,z in combinations(V,3))
        star = False
        for x in V:
            for B in combinations(range(x+1,6),3):
                vals = [f[x,y] for y,z in combinations(B,2)]
                if vals[0]>0 and len(set(vals))==1:
                    star=True
        # With a terminal, a pair of equal forward colors gives the star.
        assert gate == (not star)
        if not gate:
            continue
        safe += 1
        remaining=set(V); H=[]
        while remaining:
            x=min(remaining); H.append(x)
            remaining.remove(x)
            remaining.difference_update(y for y in V if y>x and f[x,y]>0)
            assert all(f[a,b]==0 for a,b in combinations(H,2))
            greedy += 1
        assert len(H)*3>=len(V)
    print(f'pair_assignments={checked} minimum_star_safe={safe} greedy_steps={greedy} PASS')


if __name__=='__main__':
    incidence()
    minimum_links()
