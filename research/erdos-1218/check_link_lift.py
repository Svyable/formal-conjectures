"""Finite checks for direct largest-vertex link lifts (not cardinal proofs)."""
from itertools import combinations, product


def check():
    n=5
    triples=list(combinations(range(n),3))
    ti={t:i for i,t in enumerate(triples)}
    quads=[[ti[t] for t in combinations(q,3)] for q in combinations(range(n),4)]
    link_triangles=[[ti[a,b,z],ti[a,c,z],ti[b,c,z]]
                    for z in range(n) for a,b,c in combinations(range(z),3)]
    def mono_nonzero(colors,tests):
        return any(colors[t[0]] != 0 and all(colors[i]==colors[t[0]] for i in t) for t in tests)
    total=safe=quad_safe_without_link_gate=0
    for colors in product(range(3),repeat=len(triples)):
        total+=1
        link_ok=not mono_nonzero(colors,link_triangles)
        quad_ok=not mono_nonzero(colors,quads)
        assert not link_ok or quad_ok
        safe+=link_ok
        quad_safe_without_link_gate+=quad_ok and not link_ok
    assert quad_safe_without_link_gate>0
    print(f'largest_link_templates={total} link_gate_safe={safe} quad_safe_without_link_gate={quad_safe_without_link_gate} PASS')
    pairs=list(combinations(range(4),2))
    pi={p:i for i,p in enumerate(pairs)}
    triangles=[[pi[p] for p in combinations(t,2)] for t in combinations(range(4),3)]
    for labels in product(range(3),repeat=len(pairs)):
        colors=[labels[pi[a,b]] for a,b,c in triples]
        assert mono_nonzero(labels,triangles)==mono_nonzero(colors,quads)
    print('end_homogeneous_pair_assignments=729 PASS')

if __name__=='__main__': check()
