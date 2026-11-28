"""Finite check of the joint-prefix split inequality and inherited rules."""
from itertools import combinations, permutations, product

V = tuple(product(range(2), repeat=4))

def delta(x,y):
    return next(i for i,(a,b) in enumerate(zip(x,y)) if a!=b)

def key(x,y):
    d=delta(x,y)
    return x[:d],tuple(sorted((x[d],y[d])))

# Every pair of two-point blocks with constant cross splitting level.
valid=checks=0
for A in combinations(V,2):
    for B in combinations([x for x in V if x not in A],2):
        ds={delta(x,y) for x,y in product(A,B)}
        if len(ds)!=1: continue
        m=next(iter(ds)); a=delta(*A); b=delta(*B)
        assert m<=min(a,b)
        valid+=1
        for x,y in product(A,B):
            X=[z for z in V if z[:a+1]==x[:a+1]]
            Y=[z for z in V if z[:b+1]==y[:b+1]]
            for u,v in product(X,Y):
                assert key(u,v)==key(x,y)
                checks+=1
# Two independent representations on four labels; verify simultaneous certificates.
W=V[:4]
reps=list(permutations(W))
ensemble=0
for f,h in product(reps,repeat=2):
    if not all(len({delta(r[x],r[y]) for x in (0,1) for y in (2,3)})==1 for r in (f,h)):
        continue
    for r in (f,h):
        a=delta(r[0],r[1]); b=delta(r[2],r[3])
        assert delta(r[0],r[2])<=min(a,b)
        cert=[r[x][:((a if x<2 else b)+1)] for x in range(4)]
        assert all(not (s==t[:len(s)] or t==s[:len(t)]) for s,t in combinations(cert,2))
    ensemble+=1
print(f'canonical_two_block_cases={valid} split_key_inheritance_checks={checks} two_representation_cases={ensemble} PASS')
