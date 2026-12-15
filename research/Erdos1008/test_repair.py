from itertools import combinations, product, permutations
from collections import Counter

def pairs(c): return list(combinations(sorted(c),2))
def allpairs(r): return list(combinations(range(r),2))
def valid(cols,lam): return max(Counter(p for c in cols for p in pairs(c)).values(),default=0)<=lam

def repair(r,lam,cols):
    C=lam*len(allpairs(r)); s=len(cols)
    assert r>=2 and s>=C and valid(cols,lam)
    Z=sum(not c for c in cols)
    T=sum((len(c)-1)*(len(c)-2)//2 for c in cols if c)
    U=C-sum(len(pairs(c)) for c in cols)
    D=sum(max(0,len(c)-2) for c in cols)
    E=sum(map(len,cols)); delta=s+C-E
    assert delta==Z+T+U and D<=T
    out=[frozenset(sorted(c)[:2]) for c in cols]
    counts=Counter(p for c in out for p in pairs(c))
    missing=[p for p in allpairs(r) for _ in range(lam-counts[p])]
    slots=[i for i,c in enumerate(out) if len(c)<2]
    assert len(missing)==U+T+D and len(slots)>=len(missing)
    for i,p in zip(slots,missing): out[i]=frozenset(p)
    for i in slots[len(missing):]:
        if not out[i]: out[i]=frozenset({0})
    assert valid(out,lam) and sum(map(len,out))==s+C
    dist=sum(len(c^d) for c,d in zip(cols,out))
    assert dist<=Z+3*U+7*T<=7*delta
    return dist

def extremizers(r,lam,s):
    C=lam*len(allpairs(r)); mult=[frozenset(p) for p in allpairs(r) for _ in range(lam)]
    for slots in set(permutations(mult+[None]*(s-C))):
        empty=[i for i,c in enumerate(slots) if c is None]
        for vertices in product(range(r),repeat=len(empty)):
            out=list(slots)
            for i,v in zip(empty,vertices): out[i]=frozenset({v})
            yield out

def sharp(r,lam,s):
    cols=[frozenset({0,1,2})]
    for p in allpairs(r): cols.extend([frozenset(p)]*(lam-(set(p)<={0,1,2})))
    cols.extend([frozenset({3})]*(s-len(cols)))
    assert valid(cols,lam) and sum(map(len,cols))==s+lam*len(allpairs(r))-1
    excess=sum(3 in c for c in cols)-(lam*(r-1)+s-lam*len(allpairs(r)))
    assert excess==2 and repair(r,lam,cols)==7
    return cols

if __name__=='__main__':
    tested=0
    for r,s in [(2,1),(2,2),(2,3),(3,3),(3,4)]:
        subsets=[frozenset(i for i in range(r) if mask>>i&1) for mask in range(1<<r)]
        for cols in product(subsets,repeat=s):
            if valid(cols,1): repair(r,1,cols); tested+=1
    for r in range(4,8):
        for lam in range(1,4):
            for extra in (0,1,10): sharp(r,lam,lam*len(allpairs(r))+extra)
    witness=sharp(4,1,6)
    assert min(sum(len(c^d) for c,d in zip(witness,out)) for out in extremizers(4,1,6))==7
    assert max(sum(map(len,c)) for c in product([frozenset(),frozenset({0}),frozenset({1}),frozenset({2}),frozenset({0,1}),frozenset({0,2}),frozenset({1,2}),frozenset({0,1,2})],repeat=2) if valid(c,1))<2+3
    print(f'PASS {tested} exhaustive feasible inputs; 36 sharp family inputs; exact witness distance 7; threshold negative control')
