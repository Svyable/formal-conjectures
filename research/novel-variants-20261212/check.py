# SPDX-License-Identifier: Apache-2.0
# Independent finite falsifier checks. No finite test proves the universal statements.
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
from math import comb

def defect(A):
    return comb(len(A)+1, 2)-len({x+y for x,y in combinations_with_replacement(sorted(A),2)})

checks = tight = 0
for mask in range(1<<12):
    A={i for i in range(12) if mask>>i&1}
    D=defect(A)
    for d in range(1,12):
        r=sum(x+d in A for x in A)
        assert D>=comb(r,2)
        checks+=1
        tight+=D==comb(r,2)
print("popular shift", checks, "checks", tight, "equality cases")

B={0,1,4,10,18}
assert defect(B)==0
checks=0
for k in range(1,6):
    for signs in product((-1,1),repeat=k):
        layers=[{100*3**i+s*x for x in B} for i,s in enumerate(signs)]
        A=set().union(*layers)
        assert len(A)==k*len(B)
        p=signs.count(1); q=k-p; m=len(B)
        assert defect(A)==(comb(p,2)+comb(q,2))*comb(m,2)+p*q*(m-1)
        checks+=1
print("equal seed", checks, "patterns")

subsets=[{i for i in range(4) if mask>>i&1} for mask in range(16)]
checks=0
for Bs in product(subsets,repeat=3):
    for signs in product((-1,1),repeat=3):
        layers=[{20*3**i+s*x for x in B} for i,(s,B) in enumerate(zip(signs,Bs))]
        A=set().union(*layers)
        assert len(A)==sum(map(len,Bs))
        bound=sum(comb(len(Bs[i]&Bs[j]),2) if signs[i]==signs[j] else max(len(Bs[i]&Bs[j])-1,0)
                  for i,j in combinations(range(3),2))
        assert defect(A)>=bound
        checks+=1
print("unequal seed",checks,"patterns")

checks=windows=0
for mask in range(1<<13):
    A=[i for i in range(13) if mask>>i&1]; k=len(A)
    S=Counter(a+b for a,b in combinations_with_replacement(A,2))
    repeated=[s for s,v in S.items() if v>1]
    if len(repeated)>1: continue
    R=Counter(b-a for a,b in combinations(A,2))
    assert all(r<=2 for r in R.values())
    if repeated:
        s=repeated[0]; t=S[s]; delta=int(s%2==0 and s//2 in A)
    else:
        t=1; delta=0
    Q=2*comb(t,2)-delta*(t-1)
    assert sum(r==2 for r in R.values())==Q
    for h in range(1,k):
        M=k*h-h*(h+1)//2; L=max(0,M-Q)
        assert L*(L+1)<=(max(A)-min(A))*h*(h+1)
        windows+=1
    checks+=1
print("one repeated sum",checks,"sets",windows,"windows")

checks=0
for v,D in [(7,{0,1,3}),(13,{0,1,3,9}),(21,{0,1,4,14,16})]:
    diff={(x-y)%v:(x,y) for x in D for y in D if x!=y}
    assert len(diff)==len(D)*(len(D)-1)==v-1
    for a in set(range(v))-D:
        E={frozenset([b,*diff[(a-b)%v]]) for b in D}
        assert all(sum(t in e for e in E)<=2 for t in D)
        for j in range(len(D)+1):
            if any(all(e&set(T) for e in E) for T in combinations(D,j)):break
        assert 4*j>=len(D)
        checks+=1
print("PDS anchor",checks,"anchors")
print("PASS")
