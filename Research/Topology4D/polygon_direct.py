"""Generate exact LB-001 polygon character bases; run without -O."""
from lb_exact import *
from fractions import Fraction as F
from collections import defaultdict, deque
from itertools import combinations
import json
par=lambda n:n.bit_count()%2

def cycles(n):
    for a in range(120):
        def walk(p):
            if len(p)==n:
                if a in adj[p[-1]] and p[1]<p[-1]:yield tuple(p)
                return
            for b in sorted(adj[p[-1]]):
                if b<=a or b in p:continue
                if any(b in adj[c] for c in p[1:-1]):continue
                if len(p)<n-1 and b in adj[a] and len(p)>1:continue
                if len(p)==n-1 and b not in adj[a]:continue
                yield from walk(p+[b])
        yield from walk([a])
def reduce(a,B):
    a=dict(a)
    for i in sorted(B):
        if i in a:
            w=a[i]
            for j,z in B[i].items():
                a[j]=a.get(j,0)-w*z
                if not a[j]:del a[j]
    return a
def insert(a,B):
    a=reduce(a,B)
    if not a:return False
    i=min(a);B[i]={j:v/a[i] for j,v in a.items()};return True
E={e:i for i,e in enumerate(edges)}
B={};V={};D={};R={}
for c in range(128):
    vs={i for i,k in enumerate(colors) if par(c&k)};V[c]=vs;B[c]={};R[c]={}
    rem=set(vs);cc=0
    while rem:
        cc+=1;todo=[rem.pop()]
        while todo:
            ns=adj[todo.pop()]&rem;rem-=ns;todo.extend(ns)
    for a,b,d in tri:
        if {a,b,d}<=vs:insert({E[a,b]:F(1),E[b,d]:F(1),E[a,d]:F(-1)},B[c])
    D[c]=sum(a in vs and b in vs for a,b in edges)-len(vs)+cc-len(B[c])
assert sum(D.values())==1188
active=[c for c in D if D[c]]
assert len(active)==118
allw=[]
def record(p,r):
    support=[c for c in active if len(R[c])<D[c] and all(i in V[c] for i in p)]
    if not support:return
    z={E[tuple(sorted((a,b)))]:F(1 if a<b else -1) for a,b in zip(p,p[1:]+p[:1])}
    useful=[c for c in support if insert(reduce(z,B[c]),R[c])]
    if useful:allw.append((p,r,useful))
for n in (5,6):
    groups=defaultdict(list)
    for p in cycles(n):
        r=len(span(colors[i] for i in p)).bit_length()-1
        groups[r].append(p)
    for r,ps in sorted(groups.items()):
        for p in ps:record(p,r)
    assert sum(map(len,R.values()))=={5:350,6:998}[n]
def canon(p):
    k=p.index(min(p));p=p[k:]+p[:k]
    return min(tuple(p),tuple([p[0]]+p[:0:-1]))
def split(p):
    n=len(p)
    for i,j in combinations(range(n),2):
        if j==i+1 or (i==0 and j==n-1):continue
        if p[j] in adj[p[i]]:
            yield from split(p[i:j+1]);yield from split(p[j:]+p[:i+1]);return
    if n>3:yield canon(p)
new=set()
for c in active:
    if len(R[c])==D[c]:continue
    vs=V[c];parent={}
    for root in sorted(vs):
        if root in parent:continue
        parent[root]=None;todo=deque([root])
        while todo:
            a=todo.popleft()
            for b in sorted(adj[a]&vs):
                if b not in parent:parent[b]=a;todo.append(b)
    for a,b in edges:
        if a not in vs or b not in vs or parent[a]==b or parent[b]==a:continue
        p=[];q=[];x=a;y=b
        while x is not None:p.append(x);x=parent[x]
        while y is not None:q.append(y);y=parent[y]
        while len(p)>1 and len(q)>1 and p[-2]==q[-2]:p.pop();q.pop()
        if p[-1]==q[-1]:p.pop()
        loop=p+q[::-1]
        assert len(set(loop))==len(loop) and all(d in adj[e] for d,e in zip(loop,loop[1:]+loop[:1]))
        new.update(split(loop))
def cost(p):
    r=len(span(colors[i] for i in p)).bit_length()-1
    return (2**(r-2)*(len(p)-4),len(p),r,p)
for p in sorted(new,key=cost):
    _,n,r,_=cost(p)
    record(p,r)
assert len(allw)==790 and sum(map(len,R.values()))==1188
assert all(len(R[c])==D[c] for c in active)
print('118 character blocks, 1188 independent directions, 790 polygon witnesses')
with open('direct_witnesses.json','w') as f:json.dump(allw,f)
