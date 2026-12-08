"""Exact arithmetic replay of the Lin–Martelli colour model.
Source: https://arxiv.org/html/2610.15698v1, sections 2.1–2.2.
Conditional on faithful transcription and the rational cohomology formula.
No third-party packages. Python 3.10+. Not a symplecticity test.
"""
from itertools import combinations
from collections import Counter
Z=(0,0); O=(1,0); T=(2,0); P=(0,1); U=(-1,1)
def add(x,y): return (x[0]+y[0],x[1]+y[1])
def neg(x): return (-x[0],-x[1])
def prod(x,y):
    a,b=x;c,d=y
    return (a*c+b*d,a*d+b*c+b*d)
def sm(xs):
    r=Z
    for x in xs:r=add(r,x)
    return r
def half(x):
    assert all(a%2==0 for a in x)
    return tuple(a//2 for a in x)
def mul(x,y):
    a,b,c,d=x;e,f,g,h=y
    return tuple(half(sm(row)) for row in [(prod(a,e),neg(prod(b,f)),neg(prod(c,g)),neg(prod(d,h))),(prod(a,f),prod(b,e),prod(c,h),neg(prod(d,g))),(prod(a,g),neg(prod(b,h)),prod(c,e),prod(d,f)),(prod(a,h),prod(b,g),neg(prod(c,f)),prod(d,e))])
p=(P,U,O,Z); q=[(T,Z,Z,Z),(P,O,Z,U),(P,O,Z,neg(U)),(P,Z,U,neg(O)),(P,neg(U),O,Z),(P,Z,U,O)]
q += [mul((Z,Z,Z,T),x) for x in q]
powers=[(T,Z,Z,Z)]
for _ in range(9):powers.append(mul(powers[-1],p))
assert mul(powers[-1],p)==powers[0]
v=[mul(x,y) for x in q for y in powers]
assert len(set(v))==120
assert all(sm(prod(x,x) for x in w)==(4,0) for w in v)
adj=[set() for _ in v]
for a,b in combinations(range(120),2):
    if sm(prod(x,y) for x,y in zip(v[a],v[b]))==(0,2):adj[a].add(b);adj[b].add(a)
edges=[(a,b) for a in range(120) for b in adj[a] if a<b]
tri=[(a,b,c) for a,b in edges for c in adj[a]&adj[b] if c>b]
tet=[(a,b,c,d) for a,b,c in tri for d in adj[a]&adj[b]&adj[c] if d>c]
assert all(len(s)==12 for s in adj)
assert (len(edges),len(tri),len(tet))==(720,1200,600)
colors=[(1<<((0 if i<6 else 2)+(0 if k%2 else 1))) | ((1<<(4 if k%2 else 5)) if i%6 in (0,1,4) else 0) | (64 if i%6 in (0,2) else 0) for i in range(12) for k in range(10)]
def span(cs):
    s={0}
    for c in cs:s|={x^c for x in s}
    return s
def parity(x):return x.bit_count()%2
def cc(vs):
    s=set(vs);n=0
    while s:
        n+=1;todo=[s.pop()]
        while todo:
            ns=adj[todo.pop()]&s;s-=ns;todo.extend(ns)
    return n
assert len(span(colors))==128
assert all(len(span(colors[i] for i in t))==16 for t in tet)
assert all(parity(c&15)==1 for c in colors)
parts={m:max(0,cc(i for i,c in enumerate(colors) if parity(m&c))-1) for m in range(128)}
assert sum(parts.values())==51
bad=set().union(*(span(colors[i] for i in t) for t in tet))
free={m for m in range(1,128) if not parity(m&15) and m not in bad}
sub={frozenset({0})};front=set(sub)
while front:
    nxt={frozenset(set(H)|{h^v for h in H}) for H in front for v in free-set(H) if all(h^v in free for h in H)}-sub
    sub|=nxt;front=nxt
assert Counter(map(len,sub))=={1:1,2:4,4:1}
rows=[]
for H in sorted(sub,key=lambda h:(len(h),sorted(h))):
    b1=sum(n for m,n in parts.items() if all(not parity(m&h) for h in H));chi=1088//len(H)
    rows.append((tuple(sorted(H)),chi,b1,chi-2+2*b1))
assert sorted((chi,b1,b2) for _,chi,b1,b2 in rows)==[(272,5,280),(544,15,572),(544,21,584),(544,23,588),(544,25,592),(1088,51,1188)]
if __name__=='__main__':
    print('Exact Q(phi) coordinate and F2 checks passed.');print('free:',sorted(free));print(*rows,sep='\n')
