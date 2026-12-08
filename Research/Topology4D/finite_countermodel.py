"""Replay an exact countermodel to the selected adjunction inequalities.
Run polygon_direct.py first, then this file, without -O. No solver required.
Geometric pairing and smooth-representative bridges are separate obligations.
"""
from lb_exact import *
from exact_links import genus_bound,oriented_link
from fractions import Fraction as F
import json
W=json.load(open('direct_witnesses.json'))
assert len(W)==790 and sum(len(cs) for p,r,cs in W)==1188
E={e:i for i,e in enumerate(edges)};N=len(E)
def chain(p):
 return {E[tuple(sorted((a,b)))]:F(1 if a<b else -1) for a,b in zip(p,p[1:]+p[:1])}
def elim(a,B):
 a=dict(a)
 for i in sorted(B):
  if i in a:
   v=a[i]
   for j,z in B[i].items():
    a[j]=a.get(j,0)-v*z
    if not a[j]:del a[j]
 return a
def insert(a,B):
 a=elim(a,B)
 if a:
  i=min(a);B[i]={j:v/a[i] for j,v in a.items()}
 return a
def setup(c):
 vs={i for i,col in enumerate(colors) if (col&c).bit_count()%2};B={}
 for a,b,d in tri:
  if {a,b,d}<=vs:insert({E[a,b]:F(1),E[b,d]:F(1),E[a,d]:F(-1)},B)
 basis=[(p,r) for p,r,cs in W if c in cs];C={}
 assert len(basis)==16
 for k,(p,r) in enumerate(basis):
  a=elim(chain(p),B);a[N+k]=F(-1);assert min(insert(a,C))<N
 return vs,B,C,basis
def ev(p,r,B,C,basis,u):
 a=elim(elim(chain(p),B),C);assert all(j>=N for j in a)
 return sum(a.get(N+j,F(0))*F(2**r,2**s)*u[j] for j,(_,s) in enumerate(basis))
U=[4,-4,4,4,-4,-4,4,-4,-4,-4,8,8,8,8,8,-8]
V=[-4,4,-4,2,-4,4,4,-4,-4,4,-4,8,8,8,8,-8]
ZV=[-6,-4,4,4,-10,6,8,-8,-8,6,4,4,-6,4,8,-14]
models={c:setup(c) for c in (53,58)}
assert models[53][0].isdisjoint(models[58][0])
P=models[53][3];Q=models[58][3]
a=[F(4*u,2**r) for u,(p,r) in zip(U,P)]
b=[F(4*v,2**r) for v,(p,r) in zip(V,Q)]
L=[[oriented_link(p,q) for q,s in Q] for p,r in P]
assert oriented_link(P[0][0],Q[0][0],1)==L[0][0]
assert oriented_link(P[0][0],Q[0][0][::-1])==-L[0][0]
def mv(L,z):return [sum(x*y for x,y in zip(row,z)) for row in L]
assert mv(L,ZV)==a
mut=ZV.copy();mut[0]+=1;assert mv(L,mut)!=a
# Verify rank, so the explicit solution is unique.
B={}
for row in L:insert({j:F(v) for j,v in enumerate(row) if v},B)
assert len(B)==16
assert 16*sum(x*y for x,y in zip(b,ZV))==2176
for c,u in [(53,U),(58,V)]:
 vs,B,C,basis=models[c];n=0
 for p,r,cs in W:
  if set(p)<=vs:
   g,d=genus_bound(p,r);v=ev(p,r,B,C,basis,u)
   assert v.denominator==1 and v%2==0 and abs(v)<=2*g-2
   n+=1
 assert n==18
 print('character',c,'18 compatible selected polygons pass')
# Each selected polygon is compatible with at most one of the two characters.
# All other projected components evaluate to zero.
assert sum(any(set(p)<=models[c][0] for c in models) for p,r,cs in W)==36
cuts=[([22,32,116,67,107,118],-40),([24,34,118,69,109,110],-36),
      ([26,36,110,61,101,112],-12),([28,38,112,63,103,114],-52)]
vs,B,C,basis=models[58]
for p,want in cuts:
 assert set(p)<=vs and all(y in adj[x] for x,y in zip(p,p[1:]+p[:1]))
 r=len(span(colors[i] for i in p)).bit_length()-1
 g,d=genus_bound(p,r)
 assert d==(0,1,0) and g==5
 assert ev(p,r,B,C,basis,V)==want and abs(want)>2*g-2
 print('cut',p,'evaluation',want,'bound',2*g-2)
print('Square 2176, all 790 selected orbit constraints (including parity) pass; four additional cuts reject.')
