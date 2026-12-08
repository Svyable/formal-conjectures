"""Second exact countermodel; run after generating direct_witnesses.json."""
from finite_countermodel import *
U2=[4,-4,4,4,4,4,-4,4,4,4,-8,-8,-8,-8,-8,8]
V2=[4,4,4,4,4,4,-4,4,4,4,-8,8,-8,8,-8,8]
Z2=[22,8,-8,-8,22,-14,-16,16,16,-14,-12,-12,18,-12,-12,30]
a2=[F(4*u,2**r) for u,(p,r) in zip(U2,P)]
b2=[F(4*v,2**r) for v,(p,r) in zip(V2,Q)]
assert mv(L,Z2)==a2
assert 16*sum(x*y for x,y in zip(b2,Z2))==2176
def cycles(vs,n):
 for a in sorted(vs):
  def walk(p):
   if len(p)==n:
    if a in adj[p[-1]] and p[1]<p[-1]:yield tuple(p)
    return
   for b in sorted(adj[p[-1]]&vs):
    if b<=a or b in p:continue
    if any(b in adj[c] for c in p[1:-1]):continue
    if len(p)<n-1 and b in adj[a] and len(p)>1:continue
    if len(p)==n-1 and b not in adj[a]:continue
    yield from walk(p+[b])
  yield from walk([a])
for c,u in [(53,U2),(58,V2)]:
 vs,B,C,basis=models[c]
 nsel=0
 for p,r,cs in W:
  if set(p)<=vs:
   g,d=genus_bound(p,r);v=ev(p,r,B,C,basis,u)
   assert v.denominator==1 and v%2==0 and abs(v)<=2*g-2
   nsel+=1
 assert nsel==18
 short=long=0;cuts=[]
 for n in range(5,11):
  for p in cycles(vs,n):
   r=len(span(colors[i] for i in p)).bit_length()-1
   v=ev(p,r,B,C,basis,u);assert v.denominator==1 and v%2==0
   raw=F(2**r,4)*(n-4)
   if n<=6:short+=1
   else:long+=1
   if abs(v)<=raw:continue
   g,d=genus_bound(p,r)
   if abs(v)>2*g-2:
    assert n>=7
    cuts.append((p,str(v),2*g-2,d))
 assert short==25 and long==1135
 assert len(cuts)=={53:440,58:194}[c]
 print(c,'25 short tests pass; 1135 longer polygons, certified cuts:',len(cuts))
 json.dump(cuts,open(f'cuts_{c}.json','w'))
print('Second witness: square 2176, all selected and 50 short tests pass; 634 longer cuts.')
