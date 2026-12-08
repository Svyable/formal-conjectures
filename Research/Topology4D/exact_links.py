"""Exact Schlegel projection and oriented link calculations for 600-cell polygons."""
from lb_exact import v as coords,tet,prod,add,neg,sm,Z,O
from fractions import Fraction as F
from itertools import combinations
from functools import cmp_to_key,lru_cache

def sub(x,y):return add(x,neg(y))
def scale(x,n):return (x[0]*n,x[1]*n)
def div(x,y):
 a,b=y;N=a*a+a*b-b*b;assert N
 return scale(prod(x,(a+b,-b)),F(1,N))
def sgn(x):
 a,b=x;u=2*a+b
 if not b:return (u>0)-(u<0)
 if not u:return (b>0)-(b<0)
 if (u>0)==(b>0):return 1 if b>0 else -1
 q=u*u-5*b*b;assert q
 return (1 if u>0 else -1) if q>0 else (1 if b>0 else -1)
def dot(x,y):return sm(prod(a,b) for a,b in zip(x,y))
def det2(a,b):return sub(prod(a[0],b[1]),prod(a[1],b[0]))
def vsub(a,b):return tuple(sub(x,y) for x,y in zip(a,b))
def interp(a,b,t):return tuple(add(x,prod(t,sub(y,x))) for x,y in zip(a,b))
faces=[(I,tuple(sm(coords[i][j] for i in I) for j in range(4))) for I in tet]
@lru_cache(None)
def checked_center(I,n):
 D=dot(n,coords[I[0]])
 assert all(dot(n,coords[i])==D for i in I)
 c=tuple(scale(x,F(101,400)) for x in n)
 assert sgn(sub(dot(n,c),D))==1
 for J,m in faces:
  if J!=I:assert sgn(sub(dot(m,c),dot(m,coords[J[0]])))==-1
 return c,D
@lru_cache(None)
def project_vertex(I,n,i):
 c,D=checked_center(I,n);drop=next(j for j,x in enumerate(n) if x!=Z)
 t=div(sub(D,dot(n,c)),sub(dot(n,coords[i]),dot(n,c)))
 assert sgn(t)>0 and sgn(sub(O,t))>=0
 y=interp(c,coords[i],t);assert dot(n,y)==D
 return tuple(x for j,x in enumerate(y) if j!=drop)
def project(p):
 I,n=next((I,n) for I,n in faces if not set(I)&set(p))
 return [project_vertex(I,n,i) for i in p]
def shear(xyz,k):
 return [(add(x,scale(z,k)),add(y,scale(z,k*k+1)),z) for x,y,z in xyz]
def crossings(a,b,same=False):
 hits=[]
 for i in range(len(a)):
  for j in range(len(b)):
   if same and (j<=i or j==i+1 or (i==0 and j==len(a)-1)):continue
   A,B=a[i],a[(i+1)%len(a)];C,D=b[j],b[(j+1)%len(b)]
   u,w=vsub(B,A),vsub(D,C);r=vsub(C,A);den=det2(u,w)
   if den==Z:
    if det2(r,u)==Z:return None
    continue
   t=div(det2(r,w),den);s=div(det2(r,u),den)
   if any(sgn(x)<0 or sgn(sub(O,x))<0 for x in (t,s)):continue
   if t in (Z,O) or s in (Z,O):return None
   z=sub(interp(A,B,t)[2],interp(C,D,s)[2]);assert z!=Z
   hits.append((i,t,j,s,sgn(z)*sgn(den)))
 if len({(i,t) for i,t,j,s,v in hits})!=len(hits) or len({(j,s) for i,t,j,s,v in hits})!=len(hits):return None
 return hits
def diagram(xyz,k):
 pts=shear(xyz,k);N=len(pts)
 if any(det2(vsub(pts[i],pts[i-1]),vsub(pts[(i+1)%N],pts[i]))==Z for i in range(N)):return None
 hits=crossings(pts,pts,True)
 if hits is None:return None
 events=[((i,t),(j,s)) for i,t,j,s,v in hits]
 ev=[x for cr in events for x in cr]
 if len(set(ev))!=len(ev):return None
 def cmp(a,b):return (a[0]>b[0])-(a[0]<b[0]) if a[0]!=b[0] else sgn(sub(a[1],b[1]))
 ev.sort(key=cmp_to_key(cmp));m=len(events)
 if not m:return (0,1,0)
 partner={}
 for a,b in events:
  i,j=ev.index(a),ev.index(b);partner[i]=j;partner[j]=i
 rem=set(range(2*m));s=0
 while rem:
  i=min(rem);s+=1
  while i in rem:rem.remove(i);i=(partner[i]+1)%(2*m)
 assert (1+m-s)%2==0
 return m,s,(1+m-s)//2
def genus_bound(p,r):
 xyz=project(p);best=None
 for k in range(1,13):
  d=diagram(xyz,k)
  if d is not None and (best is None or d[2]<best[2]):best=d
  if best is not None and best[2]==0:break
 assert best is not None
 g=1+F(2**r,8)*(len(p)-4)+2**r*best[2]
 assert g.denominator==1
 return int(g),best
@lru_cache(None)
def projected(I,n,p,k):
 xyz=[project_vertex(I,n,i) for i in p]
 return None if diagram(xyz,k) is None else shear(xyz,k)
def oriented_link(p,q,choice=0):
 assert not set(p)&set(q)
 I,n=[(I,n) for I,n in faces if not set(I)&(set(p)|set(q))][choice]
 j=next(j for j,x in enumerate(n) if x!=Z);orient=-(-1)**j*sgn(n[j])
 for k in range(1,30):
  a=projected(I,n,tuple(p),k);b=projected(I,n,tuple(q),k)
  if a is None or b is None:continue
  hits=crossings(a,b)
  if hits is None:continue
  total=sum(v for i,t,j,s,v in hits);assert total%2==0
  return orient*total//2
 raise ValueError('no generic projection')
