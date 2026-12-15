import numpy as np, math, sys
N=int(sys.argv[1]) if len(sys.argv)>1 else 1_000_000
lo,hi=5,30
rng=np.random.default_rng(930)
spf=np.zeros(N+1,np.int32)
for p in range(2,math.isqrt(N)+1):
 if spf[p]==0:
  a=spf[p*p::p];a[a==0]=p
keys=rng.integers(0,2**64-1,N+1,dtype=np.uint64)
v=np.zeros(N+1,np.uint64)
for n in range(2,N+1):
 p=int(spf[n]); v[n]=keys[n] if p==0 else v[n//p]^keys[p]
pref=np.bitwise_xor.accumulate(v)
sizes=[N-L+1 for L in range(lo,hi+1)]; ends=np.cumsum(sizes); starts=np.r_[0,ends[:-1]]
s=np.concatenate([pref[L:]^pref[:-L] for L in range(lo,hi+1)])
ix=np.argsort(s); eq=np.flatnonzero(s[ix[:-1]]==s[ix[1:]])
print('intervals',len(s),'adjacent hash matches',len(eq),flush=True)
# Recover all pairs of each equal-hash group, not merely adjacent matches.
hits=[]; tested=0; groups=0
def decode(i):
 j=int(np.searchsorted(ends,i,side='right')); return int(i-starts[j])+1,j+lo
k=0
while k<len(eq):
 j=k+1
 while j<len(eq) and eq[j]==eq[j-1]+1:j+=1
 group=[decode(i) for i in ix[eq[k]:eq[j-1]+2]];groups+=1
 for a,L in group:
  for b,M in group:
   if a+L>b:continue
   tested+=1
   P=math.prod(range(a,a+L))*math.prod(range(b,b+M))
   if math.isqrt(P)**2==P:hits.append((a,L,b,M,math.isqrt(P)))
 k=j
print('groups',groups,'disjoint candidate pairs',tested,'exact square pairs',len(hits),flush=True)
for hit in hits: print(hit)
