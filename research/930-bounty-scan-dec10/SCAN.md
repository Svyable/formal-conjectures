# 930: bounded square/cube collision scan (December 9/10, 2026)

Internal bounty research; no full theorem, submission or priority claim.

Pinned target: https://conjectures.io/problems/erdos930-erdos-930
Task fc-v2-erdos930-erdos-930-6b0d4e251e06f681514a9e97-formalized.
The original statement is True iff for every positive r there exists k such that
every ordered family of r disjoint positive-integer intervals of lengths >= k
has product not equal to m^l for any natural m and l > 1.
For refutation, a fixed r and unbounded minimum interval lengths are necessary.
Prior local work: Svyable/formal-conjectures PR #9 (square witnesses, r=2..6);
PR #13 (bounded classification for r=3, length 5). No changes to those branches.

## Experiment

All intervals within [1, 1000000] of length 5..20 (15,999,816 intervals).
Search unordered disjoint pairs, including unequal lengths. Square test: linear
fingerprint of prime exponent parity. Cube test: 32 coordinates in F_3, packed
as two bitplanes; group a fingerprint with its negative and test opposite signs.
For each prime choose a deterministic vector; the resulting group homomorphism
cannot miss a genuine zero sum. Hash collisions can cause false positives only.
The one cube candidate was rejected by exact factorization and integer cube-root
verification (SymPy integer_nthroot). No zero cube fingerprints among the accepted
candidate pairs. No square candidate pairs.

Observed local output:
```
N=1000000 lengths=5..20 intervals=15999816 fingerprint disjoint collisions=0
N=1000000 lengths=5..20 intervals=15999816 disjoint opposite fingerprint collisions=1
289840 9 517168 9
```
The rejected pair contains the prime 289841 with total valuation 1.
Thus both square and cube pair searches found no witness in the tested domain.
This is a finite computational check, not Lean certification and not a proof of
the unrestricted conjecture. Other odd prime exponents were not tested.

## Reproduce

The following combines the two executed scans into one C++17 program; the scan
functions and output conventions are the same. Build with g++ -O3 -std=c++17.
Use an exact independent integer check for every reported candidate.
The combined source is a consolidation of two separately executed programs;
the consolidated version has not separately been built.

```cpp
#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
using W=uint32_t;
U mix(U x){x+=0x9e3779b97f4a7c15ULL;x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;x=(x^(x>>27))*0x94d049bb133111ebULL;return x^(x>>31);}
U pack(W a,W b){return (U(b)<<32)|a;}
U neg3(U x){return (x<<32)|(x>>32);}
U add3(U x,U y){W a=x,b=x>>32,c=y,d=y>>32,e=~(a|b),f=~(c|d);return pack((a&f)|(e&c)|(b&d),(b&f)|(e&d)|(a&c));}
U prime_sig(int p){U x=mix(p),y=mix(x); W a=x,b=(W)y&~a;return pack(a,b);}
struct Item{U hash;uint32_t a,lflag;bool operator<(const Item&b)const{return tie(hash,a,lflag)<tie(b.hash,b.a,b.lflag);}};
int main(int argc,char**argv){
 if(argc!=5)return 1;
 int N=atoi(argv[1]),lo=atoi(argv[2]),hi=atoi(argv[3]),power=atoi(argv[4]);
 if(N<1||lo<1||hi<lo||hi>N||(power!=2&&power!=3))return 1;
 auto add=[&](U x,U y){return power==2?x^y:add3(x,y);};
 auto neg=[&](U x){return power==2?x:neg3(x);};
 vector<int>spf(N+1);vector<U>v(N+1),pref(N+1);
 for(int i=2;i<=N;i++){if(!spf[i]){spf[i]=i;if((long long)i*i<=N)for(int j=i*i;j<=N;j+=i)if(!spf[j])spf[j]=i;}
 v[i]=add(v[i/spf[i]],power==2?mix(spf[i]):prime_sig(spf[i]));
 pref[i]=add(pref[i-1],v[i]);}
 vector<Item>items;items.reserve((size_t)(hi-lo+1)*N);
 for(int k=lo;k<=hi;k++)for(int a=1;a+k-1<=N;a++){U h=add(pref[a+k-1],neg(pref[a-1])),g=neg(h);items.push_back({min(h,g),(uint32_t)a,(uint32_t)(2*k+(h>g))});}
 sort(items.begin(),items.end());long long hits=0;
 for(size_t i=0,j;i<items.size();i=j){for(j=i+1;j<items.size()&&items[j].hash==items[i].hash;j++);
 for(size_t x=i;x<j;x++)for(size_t y=x+1;y<j;y++)
 if((power==2||items[i].hash==0||((items[x].lflag^items[y].lflag)&1))&&items[x].a+(items[x].lflag>>1)<=items[y].a){
 cout<<items[x].a<<' '<<(items[x].lflag>>1)<<' '<<items[y].a<<' '<<(items[y].lflag>>1)<<'\n';hits++;}}
 cerr<<"N="<<N<<" lengths="<<lo<<".."<<hi<<" intervals="<<items.size()<<" candidate collisions="<<hits<<'\n';
}
```

Run `./scan 1000000 5 20 2` and `./scan 1000000 5 20 3`.
A verifier can use Python's exact integer arithmetic: multiply both intervals,
binary search the integer p-th root, and test equality. For p=2 math.isqrt
suffices.

## Decision

Do not spend unlimited effort raising a finite endpoint cutoff. Even a witness
would merely improve the finite threshold lower bound. To refute the actual
bounty, develop a parametric family with fixed r and unbounded lengths; to prove
it, find a uniform obstruction for every r, independent of interval endpoints.
No such family or obstruction is proved here. No Lean build was performed.
The four #936 targets remain gated by the unproved AbcAt(1/2) assumption; the
December 7 Alpoge announcement does not discharge it because the public archive
contains statements with proof placeholders. No bounty submissions authorized
or attempted.
