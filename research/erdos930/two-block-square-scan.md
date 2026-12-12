# Erdős 930: two-block square search with unequal lengths

Status: bounded computational evidence only; no Lean proof, no bounty submission.
Extends the finite-witness work in PR #9, not an independent priority claim.

Pinned bounty: https://conjectures.io/problems/erdos930-erdos-930
Task ID: fc-v2-erdos930-erdos-930-6b0d4e251e06f681514a9e97-formalized
Source type SHA-256: a3172ae86bfc8ac0c80d9332595d33db458db0dc4dd107b7b45a7ffc7ce461f4
Original: https://www.erdosproblems.com/930

## Scope and backwards gap

A refutation must fix r and produce disjoint positive intervals with arbitrarily large minimum length whose product is a perfect power. A square family would suffice. The affirmative direction instead requires a uniform threshold for each r, independent of the prime exponent. Neither is established here. The existing PR #9 supplies valuation reductions and witnesses for r=2–6. The 363 constructions with fixed block length do not refute 930.

This experiment examines all unordered pairs of disjoint intervals of length at least 2, each endpoint at most N, with lengths allowed to differ. The target is a square. It does not test odd prime powers.

For a positive integer x, let V(x) be its vector of prime valuations modulo 2. Define F(b) = XOR_{n=1}^b V(n). The square condition for [a,b] and [c,d] is F(b) XOR F(a-1) = F(d) XOR F(c-1). A deterministic 64-bit linear fingerprint of these vectors buckets candidates. Equal exact vectors must have equal fingerprints; collisions can introduce extra checks but cannot hide a true match. Every candidate disjoint pair in each equal-fingerprint bucket is checked by exact prime parity.

## Observed results (Dec 9)

| N | Intervals | Disjoint fingerprint pairs | Exact square pairs | Maximum minimum length |
|---:|---:|---:|---:|---:|
| 5000 | 12497500 | 419 | 419 | 4 |
| 10000 | 49995000 | 535 | 535 | 4 |

An unequal-length witness is [8,14] and [63,66], with product 299195895398400 = 17297280^2. Checked independently in Python using math.prod and math.isqrt. No claim of novelty, general threshold, or machine-checked theorem. The maximum minimum length is only for the enumerated box and square exponent.

## Reproduce

Save the following as scan.cpp, compile with `g++ -O3 -std=c++17 scan.cpp -o scan`, and run `./scan 5000` and `./scan 10000`. The latter stores approximately 800 MB of interval entries. The order of tied fingerprint entries may differ between library implementations, but the final counts are invariant.

```cpp
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
struct Entry { uint64_t h; uint32_t a,b; };
uint64_t mix(uint64_t x){x+=0x9e3779b97f4a7c15ULL;x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;x=(x^(x>>27))*0x94d049bb133111ebULL;return x^(x>>31);}
int main(int argc,char**argv){
  int N=argc>1?stoi(argv[1]):5000;
  vector<int> spf(N+1);
  for(int p=2;p<=N;p++)if(!spf[p])for(int j=p;j<=N;j+=p)if(!spf[j])spf[j]=p;
  vector<uint64_t> pref(N+1);
  for(int n=1;n<=N;n++){
    uint64_t h=0;
    for(int x=n;x>1;x/=spf[x])h^=mix(spf[x]);
    pref[n]=pref[n-1]^h;
  }
  vector<Entry> v;
  v.reserve((uint64_t)N*(N-1)/2);
  for(int a=1;a<=N;a++)for(int b=a+1;b<=N;b++)
    v.push_back({pref[b]^pref[a-1],(uint32_t)a,(uint32_t)b});
  sort(v.begin(),v.end(),[](const Entry&a,const Entry&b){return a.h<b.h;});
  int best=0;uint64_t pairs=0,exact=0;
  for(size_t i=0,j;i<v.size();i=j){
    for(j=i+1;j<v.size()&&v[j].h==v[i].h;j++);
    for(size_t x=i;x<j;x++)for(size_t y=x+1;y<j;y++){
      auto a=v[x],b=v[y];
      if(a.b>=b.a&&b.b>=a.a)continue;
      pairs++;
      vector<bool> parity(N+1);
      for(auto e:{a,b})for(int n=e.a;n<=(int)e.b;n++)
        for(int q=n;q>1;q/=spf[q])parity[spf[q]]=!parity[spf[q]];
      if(find(parity.begin(),parity.end(),true)!=parity.end())continue;
      exact++;
      int len=min(a.b-a.a+1,b.b-b.a+1);
      if(len>best){best=len;cout<<"best="<<best<<" ["<<a.a<<","<<a.b<<"] ["<<b.a<<","<<b.b<<"]\n";}
    }
  }
  cout<<"N="<<N<<" intervals="<<v.size()<<" disjoint_hash_pairs="<<pairs
      <<" exact_square_pairs="<<exact<<" max_min_length="<<best<<"\n";
}
```

## Frontier

Do not spend another quadratic scan merely to increase the box size. Investigate a uniform obstruction to repeated valuation signatures of disjoint long intervals, or an algebraic construction with a fixed number of blocks and unbounded lengths. A theorem for squares alone still does not prove the affirmative full target. For r=2, if both intervals have affine starts in a parameter t and fixed lengths, with positive slopes, a polynomial square identity forces the distinct simple roots of their two block polynomials to coincide. Equal root sets imply equal lengths, slopes and starts when lengths are at least two, contradicting disjointness. This excludes that restricted polynomial-identity strategy, not Pell families or identities using nonlinear starts. The observation is mathematical reasoning only, not Lean-checked.
