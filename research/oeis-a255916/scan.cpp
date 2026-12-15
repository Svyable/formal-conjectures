// Exact scan of the nine unlisted A255916 triples. C++17, no dependencies.
// Domain: signed first index, nonnegative second and third indices.
#include <vector>
#include <iostream>
#include <cstdint>
#include <stdexcept>
#include <string>
using namespace std;
using ll = long long;
ll p(int m, ll x) { return ((m-2)*x*x-(m-4)*x)/2; }
vector<ll> vals(int m,ll n,bool signed_index=false) {
    vector<ll> v{0};
    for(int s:{1,-1}) {
        if(s==-1&&!signed_index) break;
        for(ll x=1;p(m,s*x)<=n;x++) v.push_back(p(m,s*x));
    }
    return v;
}
vector<uint8_t> binary(int m,int j,int n) {
    vector<uint8_t> b(n+1);
    auto v=vals(j,n);
    for(ll a:vals(m,n,true)) for(ll t:v) {
        if(a+t>n) break;
        b[a+t]=1;
    }
    return b;
}
int main(int argc,char**argv) {
    int n=argc>1?stoi(argv[1]):100000000;
    if(n<0||n>100000000) throw invalid_argument("bound must be in [0,100000000]");
    for(int m:{5,7}) for(int j:{3,4}) {
        if(m==5&&j==4) continue;
        auto b=binary(m,j,n);
        vector<int> ks=m==5?vector<int>{57}:j==3?
            vector<int>{34,35,36,37,38,40,43}:vector<int>{38};
        for(int k:ks) {
            auto v=vals(k,n);
            ll maxidx=0,at=0,missing=-1;
            for(ll i=0;i<=n;i++) {
                size_t r=0;
                while(r<v.size()&&v[r]<=i&&!b[i-v[r]]) r++;
                if(r==v.size()||v[r]>i) {missing=i;break;}
                if((ll)r>maxidx){maxidx=r;at=i;}
            }
            cout<<m<<","<<j<<","<<k<<" missing="<<missing
                <<" max_min_index="<<maxidx<<" at="<<at<<" N="<<n<<endl;
        }
    }
}
