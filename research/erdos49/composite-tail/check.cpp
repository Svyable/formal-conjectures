#include <algorithm>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

// Exact finite check of the composite-tail criterion; no extrapolation.
int main(int argc, char** argv) {
    const int n = argc > 1 ? std::stoi(argv[1]) : 1000000;
    if (n < 2 || n > 100000000) throw std::invalid_argument("bound must be 2..100000000");
    std::vector<int> phi(n+1), pi(n+1), bit(n+1);
    for (int i=0;i<=n;++i) phi[i]=i;
    for (int p=2;p<=n;++p) if (phi[p]==p)
        for (int j=p;j<=n;j+=p) phi[j]-=phi[j]/p;
    for (int i=2;i<=n;++i) pi[i]=pi[i-1]+(phi[i]==i-1);
    auto query=[&](int i) {int v=0; for (;i>0;i-=i&-i) v=std::max(v,bit[i]); return v;};
    auto update=[&](int i,int v) {for (;i<=n;i+=i&-i) bit[i]=std::max(bit[i],v);};
    int ties=0, last_tie=0, composites=0;
    for(int c=4;c<=n;++c) if(phi[c]!=c-1) {
        ++composites;
        int v=1+std::max(pi[phi[c]],query(phi[c]-1));
        if(v>pi[c]) {std::cout<<"violation c="<<c<<" V="<<v<<" pi="<<pi[c]<<'\n';return 1;}
        if(v==pi[c]) {++ties;last_tie=c;}
        update(phi[c],v);
    }
    std::cout<<"bound="<<n<<" composites="<<composites<<" ties="<<ties<<" last_tie="<<last_tie<<" violations=0\n";
}
