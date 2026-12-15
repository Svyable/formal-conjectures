"""Exact CRT certificates and independent small-range binary norm test."""
from math import isqrt

def p(m, x):
    return ((m-2)*x*x-(m-4)*x)//2

def primes_up_to(n):
    ps = []
    for q in range(2,n+1):
        if all(q%r for r in ps if r*r<=q):
            ps.append(q)
    return ps

def inert(q,d):
    return q>2 and pow(-d%q,(q-1)//2,q)==q-1

def good(v,d,ps):
    for q in ps:
        if q*q>v:
            break
        e=0
        while v%q==0:
            v//=q
            e+=1
        if e%2 and inert(q,d):
            return False
    return not inert(v,d) if v>1 else True

def small_check(n=100000):
    ps=primes_up_to(isqrt(40*n+14))
    for m,j,a,c,d in [(5,3,6,1,3),(7,3,40,14,5),(7,4,40,9,10)]:
        g={p(m,x) for x in range(-n,n+1) if p(m,x)<=n}
        v={p(j,x) for x in range(n+1) if p(j,x)<=n}
        covered={x+y for x in g for y in v if x+y<=n}
        assert all((i in covered)==good(a*i+c,d,ps) for i in range(n+1))
        print(m,j,len(covered),"exact matches")

def crt_certificate(m,j,k,B=33):
    a,c,d={(5,3):(24,4,3),(7,3):(40,14,5),(7,4):(40,9,40)}[m,j]
    v,M,ps=0,1,[]
    q=2
    for r in range(B+1):
        while True:
            q+=1
            if all(q%t for t in range(2,isqrt(q)+1)) and a%q and inert(q,d):
                break
        ps.append(q)
        mod=q*q
        target=(p(k,r)+(q-c)*pow(a,-1,mod))%mod
        v+=M*((target-v)*pow(M,-1,mod)%mod)
        M*=mod
    if v<p(k,B):
        v+=((p(k,B)-v+M-1)//M)*M
    assert all((a*(v-p(k,r))+c)%(q*q)==q for r,q in enumerate(ps))
    return v,M,ps

if __name__=="__main__":
    small_check()
    for m,j,k in [(5,3,57)]+[(7,3,k) for k in (34,35,36,37,38,40,43)]+[(7,4,38)]:
        v,M,ps=crt_certificate(m,j,k)
        print((m,j,k),"n=",v,"modulus=",M,"primes=",ps)
