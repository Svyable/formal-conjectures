#!/usr/bin/env python3
"""Exact square-product collision search for disjoint integer intervals in [1,N]."""
import argparse
from math import isqrt, prod


def prefixes(n):
    spf = list(range(n+1))
    for p in range(2,isqrt(n)+1):
        if spf[p] == p:
            for j in range(p*p,n+1,p):
                if spf[j] == j:
                    spf[j] = p
    bits = {p:i for i,p in enumerate(p for p in range(2,n+1) if spf[p]==p)}
    pref = [0]*(n+1)
    for x in range(2,n+1):
        # Build the parity vector by toggling once per prime factor.
        t, v = x, 0
        while t > 1:
            p = spf[t]
            v ^= 1 << bits[p]
            t //= p
        pref[x] = pref[x-1] ^ v
    return pref


def witness(pref,k):
    # Iterate right endpoint in increasing order; store earliest ending
    # interval for each signature. This loses no possible disjoint match.
    earliest = {}
    for b in range(k,len(pref)):
        for a in range(1,b-k+2):
            s = pref[b] ^ pref[a-1]
            old = earliest.get(s)
            if old is None:
                earliest[s] = (a,b)
            elif old[1] < a:
                return (*old,a,b)
    return None


def brute(n,k):
    intervals = [(a,b,prod(range(a,b+1))) for b in range(k,n+1) for a in range(1,b-k+2)]
    return any(b<c and isqrt(x*y)**2==x*y for a,b,x in intervals for c,d,y in intervals)


def run(n):
    pref=prefixes(n)
    lo,hi=0,n//2+1
    best=None
    while hi-lo>1:
        mid=(lo+hi)//2
        w=witness(pref,mid)
        if w is None:
            hi=mid
        else:
            lo,best=mid,w
    if best:
        a,b,c,d=best
        x=prod(range(a,b+1))*prod(range(c,d+1))
        assert 1<=a<=b<c<=d<=n and min(b-a+1,d-c+1)==lo and isqrt(x)**2==x
    print(f'N={n} max_min_length={lo} witness={best} no_match_at={hi}')


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('N',type=int,nargs='+')
    args=ap.parse_args()
    for n in range(2,21):
        p=prefixes(n)
        for k in range(1,n//2+1):
            assert (witness(p,k) is not None)==brute(n,k),(n,k)
    print('brute cross-check: all N=2..20 and k=1..floor(N/2) passed')
    p = prefixes(66)
    assert witness(p[:66],4) is None
    assert witness(p,4)==(8,14,63,66)
    print('minimum endpoint for min length >=4: 66; witness=(8,14,63,66); square root=17297280')
    for n in args.N:
        if n<2: ap.error('N must be at least 2')
        run(n)
