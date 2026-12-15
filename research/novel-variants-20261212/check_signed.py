# SPDX-License-Identifier: Apache-2.0
"""Definition-level checks, sharp cases, and falsified overextensions."""
from itertools import product, combinations_with_replacement
from math import comb

def sums(a):
    return {x+y for x,y in combinations_with_replacement(sorted(a),2)}

def defect(a):
    return comb(len(a)+1,2)-len(sums(a))

def layer(b,c,s):
    return {c+s*x for x in b}

count=0
centers=(-2,0,3)
for mask in range(256):
    b={x-4 for x in range(8) if mask>>x&1}
    for signs in product((-1,1),repeat=3):
        a=set().union(*(layer(b,c,s) for c,s in zip(centers,signs)))
        assert defect(a)>=comb(len(b),2)
        assert len(a)<=3*len(b)
        count+=1
print("Three-copy overlapping configurations:",count,"PASS")

count=0
seeds=[{x for x in range(5) if mask>>x&1} for mask in range(32)]
for b,c in product(seeds,repeat=2):
    for sign in (-1,1):
        a=layer(b,0,sign)|layer(c,2,sign)
        assert defect(a)>=comb(len(b&c),2)
        count+=1
print("Unequal-seed intersecting configurations:",count,"PASS")

assert defect({0,1,10,11})==comb(2,2)==1
assert defect({0,1})==0 < comb(2,2)
assert defect({0,1,2,3})==3 < comb(3,2)+comb(2,2)
# Equal centers erase the three-copy claim.
assert defect(layer({0,1},0,1))==0 < comb(2,2)
# Opposite orientations alone do not force the quadratic bill.
b={0,1,4,10}
a=layer(b,0,1)|layer(b,40,-1)
assert defect(a)==len(b)-1 < comb(len(b),2)
print("Sharpness, zero-shift, duplicate-centers, multi-shift, and reflection controls: PASS")
