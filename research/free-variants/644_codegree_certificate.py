"""Exact finite certificates for codegree two-piercing, standard Python only."""
from itertools import combinations

def check(stars, q, lam, local):
    stars = [frozenset(s) for s in stars]
    U = frozenset(range(q))
    assert len(set(stars)) == len(stars)
    assert set.union(*(set(s) for s in stars)) == U
    assert all(len(a & b) <= lam for a,b in combinations(stars,2))
    unions = [a | b for a,b in combinations(stars,2)]
    assert U not in unions
    assert all(any(set(I) <= s for s in unions)
               for I in combinations(range(q),local))
    return len(stars), q, lam, local

fano = {tuple(sorted((a-1,b-1,(a^b)-1)))
        for a,b in combinations(range(1,8),2)}
print("Fano",check(fano,7,1,5))

def add(a,b):
    return 3*((a//3+b//3)%3) + (a%3+b%3)%3
Q = {1,2,3,6}
N = {4,5,7,8}
stars9 = [{add(i,x) for x in s} for i in range(9) for s in (Q,N)]
print("F9",check(stars9,9,2,8))
for q in (13,17,29,37,41):
    Q = {x*x%q for x in range(1,q)}
    N = set(range(1,q))-Q
    stars = [{(i+x)%q for x in s} for i in range(q) for s in (Q,N)]
    print("prime field",check(stars,q,(q-1)//4,q-1))
