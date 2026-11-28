"""Finite structural regression, not a cardinal proof."""
from itertools import combinations, permutations, product

S = [tuple(range(4*i,4*i+3)) for i in range(3)]
rows = [i for i,n in enumerate((2,3,4)) for _ in range(n)]
choices = [list(permutations(range(3), j+1)) for j in range(3)]

def g(a,b):
    return (2 if {a//4,b//4}=={0,2} else 1) if a//4 != b//4 and a%4 == b%4 else 0

def lift(d,x,y,z):
    u,v=g(d(x,y),d(x,z)),g(d(x,z),d(y,z))
    return ('L',u) if u else ('R',v) if v else 0

matrices=triples=zero_triples=0
for cols in product(*choices):
    if any(cols[i][i]>cols[j][i] for i in range(3) for j in range(i+1,3)):
        continue
    def inside(i,j):
        return S[i][cols[j][i]]
    V=list(product(range(3),range(len(rows))))
    def d(x,y):
        a,p=x; b,q=y; i,j=rows[p],rows[q]
        if a==b: return inside(i,j)
        return max(S[i][-1],a)
    for x,y,z in combinations(V,3):
        a,b,e=d(x,y),d(y,z),d(x,z)
        assert e<=max(a,b) and a<=max(e,b)
        triples+=1
        if x[0]==z[0]:
            assert lift(d,x,y,z)==0
            zero_triples+=1
    matrices+=1
print(f'matrices={matrices} subadditivity_checks={triples} zero_packet_triples={zero_triples} PASS')
assert (matrices,triples,zero_triples)==(38,111150,9576)
