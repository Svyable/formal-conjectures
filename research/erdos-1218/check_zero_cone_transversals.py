"""Finite structural tests, not verification of infinite-cardinal theorems."""
from itertools import combinations, product, permutations

# Four incompatible prefixes, differing in length; all cross-cone edges zero.
# The node-sensitive graph may color within a cone differently.
prefixes=((0,), (1,0), (1,1,0), (1,1,1))
V=list(product(range(2),repeat=5))
C=[[x for x in V if x[:len(s)]==s] for s in prefixes]
assert all(C) and sum(map(len,C))==len(V)
# Cross-cone divergence nodes deliberately assigned zero, remaining nodes arbitrary.
zero_rules=set()
def key(x,y):
    i=next(i for i,(a,b) in enumerate(zip(x,y)) if a!=b)
    return x[:i],tuple(sorted((x[i],y[i])))
for i,j in combinations(range(len(C)),2):
    zero_rules.add(key(C[i][0],C[j][0]))
checks=0
for i,j in combinations(range(len(C)),2):
    for x,y in product(C[i],C[j]):
        assert key(x,y)==key(C[i][0],C[j][0])
        assert key(x,y) in zero_rules
        checks+=1
# A row of one point per cone. Every injection of row numbers into cone numbers
# gives a zero transversal independently of the points chosen in each cone.
rows=[tuple(C[j][i%len(C[j])] for j in range(len(C))) for i in range(4)]
row_checks=transversal_checks=0
for row in rows:
    for x,y in combinations(row,2):
        assert key(x,y) in zero_rules
        row_checks+=1
for m in range(1,len(rows)+1):
    for p in permutations(range(len(C)),m):
        T=[rows[i][p[i]] for i in range(m)]
        assert all(key(x,y) in zero_rules for x,y in combinations(T,2))
        transversal_checks+=1
# Exhaustive test: arbitrary binary prefix-local colorings on depth-3 binary tree.
# Every pair in different cones inherits the color of the corresponding split.
W=list(product(range(2),repeat=3))
keys=sorted({key(x,y) for x,y in combinations(W,2)})
profiles=inheritance=0
for bits in product(range(2),repeat=len(keys)):
    g=dict(zip(keys,bits))
    profiles+=1
    for s_len in range(1,4):
        for t_len in range(1,4):
            for s in product(range(2),repeat=s_len):
                for t in product(range(2),repeat=t_len):
                    if s==t[:len(s)] or t==s[:len(t)]: continue
                    S=[x for x in W if x[:len(s)]==s]
                    T=[x for x in W if x[:len(t)]==t]
                    assert len({g[key(x,y)] for x,y in product(S,T)})==1
                    inheritance+=1
print(f'cross_cone_pairs={checks} row_pairs={row_checks} zero_transversals={transversal_checks}')
print(f'prefix_rules={profiles} inheritance_checks={inheritance} PASS')
