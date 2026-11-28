"""Finite structural checks for the suffix-reduction induction.
Not an execution of infinite-cardinal Erdős–Rado or a proof of the theorem.
"""
from itertools import combinations, product
from random import Random


def check_suffix_induction():
    # Two interchangeable selected vertices, one unselected vertex per block.
    # A random table on block/type multisets supplies arbitrary pattern values.
    blocks = [tuple(range(3*i, 3*i+3)) for i in range(4)]
    selected = [b[:2] for b in blocks]
    V = tuple(x for b in blocks for x in b)
    block = {x:i for i,b in enumerate(blocks) for x in b}
    typ = {x:int(x == b[-1]) for b in blocks for x in b}
    rng = Random(1218)
    total_profiles = total_constancy = total_final = 0
    for m in range(1,5):
        table = {}
        def d(A):
            key = tuple((block[x],typ[x]) for x in sorted(A))
            if key not in table:
                table[key] = rng.randrange(13)
            return table[key]
        # F[suffix][earlier tuple] is the reduced value.
        F = {(): {A:d(A) for A in combinations(V,m)}}
        frontier = [()]
        for _ in range(m):
            new = []
            for suffix in frontier:
                remaining = m - sum(q for _,q in suffix)
                if not remaining:
                    continue
                top = suffix[0][0] if suffix else len(blocks)
                for i in range(top):
                    earlier = tuple(x for x in V if block[x]<i)
                    for q in range(1,min(remaining,len(selected[i]))+1):
                        values = {}
                        for U in combinations(earlier,remaining-q):
                            vals = [F[suffix][U+B] for B in combinations(selected[i],q)]
                            assert vals and len(set(vals)) == 1
                            total_profiles += 1
                            total_constancy += len(vals)
                            values[U] = vals[0]
                        key = ((i,q),)+suffix
                        F[key] = values
                        new.append(key)
            frontier = new
        chosen = tuple(x for b in selected for x in b)
        for A in combinations(chosen,m):
            pattern = tuple((i,sum(block[x]==i for x in A)) for i in range(len(blocks)) if any(block[x]==i for x in A))
            assert F[pattern][()] == d(A)
            total_final += 1
    print(f'suffix_profiles={total_profiles} profile_evaluations={total_constancy} final_tuples={total_final} PASS')


def check_face_support():
    # End-homogeneous labels are arbitrary functions of the pattern of
    # the first r-1 vertices. A tuple with r-1 points in an initial
    # block union always has its first r-1 points in that union.
    blocks = (2,3,4,5,6)
    block = tuple(i for i,n in enumerate(blocks) for _ in range(n))
    cases = 0
    for r in range(2,7):
        for A in combinations(range(len(block)),r):
            prefix = tuple(block[x] for x in A[:-1])
            for j in range(len(blocks)):
                if sum(block[x]<=j for x in A)>=r-1:
                    assert max(prefix)<=j
                    cases+=1
    print(f'initial_segment_face_cases={cases} PASS')


if __name__ == '__main__':
    check_suffix_induction()
    check_face_support()
