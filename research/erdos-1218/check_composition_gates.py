"""Finite checks for safe composition, open-path classification, and row thinning."""
from itertools import product, combinations


def quad_patterns(n):
    for p,q,r,s,t,u in product(range(n),repeat=6):
        yield ((p,q,s),(p,t,u),(s,r,u),(q,r,t))


def open_path():
    total=safe=0
    for n in (3,4):
        edges=tuple((a,b) for a in range(n) for b in range(n) if a!=b)
        # Every quadruple with e!=a in all four triples gives a required edge set.
        masks=set()
        idx={p:i for i,p in enumerate(edges)}
        for ts in quad_patterns(n):
            if all(a!=e and a!=b for a,b,e in ts):
                masks.add(sum(1<<idx[p] for p in {(a,b) for a,b,e in ts}))
        for m in range(1<<len(edges)):
            out=[set() for _ in range(n)]
            for i,(a,b) in enumerate(edges):
                if m>>i&1: out[a].add(b)
            prediction=all(len(out[a])<=1 or all(not out[b] for b in out[a]) for a in range(n))
            actual=not any(m&r==r for r in masks)
            assert prediction==actual
            total+=1;safe+=actual
    print(f'open_path_relations={total} safe_relations={safe} PASS')


def composition():
    n=7; count=0
    def gate(a,b,e):return e+1==(a+1)+2*(b+1) and e!=b
    for ts in quad_patterns(n):
        assert not all(gate(*t) for t in ts)
        count+=1
    assert gate(0,1,4) # 1+2*2=5
    print(f'composition_quadruples={count} strictly_new_example=PASS')


def sparse_rows():
    # Arbitrary sparse slices: each (a,e) forbids at most one b per gate.
    # Rows disjoint; select rows recursively beyond every forbidden value.
    rows=[tuple(range(3*i,3*i+3)) for i in range(30)]
    def rules(a,e):return {a+e+1,2*a+e+2}-{e}
    chosen=[]; forbidden=set(); row_checks=0
    for S in rows:
        if set(S)&forbidden:continue
        chosen.append(S)
        forbidden.update(b for a,e in product(S,repeat=2) for b in rules(a,e))
    assert len(chosen)>1
    for i,j in combinations(range(len(chosen)),2):
        for a,e in product(chosen[i],repeat=2):
            for b in chosen[j]:
                assert b not in rules(a,e)
                row_checks+=1
    # Earlier two vertices in the same block have b=e; gate excludes it.
    assert all(b not in rules(a,b) for a,b in product(range(90),repeat=2))
    print(f'chosen_rows={len(chosen)} sparse_slice_checks={row_checks} PASS')


if __name__=='__main__':
    open_path();composition();sparse_rows()
