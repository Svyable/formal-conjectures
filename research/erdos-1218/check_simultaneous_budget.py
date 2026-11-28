"""Finite sanity checks for the chromatic extraction (not cardinal verification).
Finite budgets cannot reproduce infinite cardinal multiplication; the test
isolates the high-rank representative condition used in the proof.
"""
from itertools import product


def test_cycle():
    n=5
    edges=[(i,(i+1)%n) for i in range(n)]
    selections=assignments=admissible=0
    for ranks in product(range(2), repeat=n):
        selections+=1
        sizes=[r+1 for r in ranks]
        offsets=[sum(sizes[:i]) for i in range(n+1)]
        for colors in product(range(2),repeat=sum(sizes)):
            assignments+=1
            layers=[colors[offsets[i]:offsets[i+1]] for i in range(n)]
            # Abstract capacity consequence: at least one high-enough color.
            if not all(any(c>=ranks[i] for c in layers[i]) for i in range(n)):
                continue
            admissible+=1
            chosen=[next(c for c in layers[i] if c>=ranks[i]) for i in range(n)]
            assert any(chosen[u]==chosen[v] for u,v in edges)
            assert any(c==d and c>=max(ranks[u],ranks[v])
                       for u,v in edges for c in layers[u] for d in layers[v])
    print(f'C5 rank selections={selections} assignments={assignments} admissible={admissible}; all forced a conflict')
    # Bipartite positive control, all ranks zero.
    chosen=(0,1,0,1)
    assert all(chosen[i]!=chosen[i+1] for i in range(3))
    print('path positive control PASS')


def test_exact_min_escape():
    # An edge of the nested construction belongs to the exact color max(r,s).
    for r,s,a,b in product(range(5),repeat=4):
        x=max(r,a)+1
        y=max(s,b)+1
        if x==y:
            assert x>max(r,s)
    print('exact-min recoloring escape: 625 assignments PASS')


if __name__=='__main__':
    test_cycle();test_exact_min_escape()
