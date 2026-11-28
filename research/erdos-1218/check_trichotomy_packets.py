"""Finite checks of equality-only packets, tree-like recoding and order filter.
No infinite-cardinal proof is checked by this script.
"""
from itertools import combinations, product, permutations


def profile(x, y):
    return tuple((a > b) - (a < b) for a, b in zip(x, y))


def cutoff(x, y):
    p = profile(x, y)
    r = max(i for i, z in enumerate(p) if z == 0)
    assert p == (0,) * (r + 1) + (-1,) * (len(p) - r - 1)
    return r


def projection(rs, n=4):
    return [tuple(sum(r < i for r in rs[:j]) for i in range(n))
            for j in range(4)]


def patterns(fs):
    return [(cutoff(fs[x], fs[y]), cutoff(fs[y], fs[z]),
             cutoff(fs[x], fs[z])) for x, y, z in combinations(range(len(fs)), 3)]


def check_templates():
    labels = range(3)
    pairs = list(combinations(labels, 2))
    pats = [(a, a, a) for a in labels] + [p for a, b in pairs for p in ((a,b,a),(b,a,a))]
    index = {p:i for i,p in enumerate(pats)}
    packets = []
    for rs in product(labels, repeat=3):
        fs = projection(rs)
        for x,y in combinations(range(4),2):
            assert cutoff(fs[x],fs[y]) == min(rs[x:y])
        packets.append([index[p] for p in patterns(fs)])
    pair_idx = [(index[a,b,a],index[b,a,a]) for a,b in pairs]
    # Two separated blocks: internal cutoffs 1,2 and cross cutoff 0.
    fs = [(0,0,0,0),(0,0,1,1),(0,2,2,2),(0,2,2,3)]
    assert [cutoff(fs[x],fs[y]) for x,y in combinations(range(4),2)] == [1,0,0,0,0,2]
    sep = [index[p] for p in patterns(fs)]
    total = safe = zero_star = 0
    for vals in product(range(3), repeat=len(pats)):
        total += 1
        bad_quad = any(vals[q[0]] and len({vals[i] for i in q}) == 1 for q in packets)
        q = [tuple(vals[i] for i in pair) for pair in pair_idx]
        bad_triangle = len(set(q)) == 1 and any(q[0])
        bad_diag = any(vals[index[a,a,a]] for a in labels)
        assert not (bad_triangle or bad_diag) or bad_quad
        if not bad_quad:
            safe += 1
            if q[0] == q[1] == (0,0):
                zero_star += 1
                assert all(vals[i] == 0 for i in sep)
    print(f'projection_groups={len(packets)} templates={total} gate_safe={safe} zero_star_controls={zero_star} PASS')
    assert total == 3**9 and zero_star > 0


def check_recoding():
    fs = sorted(set(f for rs in product(range(3), repeat=3) for f in projection(rs)) | {(1,0,0,2),(2,0,0,2)})
    n = len(fs[0])
    codes = [{p:j for j,p in enumerate(sorted({f[:i] for f in fs}))} for i in range(n)]
    h = {f:tuple(len(codes[i])*f[i]+codes[i][f[:i]] for i in range(n)) for f in fs}
    broken_equality = 0
    for x,y in combinations(fs,2):
        for i in range(n):
            if x[i]<y[i]: assert h[x][i]<h[y][i]
            if x[i]>y[i]: assert h[x][i]>h[y][i]
            if h[x][i]==h[y][i]: assert h[x][:i]==h[y][:i]
            if x[i]==y[i] and x[:i]==y[:i]: assert h[x][i]==h[y][i]
            if x[i]==y[i] and x[:i]!=y[:i]:
                assert h[x][i]!=h[y][i]
                broken_equality += 1
    for rs in product(range(3),repeat=3):
        fs0=projection(rs)
        for x,y in combinations(fs0,2): assert profile(x,y)==profile(h[x],h[y])
    assert broken_equality>0
    print(f'tree_like_recoding_functions={len(fs)} split_old_equalities={broken_equality} PASS')


def check_order_filter():
    n=6
    V=range(n)
    count=0
    for ranks in permutations(V):
        def c(t):
            a,b,d=sorted(t,key=lambda x:ranks[x])
            return int(b<a and b<d)
        for q in combinations(V,4): assert not all(c(t) for t in combinations(q,3))
        for size in range(1,n+1):
            for H in combinations(V,size):
                if any(c(t) for t in combinations(H,3)): continue
                parts=[[],[]]
                for j,x in enumerate(H):
                    tail=[ranks[y] for y in H[j:]]
                    assert ranks[x] in (min(tail),max(tail))
                    parts[0 if ranks[x]==min(tail) else 1].append(ranks[x])
                assert all(a<b for a,b in zip(parts[0],parts[0][1:]))
                assert all(a>b for a,b in zip(parts[1],parts[1][1:]))
                count+=1
    print(f'order_filter_permutations=720 zero_subsets={count} PASS')


if __name__=='__main__':
    check_templates(); check_recoding(); check_order_filter()
