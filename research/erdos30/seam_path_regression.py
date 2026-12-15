"""Exact finite replay of seam path signatures and labelled rectangles."""
from collections import Counter
from itertools import combinations, product

def sidon(A):
    ds = [b-a for a,b in combinations(A,2)]
    return len(ds) == len(set(ds))

def replay(A, N):
    assert sidon(A) and all(0 <= a < N for a in A)
    owner = {y-x:(x,y) for x,y in combinations(A,2)}
    edges = {}
    for a,b in combinations(A,2):
        xy = owner.get(N+a-b)
        if xy is not None and a < xy[0] < xy[1] < b:
            edges[a,b] = xy
    rows = [(a,b,x,y) for (a,b),(x,y) in edges.items()]
    signatures, left_sums, right_sums = {}, {}, {}
    paths = 0
    for (a,b,x,y),(c,d,u,z) in product(rows, repeat=2):
        if y != u:
            continue
        paths += 1
        for table,key,value in (
            (signatures,(a+c,b+d),(a,b,x,y,c,d,z)),
            (left_sums,(x,z,a+c),y),
            (right_sums,(x,z,b+d),y)):
            assert table.setdefault(key,value) == value
    rectangles = three = four = 0
    for a,c in combinations(A,2):
        for b,d in combinations(A,2):
            keys = [(a,b),(a,d),(c,b),(c,d)]
            if not all(k in edges for k in keys):
                continue
            rectangles += 1
            (x1,y1),(x2,y2),(x3,y3),(x4,y4) = [edges[k] for k in keys]
            p = Counter([y1,y4,x2,x3])
            q = Counter([y2,y3,x1,x4])
            assert sum(k*v for k,v in p.items()) == sum(k*v for k,v in q.items())
            t = max(y1,y4)
            assert t not in q
            assert not ((y1 == x4 or y4 == x1) and (y2 == x3 or y3 == x2))
            cancelled = sum((p & q).values())
            assert cancelled <= 1
            if cancelled:
                three += 1
            else:
                four += 1
    return len(rows),paths,rectangles,three,four

def main():
    totals = [0]*5
    cases = 0
    for n in range(1,14):
        for k in range(n+1):
            for A in combinations(range(n),k):
                if not sidon(A):
                    continue
                counts = replay(A,n)
                totals = [x+y for x,y in zip(totals,counts)]
                cases += 1
    print("exhaustive cases", cases, "edges paths rectangles three four", *totals)
    fixtures = [
        (0,1,100,110,300,313,900,911,2700,2714,9987,9990),
        (0,1,100,110,124,300,313,900,911,9987,9990),
    ]
    first = replay(fixtures[0],10000)
    second = replay(fixtures[1],10000)
    assert first[4] > 0 and second[1] > 0 and second[3] > 0
    print("disjoint rectangle fixture",first)
    print("composable diagonal fixture",second)

if __name__ == "__main__":
    main()
