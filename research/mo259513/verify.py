"""Independently compare lattice graphs, row bridges, facet witnesses and Boolean encodings."""
from collections import Counter
from itertools import product
from random import Random


def components(points):
    unseen = set(points)
    count = 0
    while unseen:
        queue = [unseen.pop()]
        while queue:
            cur = queue.pop()
            for i in range(len(cur)):
                for direction in (-1,1):
                    other = cur[:i]+(cur[i]+direction,)+cur[i+1:]
                    if other in unseen:
                        unseen.remove(other)
                        queue.append(other)
        count += 1
    return count


def accepted(poly, p):
    return all(a*p[0]+b*p[1] <= c for a,b,c in poly)


def bridge_certificate(poly, y):
    # A single impossible constant constraint or two integer thresholds certify a gap.
    lo = []
    up = []
    for a,b,c in poly:
        rhs = c-b*y-max(b,0)
        if a == 0:
            if rhs < 0:
                return (a,b,c),
        elif a < 0:
            lo.append((-(rhs//(-a)),(a,b,c)))
        else:
            up.append((rhs//a,(a,b,c)))
    if lo and up:
        low, lf = max(lo)
        high, uf = min(up)
        if high < low:
            z = high
            assert lf[0]*z+lf[1]*y+max(lf[1],0)>lf[2]
            assert uf[0]*(z+1)+uf[1]*y+max(uf[1],0)>uf[2]
            return lf,uf,z
    return None


def check_polygons():
    rng = Random(259513)
    bound = 4
    box = [(1,0,bound),(-1,0,bound),(0,1,bound),(0,-1,bound)]
    grid = list(product(range(-bound,bound+1),repeat=2))
    statuses = Counter()
    for i in range(1000):
        poly = list(box)
        if i%2:
            a,b = rng.choice([(-3,2),(2,-3),(1,-5),(1,1),(4,3)])
            low = rng.randrange(-8,9)
            width = rng.randrange(5)
            poly += [(a,b,low+width),(-a,-b,-low)]
        else:
            poly += [(rng.randrange(-4,5),rng.randrange(-4,5),rng.randrange(-8,13))
                     for _ in range(rng.randrange(1,8))]
        pts = {p for p in grid if accepted(poly,p)}
        heights = {p[1] for p in pts}
        links = 0
        for y in range(-bound,bound):
            direct = any((x,y) in pts and (x,y+1) in pts for x in range(-bound,bound+1))
            assert direct == (bridge_certificate(poly,y) is None)
            links += direct
        ground = components(pts)
        assert ground == len(heights)-links
        statuses['empty' if ground==0 else 'connected' if ground==1 else 'disconnected'] += 1
    print('1000 bounded integer-facet polygons:',dict(sorted(statuses.items())))
    print('8000 adjacent-row certificates and all 1000 component counts matched exact lattice flood fill.')


def check_cnf():
    rng = Random(721259513)
    counts = Counter()
    for _ in range(256):
        n = rng.randrange(2,7)
        clauses = [[(rng.randrange(n),rng.choice((True,False))) for _ in range(3)]
                   for _ in range(rng.randrange(1,17))]
        found = {bits for bits in product((0,1),repeat=n)
                 if all(any(bool(bits[j])==p for j,p in clause) for clause in clauses)}
        rows = []
        for clause in clauses:
            a = [0]*n
            c = -1
            for j,p in clause:
                a[j] += -1 if p else 1
                c += not p
            rows.append((a,c))
        other = {bits for bits in product((0,1),repeat=n)
                 if all(sum(x*w for x,w in zip(bits,a))<=c for a,c in rows)}
        assert other == found
        counts[components(other)] += 1
    print('256 independently encoded 3-CNF formulas matched exactly, including repeated literals.')
    print('Formula counts by number of solution components:',dict(sorted(counts.items())))


if __name__=='__main__':
    check_polygons()
    check_cnf()
