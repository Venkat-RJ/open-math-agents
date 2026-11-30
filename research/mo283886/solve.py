"""Minimum global edge colors with a local palette bound; no third-party packages."""
from itertools import combinations,permutations
from functools import lru_cache


def minimum(n, edges, s, count_triangles=False):
    """Return (minimum, coloring) or (None, None) for infeasible graphs."""
    edges = sorted({tuple(sorted(e)) for e in edges})
    if s < 0 or n < 0 or any(not (0 <= a < b < n) for a,b in edges):
        raise ValueError("expected a finite simple graph and a nonnegative budget")
    num_edges = len(edges)
    ids = {e:i for i,e in enumerate(edges)}
    incidence = [sum(1 << i for i,e in enumerate(edges) if v in e) for v in range(n)]
    bad = set()
    for b,c in edges:
        for a in range(n):
            for d in range(n):
                left, right = tuple(sorted((a,b))),tuple(sorted((c,d)))
                if left in ids and right in ids and a != c and b != d and (count_triangles or a != d):
                    bad.add((1 << ids[left]) | (1 << ids[b,c]) | (1 << ids[right]))
    bad = tuple(sorted(bad))

    @lru_cache(None)
    def search(remaining, budgets):
        if not remaining:
            return ()
        if any(b == 0 and x & remaining for b,x in zip(budgets,incidence)):
            return None
        # At least one color class contains the least uncolored edge.
        pivot = remaining & -remaining
        rest = remaining ^ pivot
        tail = rest
        best = None
        while True:
            cls = tail | pivot
            if all(cls & forbidden != forbidden for forbidden in bad):
                left = tuple(b - bool(cls & x) for b,x in zip(budgets,incidence))
                child = search(remaining ^ cls, left)
                if child is not None and (best is None or 1 + len(child) < len(best)):
                    best = (cls,) + child
                    if len(best) == 1:
                        break
            if not tail:
                break
            tail = (tail-1) & rest
        return best

    answer = search((1 << num_edges)-1, (s,)*n)
    if answer is None:
        return None,None
    return len(answer), [[e for i,e in enumerate(edges) if cls >> i & 1] for cls in answer]


def cubic_triangles(n, edges):
    """Return disjoint triangles with pseudoforest complement, or None."""
    edges = {tuple(sorted(e)) for e in edges}
    neighbors = [{v if u == i else u for u,v in edges if i in (u,v)} for i in range(n)]
    if any(len(row) != 3 for row in neighbors):
        raise ValueError("expected a cubic graph")
    ts = [frozenset((a,b,c)) for a,b,c in combinations(range(n),3)
          if {(a,b),(a,c),(b,c)} <= edges]

    def ok(removed):
        live = set(range(n)) - removed
        while live:
            stack = [live.pop()]
            cnt = deg = 0
            while stack:
                x = stack.pop()
                cnt += 1
                deg += len(neighbors[x] - removed)
                extra = live & neighbors[x]
                live -= extra
                stack.extend(extra)
            if deg > 2*cnt:
                return False
        return True

    def choose(index, removed):
        if ok(removed):
            return []
        for j in range(index,len(ts)):
            if not (ts[j] & removed):
                tail = choose(j+1, removed | ts[j])
                if tail is not None:
                    return [ts[j]] + tail
        return None

    return choose(0, set())


if __name__ == "__main__":
    samples = {
        "triangle": (3,[(0,1),(1,2),(2,0)],1),
        "four-cycle": (4,[(0,1),(1,2),(2,3),(3,0)],1),
        "three-spoke star": (4,[(0,1),(0,2),(0,3)],1),
        "K4": (4,list(combinations(range(4),2)),2),
        "K3,3": (6,[(i,j) for i in range(3) for j in range(3,6)],2),
        "triangular prism": (6,[(0,1),(1,2),(2,0),(3,4),(4,5),(5,3),(0,3),(1,4),(2,5)],2)
    }
    for name,(n,E,s) in samples.items():
        print(name, minimum(n,E,s)[0], minimum(n,E,s,True)[0])
        if len(E)*2 == 3*n:
            print("  triangle removal:", cubic_triangles(n,E))
