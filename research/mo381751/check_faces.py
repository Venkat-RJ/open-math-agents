"""Exact bounded faces of straight-line polygon traces, counting point contact."""

from collections import defaultdict
from fractions import Fraction as F
from functools import cmp_to_key
from itertools import combinations, permutations
from math import gcd


def minus(a, b):
    return a[0] - b[0], a[1] - b[1]


def det(a, b):
    return a[0] * b[1] - a[1] * b[0]


def on(a, b, p):
    return (det(minus(b, a), minus(p, a)) == 0
            and min(a[0], b[0]) <= p[0] <= max(a[0], b[0])
            and min(a[1], b[1]) <= p[1] <= max(a[1], b[1]))


def compare_angle(a, b):
    first = a[1] > 0 or (a[1] == 0 and a[0] > 0)
    second = b[1] > 0 or (b[1] == 0 and b[0] > 0)
    if first != second:
        return -1 if first else 1
    cross = det(a, b)
    return (cross < 0) - (cross > 0)


def faces(walk, require_proper=True):
    edges = list(zip(walk, walk[1:] + walk[:1]))
    cuts = [set(edge) for edge in edges]
    proper = False
    for i, j in combinations(range(len(edges)), 2):
        a, b = edges[i]
        c, d = edges[j]
        u, v = minus(b, a), minus(d, c)
        denom = det(u, v)
        if denom == 0:
            if det(minus(c, a), u) == 0:
                for p in (a, b, c, d):
                    if on(a, b, p) and on(c, d, p):
                        cuts[i].add(p)
                        cuts[j].add(p)
            continue
        s = F(det(minus(c, a), v), denom)
        t = F(det(minus(c, a), u), denom)
        if 0 <= s <= 1 and 0 <= t <= 1:
            p = a[0] + s * u[0], a[1] + s * u[1]
            cuts[i].add(p)
            cuts[j].add(p)
            proper |= 0 < s < 1 and 0 < t < 1
    if require_proper and not proper:
        return []
    adjacency = defaultdict(set)
    for pts in cuts:
        pts = sorted(pts)
        for a, b in zip(pts, pts[1:]):
            adjacency[a].add(b)
            adjacency[b].add(a)
    around = {p: sorted(qs, key=cmp_to_key(lambda a, b: compare_angle(minus(a, p), minus(b, p))))
              for p, qs in adjacency.items()}
    unseen = {(a, b) for a in around for b in around[a]}
    result = []
    number_walks = 0
    while unseen:
        a, b = next(iter(unseen))
        start = a, b
        boundary = []
        while (a, b) in unseen:
            unseen.remove((a, b))
            boundary.append(a)
            around_b = around[b]
            a, b = b, around_b[around_b.index(a) - 1]
        assert (a, b) == start
        area = sum(det(a, b) for a, b in zip(boundary, boundary[1:] + boundary[:1]))
        if area > 0:
            result.append((set(boundary), area))
        number_walks += 1
    n_edges = sum(map(len, around.values())) // 2
    assert number_walks == n_edges - len(around) + 2
    return result


def differences(bounded):
    """Return all differences of twice-areas for proper two-colorings."""
    graph = {i: set() for i in range(len(bounded))}
    for i, j in combinations(graph, 2):
        if bounded[i][0] & bounded[j][0]:
            graph[i].add(j)
            graph[j].add(i)
    possible = {0}
    colors = {}
    for root in graph:
        if root in colors:
            continue
        colors[root] = 1
        todo = [root]
        signed = 0
        while todo:
            i = todo.pop()
            signed += colors[i] * bounded[i][1]
            for j in graph[i]:
                if j not in colors:
                    colors[j] = -colors[i]
                    todo.append(j)
                elif colors[j] == colors[i]:
                    return set()
        possible = {v + sign * signed for v in possible for sign in [-1, 1]}
    return possible


def cycles(points):
    for length in range(4, len(points) + 1):
        for subset in combinations(sorted(points), length):
            for rest in permutations(subset[1:]):
                if rest[0] < rest[-1]:
                    yield (subset[0],) + rest


def no_parallel_pairs(points):
    lines = {}
    for a, b in combinations(sorted(points), 2):
        dx, dy = minus(b, a)
        g = gcd(dx, dy)
        dx, dy = dx // g, dy // g
        offset = a[1] * dx - a[0] * dy
        if lines.setdefault((dx, dy), offset) != offset:
            return False
    return True


def check_set(points, require_proper=True):
    count = 0
    for walk in cycles(points):
        bounded = faces(walk, require_proper=require_proper)
        if bounded:
            count += 1
            diffs = differences(bounded)
            if not diffs or 0 in diffs:
                return False, count
    return True, count


def sites(n):
    return [(x, 1) for x in range(n - 1) if x != 1] + [(1, 0), (1, n)]


if __name__ == '__main__':
    for n in range(4, 8):
        assert len(sites(n)) == n
        good, count = check_set(sites(n))
        assert good and count > 0
        broader, nonempty = check_set(sites(n), require_proper=False)
        assert broader
        print(f'n={n}, {count} properly crossing cycles, {nonempty} cycles with bounded faces checked', flush=True)
    pentagon = ((0, 0), (6, 3), (0, 4), (4, 0), (3, 6))
    bounded = faces(pentagon)
    assert len(bounded) == 6 and not differences(bounded)
    print('The explicit self-crossing pentagon has six bounded faces and no two-coloring.', flush=True)
