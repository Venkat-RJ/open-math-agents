"""Independently grow all fixed shapes and directly flood-fill their exteriors."""
from collections import Counter
import csv
import sys

DIRECTIONS = ((0, 1), (1, 0), (-1, 0), (0, -1))


def neighbors(cell):
    x, y = cell
    return [(x+dx, y+dy) for dx, dy in DIRECTIONS]


def normalized(cells):
    left = min(x for x, y in cells)
    bottom = min(y for x, y in cells)
    return frozenset((x-left, y-bottom) for x, y in cells)


def has_hole(cells):
    right = 1 + max(x for x, y in cells)
    top = 1 + max(y for x, y in cells)
    queue = [(-1, -1)]
    visited = {queue[0]}
    for p in queue:
        for x, y in neighbors(p):
            q = x, y
            if -1 <= x <= right and -1 <= y <= top and q not in cells and q not in visited:
                visited.add(q)
                queue.append(q)
    return len(visited) + len(cells) != (right+2)*(top+2)


def four_blocks(cells):
    return sum((x+1, y) in cells and (x, y+1) in cells and (x+1, y+1) in cells for x, y in cells)


def main(path, limit):
    with open(path) as source:
        expected = {(int(row['n']), int(row['squares'])): (int(row['all']), int(row['hole_free']))
                    for row in csv.DictReader(source)}
    layer = {frozenset({(0,0)})}
    for n in range(1, limit+1):
        total, simple = Counter(), Counter()
        for cells in layer:
            k = four_blocks(cells)
            total[k] += 1
            if not has_hole(cells):
                simple[k] += 1
        assert all((total[k], simple[k]) == expected.get((n,k), (0,0)) for k in range(n+1))
        print(n, len(layer), 'verified')
        if n < limit:
            layer = {normalized(cells | {q}) for cells in layer for p in cells
                     for q in neighbors(p) if q not in cells}


if __name__ == '__main__':
    main(sys.argv[1], int(sys.argv[2]))
