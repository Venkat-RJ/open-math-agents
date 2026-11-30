"""Enumerate directed Hamiltonian cycles of the 4 x 4 toroidal grid based at (0, 0)."""
from collections import Counter

DIRECTIONS = [(1, 0), (0, 1), (-1, 0), (0, -1)]


def census(period):
    counts = Counter()
    marked = {(0, 0)}

    def search(x, y):
        for dx, dy in DIRECTIONS:
            xx, yy = x + dx, y + dy
            v = xx % period, yy % period
            if len(marked) == period**2:
                if v == (0, 0):
                    counts[xx // period, yy // period] += 1
            elif v not in marked:
                marked.add(v)
                search(xx, yy)
                marked.remove(v)

    search(0, 0)
    return counts


if __name__ == '__main__':
    for n in [3, 4]:
        c = census(n)
        print(f'{n}x{n}: {sum(c.values())} rooted oriented cycles')
        for winding, count in sorted(c.items()):
            print(winding, count)
