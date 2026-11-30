"""Exact small-grid search under the proper edge-crossing convention."""

import argparse
from math import gcd

from check_faces import check_set


def survivors(m, n):
    grid = [(x, y) for x in range(m + 1) for y in range(m + 1)]

    lines = {}
    pairs = {}
    for i, (x, y) in enumerate(grid):
        for j in range(i):
            u, v = grid[j]
            dx, dy = x - u, y - v
            divisor = gcd(dx, dy)
            dx, dy = dx // divisor, dy // divisor
            pairs[j, i] = (dx, dy), dx * y - dy * x

    def select(prefix, start):
        if len(prefix) == n:
            yield tuple(grid[i] for i in prefix)
            return
        for i in range(start, len(grid) - (n - len(prefix)) + 1):
            added = []
            for j in prefix:
                direction, offset = pairs[j, i]
                if direction in lines:
                    if lines[direction] != offset:
                        break
                else:
                    lines[direction] = offset
                    added.append(direction)
            else:
                yield from select(prefix + [i], i + 1)
            for direction in added:
                del lines[direction]

    yield from select([], 0)


def symmetry_key(points, m):
    return min(tuple(sorted((m - x if flip_x else x, m - y if flip_y else y)
                            for p in points for x, y in [(p[::-1] if transpose else p)]))
               for transpose in [False, True] for flip_x in [False, True] for flip_y in [False, True])


def search(m, n):
    seen = set()
    first = None
    first_crossing = None
    num_survivors = 0
    if m >= 4 and n == m + 3:
        middle = m // 2
        witness = tuple([(x, 1) for x in range(m + 1)] + [(middle, 0), (middle, m)])
        if n <= 10:
            ok, active = check_set(witness)
        else:
            # A proper crossing forces the vertical connector. In that case
            # the horizontal run has two distinct neighbors of the connector.
            ok = all((m - 1) * abs(a - middle) != abs(b - middle)
                     for a in range(m + 1) for b in range(m + 1) if a != b)
            four = [(middle, 0), (middle, m), (middle - 1, 1), (middle + 1, 1)]
            _, active = check_set(four)
        if ok and active:
            return witness, witness, 1, 1
    for points in survivors(m, n):
        num_survivors += 1
        key = symmetry_key(points, m)
        if key in seen:
            continue
        seen.add(key)
        ok, active = check_set(key)
        if ok and first is None:
            first = key
        if ok and active:
            first_crossing = key
            break
    return first, first_crossing, num_survivors, len(seen)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('n', nargs='+', type=int)
    args = parser.parse_args()
    for n in args.n:
        if n < 0:
            parser.error('point counts must be nonnegative')
        found = None
        for m in range(max(0, n // 2), n + 1):
            sample, crossing, count, orbits = search(m, n)
            print('n', n, 'm', m, 'tested', count, 'candidate sets in', orbits,
                  'symmetry classes', 'admissible', sample, 'with proper crossing', crossing, flush=True)
            if sample is not None and found is None:
                found = m
            if n < 4 and found is not None:
                print('minimum', n, found, 'no four-vertex polygon', flush=True)
                break
            if crossing is not None:
                print('minimum', n, found, 'minimum with a proper crossing', m, flush=True)
                break
