"""Reconstruct finite connected acyclic quivers from their Coxeter polynomial."""

import argparse
from collections import deque
from itertools import combinations, permutations
import json
from math import isqrt


def freeze(rows):
    return tuple(tuple(row) for row in rows)


def connected(arrows):
    n = len(arrows)
    reached = {0}
    queue = [0]
    while queue:
        i = queue.pop()
        for j in range(n):
            if j not in reached and (arrows[i][j] or arrows[j][i]):
                reached.add(j)
                queue.append(j)
    return len(reached) == n


def coxeter_matrix(arrows):
    """The input has only strictly upper triangular entries."""
    n = len(arrows)
    paths = [[int(i == j) for j in range(n)] for i in range(n)]
    for i in reversed(range(n)):
        for k in range(i + 1, n):
            for j in range(k, n):
                paths[i][j] += arrows[i][k] * paths[k][j]
    return [[sum(arrows[i][k] * paths[j][k] for k in range(i + 1, n))
             - paths[j][i] for j in range(n)] for i in range(n)]


def charpoly(matrix):
    """Faddeev-LeVerrier over the integers, highest coefficient first."""
    n = len(matrix)
    previous = [[int(i == j) for j in range(n)] for i in range(n)]
    coefficients = [1]
    for k in range(1, n + 1):
        product = [[sum(a * b for a, b in zip(row, column))
                    for column in zip(*previous)] for row in matrix]
        trace = sum(product[i][i] for i in range(n))
        coefficient, remainder = divmod(-trace, k)
        assert remainder == 0
        coefficients.append(coefficient)
        for i in range(n):
            product[i][i] += coefficient
        previous = product
    return tuple(coefficients)


def realize(coefficients):
    """Yield all matrices in topological order, counting different labels."""
    n = len(coefficients) - 1
    if n < 1 or coefficients[0] != 1 or coefficients[-1] != 1:
        return
    budget = n - coefficients[1]
    if budget < n - 1:
        return
    pairs = list(combinations(range(n), 2))
    arrows = [[0] * n for _ in range(n)]

    def visit(slot, remaining):
        if slot == len(pairs):
            if connected(arrows) and charpoly(coxeter_matrix(arrows)) == tuple(coefficients):
                yield freeze(arrows)
            return
        i, j = pairs[slot]
        for multiplicity in range(isqrt(remaining) + 1):
            arrows[i][j] = multiplicity
            yield from visit(slot + 1, remaining - multiplicity ** 2)
        arrows[i][j] = 0

    yield from visit(0, budget)


def canonical(arrows):
    n = len(arrows)
    return min(tuple(tuple(arrows[i][j] for j in order) for i in order)
               for order in permutations(range(n)))


def reflection_class(arrows):
    """Find the isomorphism classes reachable by reflecting sources or sinks."""
    start = canonical(arrows)
    reached = {start}
    queue = deque([start])
    while queue:
        current = queue.popleft()
        for v in range(len(current)):
            if any(current[v]) and any(row[v] for row in current):
                continue
            reflected = [list(row) for row in current]
            for w in range(len(current)):
                reflected[v][w], reflected[w][v] = current[w][v], current[v][w]
            key = canonical(reflected)
            if key not in reached:
                reached.add(key)
                queue.append(key)
    return reached


def representatives(matrices):
    """Give one representative per derived class, using Happel's criterion."""
    remaining = {canonical(matrix) for matrix in matrices}
    classes = []
    while remaining:
        seed = min(remaining)
        classes.append(seed)
        remaining -= reflection_class(seed)
    return classes


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("coefficients", nargs="+", type=int,
                        help="coefficients from highest degree through constant")
    parser.add_argument("--classes", action="store_true",
                        help="group by source/sink reflection and vertex relabeling")
    args = parser.parse_args()
    matrices = list(realize(args.coefficients))
    result = {"topologically_labeled_count": len(matrices), "realizations": matrices}
    if args.classes:
        result["derived_class_representatives"] = representatives(matrices)
    print(json.dumps(result))
