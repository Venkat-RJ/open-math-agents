"""Check the inverse search against permutation determinants of t C + Cᵀ."""
from collections import defaultdict
from itertools import combinations, permutations, product

from inverse_quiver import charpoly, connected, coxeter_matrix, freeze, realize, representatives


def determinant(matrix):
    n = len(matrix)
    total = 0
    for perm in permutations(range(n)):
        term = (-1) ** sum(a > b for a, b in combinations(perm, 2))
        for row, col in enumerate(perm):
            term *= matrix[row][col]
        total += term
    return total


def path_matrix(arrows):
    n = len(arrows)
    adjacency = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    paths = [row[:] for row in adjacency]
    for _ in range(1, n):
        adjacency = [[sum(adjacency[i][k] * arrows[k][j] for k in range(n))
                      for j in range(n)] for i in range(n)]
        paths = [[s + a for s, a in zip(row, more)] for row, more in zip(paths, adjacency)]
    return paths


def verify():
    examined = 0
    checked_fibers = 0
    for n in range(1, 5):
        pairs = list(combinations(range(n), 2))
        expected = defaultdict(set)
        for values in product(range(3), repeat=len(pairs)):
            arrows = [[0] * n for _ in range(n)]
            for (i, j), value in zip(pairs, values):
                arrows[i][j] = value
            paths = path_matrix(arrows)
            polynomial = charpoly(coxeter_matrix(arrows))
            for x in range(n + 1):
                value = 0
                for coefficient in polynomial:
                    value = value * x + coefficient
                assert value == determinant([[x * paths[i][j] + paths[j][i]
                                              for j in range(n)] for i in range(n)])
            if connected(arrows):
                expected[polynomial].add(freeze(arrows))
            examined += 1
        for polynomial, matrices in expected.items():
            # n - p[n-1] < 9 forces every multiplicity to be at most 2.
            if n - polynomial[1] < 9:
                assert set(realize(polynomial)) == matrices
                checked_fibers += 1
    example = [1, -5, -5, 1]
    assert len(list(realize(example))) == 6
    assert len(representatives(realize(example))) == 2
    assert len(representatives(realize([1, 1, 1, 1]))) == 1
    assert not list(realize([1, 5, 1]))
    print(f"{examined} matrices independently checked, {checked_fibers} full fibers matched.")
    print("x^3 - 5x^2 - 5x + 1 has six topological labelings in two reflection classes.")


if __name__ == "__main__":
    verify()
