"""Construct a simple 3-uniform hypergraph and compare binary cycle bases."""
from itertools import combinations
from random import Random


def popcount(x):
    return bin(x).count("1")


def encode(rows, n):
    """Parity checks are Python integers with one bit for each input coordinate."""
    m = len(rows)
    if m < 2:
        raise ValueError("append zero rows until there are at least two")
    edges = []
    real_start = 2 * n * m
    for j in range(n):
        for i, row in enumerate(rows):
            for b in range(2):
                current = 2 * (j * m + i)
                bridge = 2 * (j * m + ((i if b else i - 1) % m)) + 1
                external = i if b == 0 and row >> j & 1 else m
                edges.append((current, bridge, real_start + external))
    return edges


def insert(pivots, vector):
    """Reduce by leading coordinates. Return whether the span grew."""
    while vector:
        lead = vector.bit_length() - 1
        if lead not in pivots:
            pivots[lead] = vector
            return True
        vector ^= pivots[lead]
    return False


def kernel_basis(columns):
    """Dependencies among columns by binary Gaussian elimination."""
    pivots = {}
    basis = []
    for i, column in enumerate(columns):
        support = 1 << i
        while column:
            lead = column.bit_length() - 1
            if lead not in pivots:
                pivots[lead] = (column, support)
                break
            saved, expression = pivots[lead]
            column ^= saved
            support ^= expression
        else:
            basis.append(support)
    return basis


def words(basis):
    result = [0]
    for word in basis:
        result += [x ^ word for x in result]
    return result


def minimum_basis(columns):
    """Polynomial for bounded binary nullity d; enumerate its 2^d codewords."""
    basis = kernel_basis(columns)
    result = []
    pivots = {}
    for word in sorted(words(basis)[1:], key=popcount):
        if insert(pivots, word):
            result.append(word)
            if len(result) == len(basis):
                break
    return result


def verify(rows, n):
    m = len(rows)
    edges = encode(rows, n)
    assert len(edges) == len(set(map(frozenset, edges))) == 2 * m * n
    assert all(len(set(e)) == 3 for e in edges)
    columns = [sum((row >> j & 1) << i for i, row in enumerate(rows)) for j in range(n)]
    output = [sum(1 << v for v in edge) for edge in edges]
    expected = [x for x in range(1 << n) if all(popcount(x & row) % 2 == 0 for row in rows)]
    factor = 2 * m
    mask = (1 << factor) - 1

    def replicate(x):
        return sum(mask << (factor * j) for j in range(n) if x >> j & 1)

    assert set(words(kernel_basis(output))) == {replicate(x) for x in expected}
    assert all(popcount(replicate(x)) == factor * popcount(x) for x in expected)
    answer = minimum_basis(output)
    original = minimum_basis(columns)
    assert sum(map(popcount, answer)) == factor * sum(map(popcount, original))
    if answer:
        lightest = min(answer, key=popcount)
        recovered = sum(((lightest >> (factor * j)) & 1) << j for j in range(n))
        assert recovered in expected and recovered != 0
        assert popcount(recovered) == min(popcount(x) for x in expected if x)
    if 2 <= len(original) <= 3:
        optimum = min(
            sum(map(popcount, choice))
            for choice in combinations(expected[1:], len(original))
            if len(set(words(choice))) == len(expected)
        )
        assert optimum == sum(map(popcount, original))


if __name__ == "__main__":
    cases = 0
    for m, n in [(2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (3, 3)]:
        for matrix in range(1 << (m * n)):
            verify([(matrix >> (i * n)) & ((1 << n) - 1) for i in range(m)], n)
            cases += 1
    rng = Random(353013)
    for _ in range(100):
        m, n = rng.randrange(2, 11), rng.randrange(1, 11)
        verify([rng.randrange(1 << n) for _ in range(m)], n)
        cases += 1
    print(f"{cases} parity-check matrices verified")
