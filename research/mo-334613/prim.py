"""Dense Prim with symmetric endpoint weight queries and a linear-size table."""


def minimum_tree(n, weight):
    """Return n-1 pairs of endpoint indices for a complete graph on range(n)."""
    if n < 0:
        raise ValueError('The vertex count must be nonnegative')
    if n < 2:
        return []
    visited = [False] * n
    visited[0] = True
    parent = [0] * n
    key = [None] + [weight(0, y) for y in range(1, n)]
    edges = []
    for _ in range(n - 1):
        b = min((y for y in range(n) if not visited[y]), key=key.__getitem__)
        edges.append((parent[b], b))
        visited[b] = True
        for y in range(n):
            if not visited[y]:
                distance = weight(b, y)
                if distance < key[y]:
                    parent[y], key[y] = b, distance
    return edges
