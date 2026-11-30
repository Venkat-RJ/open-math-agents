"""Query the two-color Ramsey witness on the length-t words over 16 letters."""


RED_DIFFERENCES = frozenset((1, 2, 4, 8, 15))
SECOND_CLASS = frozenset((3, 5, 7, 10, 11))


def base_color(x, y):
    difference = x ^ y
    if difference in RED_DIFFERENCES:
        return 0
    return 1 if difference in SECOND_CLASS else 2


def edge_color(t, x, y):
    """Return 'red' or 'blue' for two distinct indices in range(16**t)."""
    if t < 0 or not (0 <= x < 16**t and 0 <= y < 16**t) or x == y:
        raise ValueError('Expected two distinct vertex indices in range(16**t)')
    shift = ((x ^ y).bit_length() - 1) // 4 * 4
    a, b = (x >> shift) & 15, (y >> shift) & 15
    return 'red' if base_color(a, b) == 0 else 'blue'
