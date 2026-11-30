"""Check a spanning five-difference example exactly over F_3^3."""
from fractions import Fraction
from itertools import product

points = tuple(product(range(3), repeat=3))
steps = ((1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 0, 1), (0, 1, 1))

def point_after(x, d, t):
    return tuple((u + t * v) % 3 for u, v in zip(x, d))

def density(test, differences):
    count = sum(point_after(x, d, 1) in test and point_after(x, d, 2) in test
                for x in test for d in differences)
    return Fraction(count, len(test) * len(differences))

def level(x, coefficient):
    return (x[0] * x[1] + sum(a * u for a, u in zip(coefficient, x))) % 3

best = None
for coefficient in points:
    for t in range(3):
        test = {x for x in points if level(x, coefficient) == t}
        if not test:
            continue
        sampled = density(test, steps)
        full = density(test, points)
        result = (sampled - full, sampled, full, len(test), coefficient, t)
        if best is None or best[0] < result[0]:
            best = result
print("gap, sampled density, full density, set size, affine coefficient, level")
print(*best, sep=" | ")
