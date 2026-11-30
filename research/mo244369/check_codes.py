"""Verify minimum words and the four-coordinate monomial stabilizer by enumeration."""
from itertools import permutations, product
from math import factorial


def words(m):
    return {free + (v,)*(m+2) for free in product(range(5), repeat=m) for v in range(5)}


for m in range(1,5):
    code = words(m)
    n = 2*m+2
    counts = [0]*(n+1)
    for word in code:
        counts[sum(x != 0 for x in word)] += 1
    assert len(code) == 5**(m+1) and counts[1] == 4*m
    assert all(any(word[i] for word in code) for i in range(n))
    bound = 4**(m+1) * factorial(m) * factorial(m+2)
    assert bound >= factorial(n)
    print(f'n={n}, dimension={m+1}, minimum weight=1, minimum words={counts[1]}, symmetry lower bound={bound}')

code = words(1)
basis = [(1,0,0,0),(0,1,1,1)]
total = 0
for perm in permutations(range(4)):
    for scalars in product(range(1,5),repeat=4):
        if all(tuple(scalars[i]*w[perm[i]]%5 for i in range(4)) in code for w in basis):
            total += 1
assert total == 96
print(f'All 6144 ambient monomial transformations checked; stabilizer order={total}')
