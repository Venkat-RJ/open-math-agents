"""Compare division of Taylor series with weighted partitions of explicit labels."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import factorial, gcd


def mu(n):
    sign = 1
    p = 2
    while p*p <= n:
        if n % p == 0:
            n //= p
            sign = -sign
            if n % p == 0:
                return 0
        p += 1
    return -sign if n > 1 else sign


def coefficients(m, e, d, k):
    # Build the original Li_m(1-exp(-e t)), without factoring out its first power.
    def multiply(a, b):
        return [sum(a[i]*b[r-i] for i in range(r+1)) for r in range(k+2)]
    gap = [Q(0)] + [-Q((-e)**i, factorial(i)) for i in range(1,k+2)]
    den = [Q(0)] + [-Q((-d)**i, factorial(i)) for i in range(1,k+2)]
    power = [1] + [0]*(k+1)
    numerator = [Q(0)]*(k+2)
    for j in range(1,k+2):
        power = multiply(power, gap)
        numerator = [u + v / Q(j)**m for u, v in zip(numerator,power)]
    result = []
    for i in range(k+1):
        t = numerator[i+1] - sum(result[r]*den[i+1-r] for r in range(i))
        result.append(t/den[1])
    return [v * factorial(i) for i,v in enumerate(result)]


@lru_cache(None)
def structures(k):
    # Each word assigns every label to V, the ordered P's, or the ordered Q's.
    counts = {}
    for b in range(k+1):
        for assignment in product(range(b+1), repeat=k):
            sizes = tuple(assignment.count(i) for i in range(b+1))
            if all(sizes[1:]):
                counts[sizes] = counts.get(sizes,0) + 1
    return counts


def label_count(m, e, d, k):
    ans = Q(0)
    for sizes, ways in structures(k).items():
        r, blocks = sizes[0], sizes[1:]
        for j in range(len(blocks)+1):
            value = Q(ways * e * (-e)**r, (r+1)*d) / Q(j+1)**m
            for size in blocks[:j]:
                value *= -(-e)**size
            for size in blocks[j:]:
                value *= -Q((-d)**size, size+1)
            ans += value
    return ans


if __name__ == '__main__':
    count = 0
    for n in range(1,16):
        divisors = [d for d in range(1,n+1) if n%d == 0]
        for m in range(-3,4):
            expected = [coefficients(m,mu(d),d,5) for d in divisors]
            for k in range(6):
                got = sum(label_count(m,mu(d),d,k) for d in divisors)
                assert got == sum(row[k] for row in expected), (n,m,k,got)
                if k == 0:
                    assert got == Q(sum(gcd(a,n) == 1 for a in range(n)),n)
                count += 1
    print(f'{count} complete divisor sums agree by formal division and explicit assignments of labels.')
    print('n=2, m=-1:', [str(sum(label_count(-1,mu(d),d,k) for d in [1,2])) for k in range(6)])
