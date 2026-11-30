"""Independent direct enumeration of all triples through one million."""
from itertools import accumulate
from math import isqrt

bound = 1_000_000
sieve = bytearray([1]) * 5000
sieve[:2] = bytes(2)
for p in range(2, isqrt(4999) + 1):
    if sieve[p]:
        sieve[p*p::p] = bytes(len(sieve[p*p::p]))
sums = list(accumulate(p for p, prime in enumerate(sieve) if prime))
assert sums[-1] > bound
counts = bytearray(bound + 1)
for x in sums:
    for y in sums:
        if y > x or x + y + 4 > bound:
            break
        for z in sums:
            value = x + y + 2 * z
            if value > bound:
                break
            counts[value] = min(2, counts[value] + 1)
missing = [n for n in range(1, bound + 1) if counts[n] == 0]
unique = [n for n in range(1, bound + 1) if counts[n] == 1]
print(f"bound={bound} missing={len(missing)} largest_missing={missing[-1]}")
print(f"unique={len(unique)} largest_unique={unique[-1]}")
print("unique_for_n_at_least_10000:", *(n for n in unique if n >= 10000))
assert (len(missing), missing[-1], len(unique), unique[-1]) == (109, 5339, 264, 27986)
