"""Check exact finite stochastic comparisons and report the two means."""
from collections import defaultdict
from csv import DictReader
from fractions import Fraction
from pathlib import Path
import sys

def compare(path):
    rows = defaultdict(list)
    with open(path) as source:
        for record in DictReader(source):
            n, q, total, simple = map(int, record.values())
            rows[n].append((q, total, simple))
    for n, bins in rows.items():
        all_count = sum(a for _, a, _ in bins)
        free_count = sum(b for _, _, b in bins)
        mean = Fraction(sum(q*a for q, a, _ in bins), all_count)
        conditioned = Fraction(sum(q*b for q, _, b in bins), free_count)
        for q, _, _ in bins[1:]:
            a_tail = sum(a for t, a, _ in bins if t >= q)
            b_tail = sum(b for t, _, b in bins if t >= q)
            diff = all_count*b_tail - free_count*a_tail
            assert diff > 0 if n >= 7 else diff == 0
        print(n, all_count, free_count, mean, conditioned, sep='\t')

if __name__ == '__main__':
    compare(sys.argv[1] if len(sys.argv)>1 else Path(__file__).with_name('counts.csv'))
