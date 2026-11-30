#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <limits>
#include <vector>

using Word = std::uint64_t;

struct Bitset {
    std::vector<Word> words;

    explicit Bitset(int length) : words((length + 63) / 64 + 2) {}
    void set(int x) { words[x / 64] |= Word(1) << (x % 64); }
    bool get(int x) const { return (words[x / 64] >> (x % 64)) & 1; }
    Word slice(int x) const {
        int offset = x % 64;
        Word result = words[x / 64] >> offset;
        if (offset != 0) result |= words[x / 64 + 1] << (64 - offset);
        return result;
    }
};

// When a prime p divides the previous value, both an eligible successor and
// its signed difference are multiples of p. Indexing by multiples of p lets
// the two exclusion tests examine the same 64 candidates in one operation.
struct PrimeTable {
    int p, limit, zero;
    Bitset values, differences;
    PrimeTable(int prime, int bound)
        : p(prime), limit(bound / prime), zero(limit + 65),
          values(limit + 65), differences(2 * zero + 65) {}

    int firstEligible(int previous, int start) const {
        const int qprev = previous / p;
        for (int q = start; q <= limit; q += 64) {
            Word free = ~(values.slice(q) | differences.slice(zero + q - qprev));
            if (free) {
                int t = q + __builtin_ctzll(free);
                if (t <= limit) return p * t;
                break;
            }
        }
        return std::numeric_limits<int>::max();
    }
};

int main(int argc, char **argv) {
    if (argc != 3 && (argc != 4 || std::string(argv[3]) != "--all")) return 2;
    const bool all = argc == 4;
    const int steps = std::atoi(argv[1]), limit = std::atoi(argv[2]);
    if (steps < 2 || steps > limit || limit > 200000000) return 2;
    // The smallest factor is needed only when factoring a newly seen value
    // or difference. Zero indicates a prime after the sieve has finished.
    std::vector<int> spf(limit + 1);
    for (int p = 2; p <= limit / p; ++p)
        if (spf[p] == 0)
            for (int j = p * p; j <= limit; j += p)
                if (spf[j] == 0) spf[j] = p;
    std::vector<int> first(limit + 1, 1);
    Bitset taken(limit + 1), delta(2 * limit + 1);
    std::vector<PrimeTable> tables;
    std::vector<int> tableIndex(128, -1);
    for (int p = 2; p <= limit && p < int(tableIndex.size()); ++p)
        if (spf[p] == 0) {
            tableIndex[p] = int(tables.size());
            tables.emplace_back(p, limit);
        }
    auto factors = [&](int x, auto action) {
        while (x > 1) {
            int p = spf[x] == 0 ? x : spf[x];
            action(p);
            do { x /= p; } while (x % p == 0);
        }
    };
    auto take = [&](int x) {
        taken.set(x);
        factors(x, [&](int p) {
            if (p < int(tableIndex.size()))
                tables[tableIndex[p]].values.set(x / p);
        });
    };
    auto markDifference = [&](int difference) {
        delta.set(limit + difference);
        factors(std::abs(difference), [&](int p) {
            if (p < int(tableIndex.size())) {
                auto &table = tables[tableIndex[p]];
                table.differences.set(table.zero + difference / p);
            }
        });
    };
    int previous = 2, maximum = 2, missing = 3;
    take(1); take(2); markDifference(1);
    std::cout << "prefix 1 1\nprefix 2 2\nfixed 1\nfixed 2\n";
    for (int n = 3; n <= steps; ++n) {
        int best = std::numeric_limits<int>::max();
        factors(previous, [&](int p) {
            int &q = first[p];
            while (q <= limit / p && taken.get(q * p)) ++q;
            if (q > limit / p || static_cast<std::int64_t>(q) * p >= best) return;
            if (p < int(tableIndex.size())) {
                best = std::min(best, tables[tableIndex[p]].firstEligible(previous, q));
                return;
            }
            for (int i = q; i <= limit / p && static_cast<std::int64_t>(i) * p < best; ++i) {
                int k = i * p;
                if (!taken.get(k) && !delta.get(limit + k - previous)) {
                    best = k;
                    break;
                }
            }
        });
        if (best == std::numeric_limits<int>::max()) {
            std::cerr << "Increase the candidate ceiling at term " << n << '\n';
            return 3;
        }
        assert(!taken.get(best) && !delta.get(limit + best - previous));
        take(best); markDifference(best - previous);
        maximum = std::max(maximum, best);
        if (all || n <= 75) std::cout << "prefix " << n << ' ' << best << '\n';
        if (best == n) std::cout << "fixed " << n << '\n' << std::flush;
        if ((n % 100000 == 0) || n == steps) {
            while (missing <= limit && taken.get(missing)) ++missing;
            std::cout << "checkpoint " << n << ' ' << best << ' ' << maximum
                      << ' ' << missing << '\n' << std::flush;
        }
        previous = best;
    }
}
