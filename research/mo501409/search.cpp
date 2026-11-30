#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>

using Word = std::uint64_t;
using Number = std::int64_t;

std::vector<Number> prefix_sums(Number bound) {
    std::vector<Number> primes;
    std::vector<Number> sums;
    Number total = 0;
    for (Number x = 2; total < bound; ++x) {
        bool prime = true;
        for (Number p : primes) {
            if (p * p > x) break;
            if (x % p == 0) { prime = false; break; }
        }
        if (prime) {
            primes.push_back(x);
            total += x;
            if (total <= bound) sums.push_back(total);
        }
    }
    return sums;
}

// Count (i,j,k) with i >= j. At exceptional n this also prints exact witnesses.
Number exact_count(Number n, const std::vector<Number>& sums, bool witnesses = false) {
    Number count = 0;
    for (Number k = 0; k < static_cast<Number>(sums.size()) && 2*sums[k]+4 <= n; ++k) {
        Number target = n - 2*sums[k];
        Number j = 0;
        Number i = std::upper_bound(sums.begin(), sums.end(), target-2) - sums.begin() - 1;
        while (j <= i) {
            Number value = sums[i] + sums[j];
            if (value == target) {
                ++count;
                if (witnesses)
                    std::cout << "  " << n << " = S(" << i+1 << ") + S("
                              << j+1 << ") + 2*S(" << k+1 << ")\n";
            }
            if (value <= target) ++j;
            if (value >= target) --i;
        }
    }
    return count;
}

int main(int argc, char** argv) {
    if (argc != 2) { std::cerr << "Usage: search upper_bound\n"; return 1; }
    const Number bound = std::stoll(argv[1]);
    if (bound < 1 || bound > 4000000000LL) { std::cerr << "Expected 1 to 4000000000\n"; return 1; }
    const auto sums = prefix_sums(bound);
    std::vector<Word> pair(bound / 64 + 1);
    for (Number x : sums) {
        for (Number y : sums) {
            if (y > x || x+y > bound) break;
            pair[(x+y)/64] |= Word{1} << ((x+y)%64);
        }
    }
    // w represents {64*w,...,64*w+63}. For each k, shift the pair-sum set
    // by 2*S(k). A bit in two has witnesses with distinct k.
    constexpr Number width = 32;
    Number last_zero = 0, last_one = 0, zero_count = 0, one_count = 0;
    Number exact_checks = 0, max_k = 0;
    std::vector<Number> unique_after_10000;
    for (Number block = 0; block <= bound/64; block += width) {
        std::array<Word, width> one{}, two{};
        Number words = std::min<Number>(width, bound/64+1-block);
        Number upper = std::min<Number>((block+words)*64-1, bound);
        for (Number k = 0; k < static_cast<Number>(sums.size()); ++k) {
            Number shift = 2*sums[k];
            if (shift+4 > upper) break;
            const Number delta = shift / 64, bits = shift % 64;
            Word common = ~Word{0};
            for (Number j = std::max<Number>(0,delta-block); j < words; ++j) {
                Number from = block+j-delta;
                Word mask = pair[from] << bits;
                if (bits && from > 0) mask |= pair[from-1] >> (64-bits);
                two[j] |= one[j] & mask;
                one[j] |= mask;
            }
            if ((k % 16) == 15) {
                for (Number j = 0; j < words; ++j) common &= two[j];
                if (common == ~Word{0}) {
                    max_k = std::max(max_k, k+1);
                    break;
                }
            }
        }
        for (Number j = 0; j < words; ++j) {
            Word remaining = ~two[j];
            while (remaining) {
                unsigned bit = __builtin_ctzll(remaining);
                remaining &= remaining-1;
                Number n = (block+j)*64+bit;
                if (n == 0 || n > bound) continue;
                ++exact_checks;
                Number count = exact_count(n,sums);
                if (!count) { ++zero_count; last_zero=n; }
                if (count==1) {
                    ++one_count; last_one=n;
                    if (n >= 10000) unique_after_10000.push_back(n);
                }
            }
        }
    }
    std::cout << "bound=" << bound << " prefixes=" << sums.size()
              << " missing=" << zero_count << " largest_missing=" << last_zero
              << " unique=" << one_count << " largest_unique=" << last_one
              << " exact_checks=" << exact_checks << " maximum_early_stop_prefix=" << max_k << '\n';
    std::cout << "unique_for_n_at_least_10000:";
    for (Number n : unique_after_10000) std::cout << ' ' << n;
    std::cout << '\n';
    for (Number n : {5339,5340,27968,27986})
        if (n<=bound) std::cout << "count(" << n << ")=" << exact_count(n,sums) << '\n';
}
