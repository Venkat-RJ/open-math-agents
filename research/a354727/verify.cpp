#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <string>
#include <numeric>
#include <set>
#include <vector>

// Deliberately independent of prime factorization or compressed bitmaps.
// For each previous value, test all remaining positive numbers in ascending
// order, checking Euclid's gcd and the exact signed difference.
int main(int argc, char **argv) {
    if (argc != 3 && (argc != 4 || std::string(argv[3]) != "--all")) return 2;
    const bool all = argc == 4;
    int count = std::atoi(argv[1]), limit = std::atoi(argv[2]);
    if (count < 2 || count > limit || limit > 200000000) return 2;
    std::set<int> unused, differences = {1};
    for (int k = 3; k <= limit; ++k) unused.insert(k);
    int previous = 2, largest = 2;
    std::cout << "prefix 1 1\nprefix 2 2\nfixed 1\nfixed 2\n";
    for (int n = 3; n <= count; ++n) {
        auto it = std::find_if(unused.begin(),unused.end(),[&](int candidate) {
            return std::gcd(candidate,previous)>1 &&
                   differences.count(candidate-previous)==0;
        });
        if (it == unused.end()) return 3;
        int term = *it;
        unused.erase(it);
        differences.insert(term-previous);
        if (all || n <= 75) std::cout << "prefix " << n << ' ' << term << '\n';
        if (n == term) std::cout << "fixed " << n << '\n';
        largest = std::max(largest,term);
        if (n % 100000 == 0 || n == count)
            std::cout << "checkpoint " << n << ' ' << term << ' ' << largest
                      << ' ' << *unused.begin() << '\n';
        previous = term;
    }
}
