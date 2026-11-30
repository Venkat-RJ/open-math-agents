// Check the capped first-turn statistic on exact uniform permutations.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <random>
#include <stdexcept>
#include <vector>

using std::vector;

struct Runs {
    vector<int> rising, falling;
    int lis;
};

Runs profiles(const vector<int>& a) {
    const int n = static_cast<int>(a.size());
    Runs z{vector<int>(n), vector<int>(n), 0};
    vector<int> piles;
    auto insert = [&piles](int value) {
        auto at = std::lower_bound(piles.begin(), piles.end(), value);
        const int length = static_cast<int>(at - piles.begin()) + 1;
        if (at == piles.end()) piles.push_back(value);
        else *at = value;
        return length;
    };
    for (int i = 0; i < n; ++i) z.rising[i] = insert(a[i]);
    z.lis = static_cast<int>(piles.size());
    piles.clear();
    for (int i = n - 1; i >= 0; --i) z.falling[i] = insert(a[i]);
    return z;
}

int capped_length(const Runs& p, int m) {
    if (p.lis <= m) return p.lis;
    int best = 0;
    for (int i = 0; i < static_cast<int>(p.rising.size()); ++i)
        if (p.rising[i] >= m + 1) best = std::max(best, p.falling[i]);
    return std::min(2*m+1, m+best);
}

int exhaustive_length(const vector<int>& a, int m) {
    int best = 0;
    for (int mask = 1; mask < (1 << a.size()); ++mask) {
        int used = 0, last = 0;
        bool ok = true;
        for (int i = 0; i < static_cast<int>(a.size()); ++i) {
            if (!(mask & (1 << i))) continue;
            if (used && (a[i] > last) != (((used-1)/m)%2 == 0)) {
                ok = false;
                break;
            }
            ++used;
            last = a[i];
        }
        if (ok) best = std::max(best,used);
    }
    return best;
}

void check() {
    int checked = 0;
    for (int n = 1; n <= 8; ++n) {
        vector<int> a(n);
        std::iota(a.begin(),a.end(),0);
        do {
            Runs p = profiles(a);
            for (int m = 1; m <= n; ++m) {
                if (capped_length(p,m) != std::min(2*m+1,exhaustive_length(a,m)))
                    throw std::logic_error("first-turn enumeration disagrees");
                ++checked;
            }
        } while (std::next_permutation(a.begin(),a.end()));
    }
    std::cout << "Verified " << checked << " permutation and run-length pairs through n=8.\n";
}

void sample(int n, int trials, double s, std::mt19937_64& rng) {
    const double a = std::pow(n, 1.0/6.0);
    const int m = std::max(1,static_cast<int>(std::floor(2*std::sqrt(n)+s*a)));
    vector<int> w(n), length;
    std::iota(w.begin(),w.end(),0);
    for (int j = 0; j < trials; ++j) {
        std::shuffle(w.begin(),w.end(),rng);
        length.push_back(capped_length(profiles(w),m));
    }
    std::sort(length.begin(),length.end());
    for (double x : {0.,0.5,1.,1.5,2.}) {
        const int limit = m+static_cast<int>(std::floor(x*std::cbrt(n)+1e-10));
        if (limit >= 2*m+1) throw std::logic_error("threshold exceeds verified range");
        auto count = std::upper_bound(length.begin(),length.end(),limit)-length.begin();
        std::cout << n << ' ' << trials << ' ' << m << ' ' << s << ' ' << x << ' ' << count << '\n';
    }
}

int main(int argc, char** argv) {
    if (argc == 2 && std::string(argv[1]) == "--check") { check(); return 0; }
    if (argc != 5) { std::cerr << "Usage: check SIZE TRIALS SHIFT SEED, or check --check\n"; return 2; }
    std::mt19937_64 rng(std::strtoull(argv[4],nullptr,10));
    sample(std::atoi(argv[1]),std::atoi(argv[2]),std::atof(argv[3]),rng);
}
