// Independent five-vertex census by deleting nest vertices.
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <vector>

bool nested(unsigned v, unsigned family, unsigned n) {
    unsigned previous = 0;
    // A subset always has a lower mask than any strict superset.
    for (unsigned e = 1; e < (1u << n); ++e) {
        if (!(e & (1u << v)) || !(family & (1u << e))) continue;
        if ((previous & e) != previous) return false;
        previous = e;
    }
    return true;
}

unsigned remove_vertex(unsigned v, unsigned family) {
    unsigned result = 0;
    const unsigned low = (1u << v) - 1;
    while (family) {
        unsigned e = std::countr_zero(family);
        family &= family-1;
        unsigned projected = (e & low) | ((e >> 1) & ~low);
        result |= 1u << projected;
    }
    return result;
}

int main() {
    std::vector<bool> smaller(2, true);
    std::cout << "0 1 2\n";
    for (unsigned n = 1; n <= 5; ++n) {
        const unsigned size = 1u << n;
        std::vector<unsigned> relevant;
        unsigned free = 0;
        for (unsigned e=0; e<size; ++e) {
            if (std::popcount(e)<=1 || e==size-1) ++free;
            else relevant.push_back(e);
        }
        std::vector<bool> current;
        if (n<5) current.resize(1u << size);
        unsigned coreCount = 0;
        unsigned family = 0;
        for (unsigned encoded=0; encoded<(1u<<relevant.size()); ++encoded) {
            if (encoded) family ^= 1u << relevant[std::countr_zero(encoded)];
            bool ok = false;
            for (unsigned v=0; v<n && !ok; ++v) {
                if (nested(v,family,n) && smaller[remove_vertex(v,family)]) ok = true;
            }
            if (ok) ++coreCount;
            if (n<5) {
                unsigned freeMask = 0;
                for (unsigned e=0; e<size; ++e)
                    if (std::popcount(e)<=1 || e==size-1) freeMask |= 1u << e;
                unsigned mask = freeMask;
                for (;;) {
                    current[family | mask] = ok;
                    if (!mask) break;
                    mask = (mask-1) & freeMask;
                }
            }
        }
        std::uint64_t all = std::uint64_t(coreCount) << free;
        std::cout << n << ' ' << all/2 << ' ' << all << std::endl;
        smaller.swap(current);
    }
}
