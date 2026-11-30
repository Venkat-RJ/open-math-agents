// Consume the graph6 stream produced by nauty geng, verifying the maximum
// degree, exact diameter, and edge count independently of the generator.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <string>

int main(int argc, char** argv) {
    if (argc != 4) return 2;
    const int n = std::stoi(argv[1]);
    const int edge_limit = std::stoi(argv[2]);
    const int max_degree = std::stoi(argv[3]);
    std::uint64_t tested = 0, valid = 0;
    std::string first, line;
    while (std::getline(std::cin, line)) {
        if (line.empty() || static_cast<int>(line[0]) - 63 != n) return 3;
        if (line.size() != 1 + (n*(n-1)/2 + 5)/6) return 4;
        std::array<unsigned int, 32> adj{};
        int at = 0, size = 0;
        for (int v = 1; v < n; ++v) for (int u = 0; u < v; ++u, ++at) {
            if ((line[1+at/6]-63) & (32 >> (at%6))) {
                adj[u] |= 1U<<v;
                adj[v] |= 1U<<u;
                ++size;
            }
        }
        ++tested;
        if (size != edge_limit) return 5;
        int delta = 0;
        for (int v=0; v<n; ++v) delta=std::max(delta,__builtin_popcount(adj[v]));
        if (delta > max_degree) return 6;
        bool all = size < n*(n-1)/2;
        for (int u=0; all && u<n; ++u) {
            unsigned int reach = (1U<<u) | adj[u], neighbors=adj[u];
            while (neighbors) {
                reach |= adj[__builtin_ctz(neighbors)];
                neighbors &= neighbors-1;
            }
            all = reach == (1U<<n)-1;
        }
        if (all) {
            ++valid;
            if (first.empty()) first = line;
        }
    }
    std::cout << n << " " << edge_limit << " " << tested << " " << valid << " " << first << "\n";
}
