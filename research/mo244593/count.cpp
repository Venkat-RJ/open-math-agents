#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <vector>

struct Counts {
    std::uint64_t all = 0, hole_free = 0;
};

class Enumeration {
public:
    explicit Enumeration(int limit)
        : limit(limit), width(2 * limit + 5), origin(2 * width + width / 2),
          occupied(width * width), seen(width * width),
          counts(limit + 1, std::vector<Counts>(limit + 1)) {}

    void run() {
        seen[origin] = true;
        extend({origin}, 0, 0, 1);
        std::cout << "n,squares,all,hole_free\n";
        for (int n = 1; n <= limit; ++n) {
            for (int squares = 0; squares < n; ++squares) {
                const auto& c = counts[n][squares];
                if (c.all) std::cout << n << ',' << squares << ',' << c.all << ',' << c.hole_free << '\n';
            }
        }
    }

private:
    int limit, width, origin;
    std::vector<bool> occupied, seen;
    std::vector<std::vector<Counts>> counts;

    void extend(std::vector<int> frontier, int size, int squares, int holes) {
        while (!frontier.empty()) {
            int p = frontier.back();
            frontier.pop_back();
            int neighbors = 0, new_vertices = 0, new_squares = 0;
            const std::array<int, 4> offsets{1, width, -1, -width};
            for (int i = 0; i < 4; ++i) {
                int a = offsets[i], b = offsets[(i + 1) % 4];
                bool side = occupied[p+a], other = occupied[p+b], diagonal = occupied[p+a+b];
                neighbors += side;
                new_vertices += !side && !other && !diagonal;
                new_squares += side && other && diagonal;
            }
            int next_holes = holes + 3 - neighbors - new_vertices;
            auto& c = counts[size+1][squares+new_squares];
            ++c.all;
            if (next_holes == 0) ++c.hole_free;
            if (size+1 == limit) continue;

            occupied[p] = true;
            auto old_size = frontier.size();
            for (int d : offsets) {
                int q = p+d;
                if (q < 2*width || (q / width == 2 && q < origin) || seen[q]) continue;
                seen[q] = true;
                frontier.push_back(q);
            }
            extend(frontier, size+1, squares+new_squares, next_holes);
            while (frontier.size() > old_size) {
                seen[frontier.back()] = false;
                frontier.pop_back();
            }
            occupied[p] = false;
        }
    }
};

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    int n = std::atoi(argv[1]);
    if (n < 1 || n > 22) return 2;
    Enumeration(n).run();
}
