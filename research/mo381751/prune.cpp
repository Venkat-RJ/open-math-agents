// Enumerate survivors of two necessary conditions for zero-area-free grid embeddings.
// Input: grid side and target cardinality. Output: each survivor as lexicographic site IDs.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <stdexcept>
#include <utility>
#include <vector>

struct PairLine { int direction, intercept; };

class GridPruning {
    int side, target, sites;
    std::vector<std::pair<int,int>> xy;
    std::vector<PairLine> pairs;
    std::vector<std::int8_t> orientation;
    std::vector<int> intercepts, chosen;
    const int empty = 1000000000;
    long long survivors = 0;

    int turn(int a, int b, int c) const {
        return orientation[(a * sites + b) * sites + c];
    }

    // The five sites arrive in lexicographic order. A strictly convex five-set has
    // five distinct vertices on its lower and upper monotone hulls together.
    bool convexFive(std::array<int,5> ids) const {
        int total = 0;
        for (int sign : {-1,1}) {
            int hull[5], length = 0;
            for (int site : ids) {
                while (length >= 2 && sign*turn(hull[length-2],hull[length-1],site) <= 0) --length;
                hull[length++] = site;
            }
            total += length - 1;
        }
        return total == 5;
    }

    bool createsPentagon(int site) const {
        int size = static_cast<int>(chosen.size());
        for (int a = 0; a < size; ++a)
            for (int b = a+1; b < size; ++b)
                for (int c = b+1; c < size; ++c)
                    for (int d = c+1; d < size; ++d)
                        if (convexFive({chosen[a],chosen[b],chosen[c],chosen[d],site})) return true;
        return false;
    }

    void extend(int start) {
        if (static_cast<int>(chosen.size()) == target) {
            for (int a : chosen) std::cout << a << ' ';
            std::cout << '\n';
            ++survivors;
            return;
        }
        const int last = sites - (target - static_cast<int>(chosen.size()));
        for (int site = start; site <= last; ++site) {
            std::array<int,64> added;
            int changes = 0;
            bool allowed = true;
            for (int prev : chosen) {
                auto line = pairs[prev*sites+site];
                int& stored = intercepts[line.direction];
                if (stored == empty) {
                    stored = line.intercept;
                    added[changes++] = line.direction;
                } else if (stored != line.intercept) {
                    allowed = false;
                    break;
                }
            }
            if (allowed && !createsPentagon(site)) {
                chosen.push_back(site);
                extend(site+1);
                chosen.pop_back();
            }
            while (changes) intercepts[added[--changes]] = empty;
        }
    }

public:
    GridPruning(int side_, int target_) : side(side_), target(target_), sites((side+1)*(side+1)),
        pairs(sites*sites), orientation(sites*sites*sites) {
        for (int x=0;x<=side;++x) for (int y=0;y<=side;++y) xy.emplace_back(x,y);
        std::map<std::pair<int,int>,int> slopes;
        for (int a=0;a<sites;++a) {
            auto [x,y]=xy[a];
            for (int b=a+1;b<sites;++b) {
                auto [u,v]=xy[b];
                int dx=u-x,dy=v-y,g=std::gcd(dx,dy);
                auto dir=std::make_pair(dx/g,dy/g);
                int index=static_cast<int>(slopes.size());
                auto it=slopes.emplace(dir,index).first;
                pairs[a*sites+b]={it->second,dir.first*y-dir.second*x};
                for(int c=b+1;c<sites;++c) {
                    auto [p,q]=xy[c];
                    int det=dx*(q-y)-dy*(p-x);
                    orientation[(a*sites+b)*sites+c]=(det>0)-(det<0);
                }
            }
        }
        intercepts.assign(slopes.size(),empty);
    }
    void run() { extend(0); std::cerr << "side " << side << " points " << target << " survivors " << survivors << '\n'; }
};

int main(int argc,char** argv) {
    if (argc != 3) return 2;
    int side=std::stoi(argv[1]),target=std::stoi(argv[2]);
    if (side<0 || side>15 || target<0 || target>64) return 2;
    GridPruning(side,target).run();
}
