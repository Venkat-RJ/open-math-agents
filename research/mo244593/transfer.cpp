#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <unordered_map>
#include <vector>

using Bits = std::uint64_t;
using Count = std::uint64_t;
struct Bin { Count all = 0, free = 0; };
struct Transition { Bits boundary; bool closed_hole; bool end_connected; };

struct Sets {
    std::array<int, 24> parent{};
    Sets() { for (int i=0; i<24; ++i) parent[i]=i; }
    int find(int i) {
        while (i != parent[i]) { parent[i] = parent[parent[i]]; i = parent[i]; }
        return i;
    }
    void join(int i, int j) { parent[find(i)] = find(j); }
};

class Transfer {
    const int width, limit, mask_bits;
    std::vector<std::vector<Bin>>& histogram;
    std::unordered_map<Bits, std::vector<Transition>> cache;

    // The low bits encode occupied sites in the last row. Every column also has
    // a component label. Zero represents empty cells connected to the exterior.
    Transition step(Bits before, int next) const {
        Sets sets;
        const int prev = before & mask_bits, outside = 2*width;
        std::array<int, 24> representative;
        representative.fill(-1);
        representative[0] = outside;
        for (int i=0; i<width; ++i) {
            int label = (before >> (width+4*i)) & 15;
            if (representative[label] < 0) representative[label] = i;
            sets.join(i, representative[label]);
            if (((prev ^ next) & (1<<i)) == 0) sets.join(i, width+i);
            if (i && ((next>>i)&1) == ((next>>(i-1))&1)) sets.join(width+i-1, width+i);
            if ((i==0 || i+1==width) && !(next & (1<<i))) sets.join(width+i, outside);
        }
        std::array<bool, 24> alive{};
        alive[sets.find(outside)] = true;
        for (int i=0; i<width; ++i) alive[sets.find(width+i)] = true;
        bool hole = false;
        for (int i=0; i<width; ++i) {
            if (!alive[sets.find(i)]) {
                if (prev & (1<<i)) return {0,false,false};
                hole = true;
            }
        }
        std::array<int, 24> label;
        label.fill(-1);
        label[sets.find(outside)] = 0;
        int next_label=1, filled_component=-1;
        bool connected=true;
        Bits after=next;
        for (int i=0; i<width; ++i) {
            int root=sets.find(width+i);
            if (label[root]<0) label[root]=next_label++;
            after |= Bits(label[root]) << (width+4*i);
            if (next & (1<<i)) {
                if (filled_component<0) filled_component=root;
                else if (filled_component != root) connected=false;
            }
        }
        return {after,hole,connected};
    }

    const std::vector<Transition>& transitions(Bits boundary) {
        auto [it, fresh] = cache.try_emplace(boundary);
        if (fresh) {
            it->second.resize(mask_bits+1);
            for (int m=1; m<=mask_bits; ++m) it->second[m]=step(boundary,m);
        }
        return it->second;
    }

    // Use fixed high-bit fields for the four statistics carried between rows.
    static Bits pack(Bits edge, int area, int blocks, bool hole, int sides) {
        return edge | (Bits(area)<<46) | (Bits(blocks)<<51) |
               (Bits(hole)<<56) | (Bits(sides)<<57);
    }

public:
    Transfer(int width, int limit, std::vector<std::vector<Bin>>& out)
        : width(width), limit(limit), mask_bits((1<<width)-1), histogram(out) {}

    void run() {
        std::unordered_map<Bits,Count> states{{0,1}};
        std::vector<int> masks(mask_bits);
        for (int m=1; m<=mask_bits; ++m) masks[m-1]=m;
        std::sort(masks.begin(),masks.end(),[](int a,int b){return __builtin_popcount(a)<__builtin_popcount(b);});
        for (int height=1; height+width-1<=limit && !states.empty(); ++height) {
            std::unordered_map<Bits,Count> following;
            for (auto [key, count] : states) {
                Bits edge=key & ((Bits(1)<<46)-1);
                int area=(key>>46)&31, blocks=(key>>51)&31;
                bool had_hole=(key>>56)&1;
                int old_sides=(key>>57)&3, previous=edge & mask_bits;
                const auto& choices=transitions(edge);
                for (int m : masks) {
                    int n=area+__builtin_popcount(m);
                    if (n+std::max(0,width-height)>limit) break;
                    auto choice=choices[m];
                    if (!choice.boundary) continue;
                    int vertical=m & previous;
                    int q=blocks+__builtin_popcount(vertical & (vertical>>1));
                    bool hole=had_hole || choice.closed_hole;
                    int sides=old_sides | (m&1) | (2*((m>>(width-1))&1));
                    if (height>=width && sides==3 && choice.end_connected) {
                        Count amount=(height==width ? count : 2*count);
                        histogram[n][q].all+=amount;
                        if (!hole) histogram[n][q].free+=amount;
                    }
                    if (n<limit) following[pack(choice.boundary,n,q,hole,sides)]+=count;
                }
            }
            states.swap(following);
        }
    }
};

int main(int argc, char** argv) {
    int n=argc==2 ? std::atoi(argv[1]) : 0;
    if (n<1 || n>18) return 2;
    std::vector<std::vector<Bin>> hist(n+1,std::vector<Bin>(n+1));
    for (int w=1; 2*w-1<=n; ++w) Transfer(w,n,hist).run();
    std::cout<<"n,squares,all,hole_free\n";
    for (int i=1; i<=n; ++i) for (int q=0; q<i; ++q)
        if (hist[i][q].all) std::cout<<i<<','<<q<<','<<hist[i][q].all<<','<<hist[i][q].free<<'\n';
}
