// Exact lower certificates for the two circulants and two alternating weights.
// Compile with c++ -std=c++17 -O3 check_circulant_cuts.cpp -o check-cuts
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <vector>

namespace {
using Mask = std::uint64_t;
Mask bit(int i) { return Mask{1} << i; }
int pop(Mask x) { return __builtin_popcountll(x); }
int first(Mask x) { return __builtin_ctzll(x); }

// a + b sqrt(21). In these instances |a| <= 385*121, |b| <= 385*2
// for every partial cut, including its lower bound.
struct Cost {
    int a, b;
    Cost operator+(Cost y) const { return {a+y.a, b+y.b}; }
    Cost times(int k) const { return {a*k, b*k}; }
    bool operator<(Cost y) const {
        long long u = a-y.a, v = b-y.b;
        if (!v) return u < 0;
        if (v > 0) return u < 0 && u*u > 21*v*v;
        return u <= 0 || u*u < 21*v*v;
    }
};

struct Problem {
    int n;
    std::vector<int> steps;
    // Edge costs indexed by the sum of endpoint parities.
    std::array<Cost,3> cost;
    Cost target;
    Mask witness;
};

template<bool Unit>
class Checker {
    const Problem p;
    std::vector<Mask> adj;
    static constexpr Mask even = 0x5555555555555555ULL;

    Cost charge(int i, Mask neighbors) const {
        if constexpr (Unit) return {pop(neighbors),0};
        return p.cost[i%2].times(pop(neighbors & even))
             + p.cost[i%2+1].times(pop(neighbors & ~even));
    }

    // Search only for a strict improvement over the stated coloring.
    // Every unassigned vertex must pay at least its cheaper charge to
    // the assigned vertices. Ignore all edges with both ends unassigned.
    void visit(Mask left, Mask red, Mask blue, Cost paid) {
        if (!(paid < p.target)) return;
        if (!left) throw std::logic_error("a cheaper coloring exists");
        int best = -1, v = -1;
        Cost bound = paid, r{}, b{};
        for (Mask m = left; m; m &= m-1) {
            int i = first(m);
            Mask rm = red & adj[i], bm = blue & adj[i];
            Cost ri = charge(i,rm), bi = charge(i,bm);
            bound = bound + std::min(ri,bi);
            if (!(bound < p.target)) return;
            int score = 16*(pop(rm)+pop(bm)) + 3*std::abs(pop(rm)-pop(bm));
            if (score > best) {
                best = score;
                v = i;
                r = ri;
                b = bi;
            }
        }
        visit(left ^ bit(v), red | bit(v), blue, paid+r);
        visit(left ^ bit(v), red, blue | bit(v), paid+b);
    }

public:
    explicit Checker(const Problem& problem) : p(problem), adj(p.n) {
        for (int i=0; i<p.n; ++i)
            for (int d : p.steps) {
                int j = (i+d)%p.n;
                adj[i] |= bit(j);
                adj[j] |= bit(i);
            }
    }
    void verify() {
        if (Unit)
            for (Cost c : p.cost)
                if (c.a != 1 || c.b) throw std::logic_error("nonunit cost");
        Cost value{};
        for (int i=0; i<p.n; ++i) {
            Mask same = (p.witness & bit(i)) ? p.witness : ~p.witness;
            value = value + charge(i, adj[i] & same & (bit(i)-1));
        }
        if (value.a != p.target.a || value.b != p.target.b)
            throw std::logic_error("wrong witness value");
        // Complementation lets us fix the color of vertex zero.
        visit(bit(p.n)-2, 1, 0, {0,0});
        std::cout << "n=" << p.n << " minimum=" << value.a
                  << " witness=0x" << std::hex << p.witness << std::dec << std::endl;
    }
};
}  // namespace

int main() {
    const std::vector<int> steps{1,3,8,12,18};
    const std::array<Cost,3> unit{{{1,0},{1,0},{1,0}}};
    Checker<true>({40, steps, unit, {52,0}, 0x55554aaaabULL}).verify();
    // Integer part sizes 11 and 7.
    Checker<false>({40, steps, {{{121,0},{77,0},{49,0}}}, {4350,0}, 0xce338ce315ULL}).verify();
    // Multiply capacities at t = 1/sqrt(21) by 21 before comparing.
    Checker<false>({40, steps, {{{22,2},{20,0},{22,-2}}}, {1128,0}, 0x55554aaaabULL}).verify();
    Checker<true>({55, {1,3,5,13,15,22,24}, unit, {101,0}, 0x55555555555555ULL}).verify();
}
