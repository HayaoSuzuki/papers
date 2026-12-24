// Exact lower certificates for the two circulants and for the weighted cuts.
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

// A lower bound against EVERY cut for the step costs in Section 5.
// A cost below the stated target would disprove the proposed dual bound.
// The two instances have total cost below 2,400,000.
class StepChecker {
    const int n, target;
    const Mask all;
    const int stride;
    Mask adj[55]{};
    int cost[55][55]{}, red[55]{}, blue[55]{};

    Mask rotate(Mask set, int d) const {
        return ((set >> d) | (set << (n-d))) & all;
    }

    // Among all translates choose a root whose sequence of agreements
    // with its offsets is lexicographically largest. Stop comparing a
    // translate at the first offset with an unknown color on either side.
    bool dominated(Mask assigned, Mask ones) const {
        Mask tied = assigned;
        for (int d : {stride, 2*stride % n, 3*stride % n, 4*stride % n, 1}) {
            if (!(assigned & bit(d))) break;
            tied &= rotate(assigned, d);
            Mask differs = ones ^ rotate(ones, d);
            if (ones & bit(d)) {
                tied &= ~differs;
            } else {
                if (tied & ~differs) return true;
                tied &= differs;
            }
        }
        return false;
    }

    // bound = cost on assigned edges plus the cheaper color cost for
    // each remaining vertex against its already assigned neighbors.
    void visit(Mask left, Mask ones, int bound) {
        if (bound >= target) return;
        if (!left) throw std::logic_error("a cheaper step coloring exists");
        int depth = n - pop(left);
        if (depth >= 2 && dominated(all ^ left, ones)) return;
        int v = 0;
        if (depth < 5) {
            v = depth*stride % n;
        } else {
            int best = -1;
            for (Mask m=left; m; m &= m-1) {
                int i = first(m);
                int score = 4*(red[i]+blue[i]) + std::abs(red[i]-blue[i]);
                if (score > best) {
                    best = score;
                    v = i;
                }
            }
        }
        left ^= bit(v);
        auto assign = [&](int *same, int *other, Mask next) {
            int lower = bound + same[v] - std::min(red[v], blue[v]);
            Mask neighbors = left & adj[v];
            for (Mask m=neighbors; m; m &= m-1) {
                int i = first(m);
                lower -= std::min(same[i], other[i]);
                same[i] += cost[v][i];
                lower += std::min(same[i], other[i]);
            }
            visit(left, next, lower);
            for (Mask m=neighbors; m; m &= m-1) {
                int i = first(m);
                same[i] -= cost[v][i];
            }
        };
        assign(red, blue, ones | bit(v));
        if (depth) assign(blue, red, ones);  // fix vertex zero red
    }

public:
    StepChecker(int order, int minimum, const std::vector<int>& steps,
                const std::vector<int>& weights, Mask witness)
        : n(order), target(minimum), all(bit(n)-1), stride(n==40 ? 8 : 22) {
        if ((n!=40 && n!=55) || steps.size()!=weights.size())
            throw std::logic_error("step instance");
        int value = 0;
        for (std::size_t t=0; t<steps.size(); ++t) {
            int d = steps[t], w = weights[t];
            if (d<=0 || 2*d>=n || w<0) throw std::logic_error("step cost");
            for (int i=0; i<n; ++i) {
                int j = (i+d)%n;
                if (adj[i] & bit(j)) throw std::logic_error("repeated edge");
                adj[i] |= bit(j);
                adj[j] |= bit(i);
                cost[i][j] = cost[j][i] = w;
                if (!(((witness >> i) ^ (witness >> j)) & 1)) value += w;
            }
        }
        if (value != target) throw std::logic_error("step witness");
    }
    void verify() {
        visit(all, 0, 0);
        std::cout << "n=" << n << " minimum step cost=" << target << std::endl;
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
    StepChecker(40, 5272, steps, {112,64,141,58,88}, 0x2aaaa55555ULL).verify();
    StepChecker(55, 675026, {1,3,5,13,15,22,24}, {9075,0,9735,5511,3520,12909,2156},
                0x15555555555555ULL).verify();
}
