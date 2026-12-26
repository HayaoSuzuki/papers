// Scores for two conditionally independent trials with three shared
// positions (the ends and one uniformly chosen vertex).
#pragma once
#include "nine_vertex_types.hpp"

namespace nine_vertex {
struct WalkMoments {
    static constexpr int codes = 1 << bits(6);
    static constexpr int base = 1000, target = 86850;
    static constexpr long long unit = 10000000000LL;
    int low = 0, high = 0;
    static constexpr long long factor = unit / (base * base);
    static_assert(factor * base * base == unit);
    std::array<int, codes> coefficient{};

    static bool supported(Code g) {
        if (edge(g,0,1)) return false;
        for (int k = 2; k < 6; ++k)
            for (int j = 1; j < k; ++j)
                for (int i = 0; i < j; ++i)
                    if (edge(g,i,j) && edge(g,j,k) && edge(g,i,k)) return false;
        return true;
    }

    // Keep position 2 marked. Only the two ends and the last triple
    // may be reordered within a single trial.
    static Code key(Code g) {
        Code k = g;
        Order p{0,1,2,3,4,5};
        do {
            do {
                k = std::min(k, restrict_to(g, p, 6));
            } while (std::next_permutation(p.begin()+3, p.begin()+6));
        } while (std::next_permutation(p.begin(), p.begin()+2));
        return k;
    }

    // Twelve times the mean over the four marks is bounded by a
    // sum over paths. The weight depends on the two remaining draws.
    // Work in units of 1/2 for the three entries of the weight table.
    void verify(Code g) const {
        constexpr int weight[] = {450, -111, 54};
        int bound = 0;
        long long total = 0;
        for (int i = 2; i < 6; ++i) {
            Order p{0,1,2,3,4,5};
            std::swap(p[2], p[i]);
            total += coefficient[restrict_to(g,p,6)];
            for (int j = 2; j < 6; ++j) {
                if (i == j || !edge(g,0,i) || !edge(g,i,j) || !edge(g,1,j)) continue;
                int count = 0;
                for (int k = 2; k < 6; ++k)
                    if (k != i && k != j && edge(g,0,k) != edge(g,1,k)) ++count;
                bound += weight[count];
            }
        }
        require(6 * total <= base * bound, "walk coefficient bound");
    }

    void read(std::istream &head, std::istream &in, int &root_scale) {
        int a, b, c, bound;
        require(bool(head >> low >> high >> a >> b >> c >> bound >> root_scale) &&
                    ((low == 24858 && high == 27000) || (low == 27000 && high == 31970)) &&
                    a == 450 && b == -111 && c == 54 && bound == target && root_scale == 500000,
                "invalid walk moments");
        int count = 0;
        for (int g = 0; g < codes; ++g) {
            if (!supported(g)) continue;
            Code k = key(g);
            if (k == Code(g)) {
                std::string line;
                require(bool(std::getline(in,line)), "missing walk coefficient");
                std::istringstream row(line);
                char tag;
                int h, w;
                require(bool(row >> tag >> h >> w) && tag == 'J' && h == g &&
                            -200000 <= w && w <= 200000, "invalid walk coefficient");
                row >> std::ws;
                require(row.eof(), "trailing walk fields");
                coefficient[g] = w;
                ++count;
            } else {
                coefficient[g] = coefficient[k];
            }
        }
        require(count == 446, "unexpected walk types");
        for (int g = 0; g < codes; ++g)
            if (supported(g)) verify(g);
    }

    long long interval(Code g, bool audit) const {
        long long x = 100000LL * edge(g, 0, 1), y = 100000LL * edge(g, 2, 3);
        return audit ? (y - low) * (high - x) : (low + high - y) * x - 1LL * low * high;
    }

    // One representative for each unordered pair, mark and unordered
    // partition into two triples. Symmetry gives 2 * 2 * (3!)^2 orders.
    Int sum(Code g) const {
        Int value = mul(fact[9], unit);
        for (int x = 0; x < 9; ++x) for (int y = 0; y < x; ++y) {
            if (edge(g,x,y)) continue;
            for (int z = 0; z < 9; ++z) {
                if (z == x || z == y) continue;
                int rest[6], r = 0;
                for (int j = 0; j < 9; ++j)
                    if (j != x && j != y && j != z) rest[r++] = j;
                for (int i = 1; i < 6; ++i) for (int j = i+1; j < 6; ++j) {
                    Order a{x,y,z,rest[0],rest[i],rest[j]}, b{x,y,z};
                    int pos = 3;
                    for (int k = 1; k < 6; ++k)
                        if (k != i && k != j) b[pos++] = rest[k];
                    int u = base - coefficient[restrict_to(g,a,6)];
                    int v = base - coefficient[restrict_to(g,b,6)];
                    value = add(value, mul(-144 * factor, 1LL * u * v));
                }
            }
        }
        return value;
    }

    // Expand the square in ordered slots, exchanging the ends of
    // the second trial. Each coefficient has magnitude at most 200000.
    long long audit(Code g) const {
        if (edge(g,0,1)) return unit;
        int u = coefficient[g & (codes-1)];
        int v = coefficient[restrict_to(g,Order{1,0,2,8,7,6},6)];
        return 1LL * factor * u * (2*base - v);
    }
};
} // namespace nine_vertex
