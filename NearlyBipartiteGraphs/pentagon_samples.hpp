// Sampled five-cycles and load estimates on eight positions.
#pragma once

#include "nine_vertex_types.hpp"

namespace nine_vertex {
struct PentagonSamples {
    // O uses the excess branch, Y the zero branch. The load is charged
    // to the first position (vertex packing) or the first two (edge packing).
    bool by_vertex = false;
    int order() const { return by_vertex ? 7 : 8; }
    bool valid(int r, int t) const {
        return by_vertex ? (r < 7 && r % 2 == 1) : (r % 2 == 0 && (t & 1));
    }
    map<Code, Rule> flags[2][7];
    map<Code, map<int, long long>> cycles;

    void read_cycle(istream &row) {
        int h, mask;
        long long w;
        require(bool(row >> h >> mask >> w) && h >= 0 && h < (1 << bits(8)) &&
                    0 < mask && mask < 256 && w > 0, "invalid cycle row");
        int size = 0;
        for (int i = 0; i < 8; ++i) {
            if (!(mask >> i & 1)) continue;
            ++size;
            int d = 0;
            for (int j = 0; j < 8; ++j)
                if (j != i && (mask >> j & 1)) d += edge(h, i, j);
            require(d == 2, "cycle is not induced");
        }
        require(size == 5 && cycles[h].emplace(mask, w).second, "wrong or repeated five-set");
    }

    void prepare(const set<Code> &types) {
        for (const auto &entry : cycles)
            require(types.count(entry.first), "unknown eight-position type");
        for (auto &family : flags)
            for (int r = by_vertex ? 1 : 2; r <= 6; r += 2)
                for (auto &[t, rule] : family[r]) rule.prepare(r, order());
    }

    // All output terms use units of 1/(8! R). The budget for each
    // sample edge is 1/56, and for each sample vertex it is 1/8.
    // In a vertex square the last position is unused.
    Int score(Code h, Int scale, bool audit) const {
        array<Int, 28> load{}, excess{}, zero{};
        Int total = 0;
        if (auto set = cycles.find(h); set != cycles.end())
            for (auto [mask, weight] : set->second) {
                Int w = mul(weight, fact[8]);
                total = add(total, w);
                if (by_vertex) {
                    for (int i = 0; i < 8; ++i)
                        if (mask >> i & 1) load[i] = add(load[i], w);
                    continue;
                }
                for (int j = 1; j < 8; ++j)
                    for (int i = 0; i < j; ++i)
                        if (edge(h, i, j) && (mask >> i & mask >> j & 1))
                            load[bits(j) + i] = add(load[bits(j) + i], w);
            }
        Order p{};
        iota(p.begin(), p.end(), 0);
        do {
            if (!by_vertex && !edge(h, p[0], p[1])) continue;
            int e = by_vertex ? p[0] : bits(max(p[0], p[1])) + min(p[0], p[1]);
            Code g = restrict_to(h, p, 8);
            for (int r = by_vertex ? 1 : 2; r <= 6; r += 2) {
                Code t = g % (1 << bits(r));
                for (int k = 0; k < 2; ++k) {
                    auto it = flags[k][r].find(t);
                    if (it == flags[k][r].end()) continue;
                    auto &dst = k == 0 ? excess[e] : zero[e];
                    Int v = audit ? direct_product(it->second, g, r, order())
                                  : product(it->second, g, r, order());
                    dst = add(dst, v);
                }
            }
        } while (next_permutation(p.begin(), p.begin() + 8));

        Int cap = mul(scale, fact[8] / (by_vertex ? 8 : 56));
        for (int i = 0; i < (by_vertex ? 8 : 28); ++i) {
            if (!by_vertex && !(h >> i & 1)) continue;
            if (audit) {
                // Move the zero-branch term out of the maximum.
                Int gap = add(add(cap, zero[i]), mul(-1, add(load[i], excess[i])));
                total = add(add(total, mul(-1, zero[i])), min(Int(0), gap));
            } else {
                Int paid = max(zero[i], add(add(load[i], excess[i]), -cap));
                total = add(total, mul(-1, paid));
            }
        }
        return total;
    }
};
} // namespace nine_vertex
