// Shared exact arithmetic, triangle-free sample types and flag tables for
// the finite and path certificates. Both checkers use at most nine slots.
#pragma once

#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <memory>
#include <numeric>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

namespace nine_vertex {
using namespace std;
using Int = __int128;
using Code = uint64_t;
constexpr int N = 9;
using Order = array<int, N>;
constexpr int fact[] = {1, 1, 2, 6, 24, 120, 720, 5040, 40320, 362880};

inline void require(bool ok, const string &msg) {
    if (!ok) throw runtime_error(msg);
}
inline Int add(Int x, Int y) {
    Int z;
    if (__builtin_add_overflow(x, y, &z)) throw overflow_error("addition");
    return z;
}
inline Int mul(Int x, Int y) {
    Int z;
    if (__builtin_mul_overflow(x, y, &z)) throw overflow_error("product");
    return z;
}
inline string decimal(Int a) {
    if (a < 0) return "-" + decimal(mul(a, -1));
    return a < 10 ? string(1, char('0' + a)) : decimal(a / 10) + char('0' + a % 10);
}
constexpr int bits(int r) {
    return r * (r - 1) / 2;
}
inline int edge(Code g, int i, int j) {
    if (i > j) swap(i, j);
    return (g >> (bits(j) + i)) & 1;
}
inline Code restrict_to(Code g, const Order &p, int r) {
    Code z = 0;
    for (int j = 1; j < r; ++j)
        for (int i = 0; i < j; ++i)
            z |= Code(edge(g, p[i], p[j])) << (bits(j) + i);
    return z;
}
// The arguments below are bounded by 25 and k <= 9. Scalar counts,
// including the permutation factors, fit in signed 64-bit integers.
inline long long falling(int n, int k) {
    long long v = 1;
    for (int i = 0; i < k; ++i)
        v *= n - i;
    return v;
}
inline long long choose(int n, int k) {
    return falling(n, k) / fact[k];
}

// Generate one representative per isomorphism type. With a distinguished
// vertex, place it first and break degree ties by adjacency to it.
inline Code canonical(Code g, int n, int distinguished = -1) {
    Order p{}, d{};
    iota(p.begin(), p.end(), 0);
    for (int j = 1; j < n; ++j)
        for (int i = 0; i < j; ++i)
            if (edge(g, i, j)) {
                ++d[i];
                ++d[j];
            }
    if (distinguished >= 0) {
        for (int i = 0; i < n; ++i)
            if (i != distinguished) d[i] = 2 * d[i] + edge(g, i, distinguished);
        d[distinguished] = -1;
    }
    stable_sort(p.begin(), p.begin() + n, [&](int i, int j) { return d[i] < d[j]; });
    Code best = Code(1) << bits(n);
    while (true) {
        best = min(best, restrict_to(g, p, n));
        int i = 0;
        while (i < n) {
            int j = i + 1;
            while (j < n && d[p[i]] == d[p[j]])
                ++j;
            if (next_permutation(p.begin() + i, p.begin() + j)) break;
            i = j;
        }
        if (i == n) return best;
    }
}
inline set<Code> graphs(int order = N) {
    set<Code> level{0};
    require(order == 8 || order == 9, "unexpected sample size");
    for (int n = 1; n <= order; ++n) {
        set<Code> next;
        for (Code g : level)
            for (int a = 0; a < (1 << (n - 1)); ++a) {
                bool ok = true;
                for (int j = 1; j < n - 1; ++j)
                    if ((a >> j) & 1)
                        for (int i = 0; i < j; ++i)
                            if (((a >> i) & 1) && edge(g, i, j)) ok = false;
                if (ok) next.insert(canonical(g | (Code(a) << bits(n - 1)), n));
            }
        level.swap(next);
    }
    require(level.size() == (order == N ? 1897u : 410u), "wrong number of types");
    return level;
}

struct Cut {
    string color;
    long long weight;
};
// At fixed ordered roots, all square rows are evaluated using one
// integer Gram matrix. A missing flag always has weight zero.
struct Rule {
    vector<Cut> cuts;
    vector<pair<int, long long>> degrees;
    vector<long long> densities;
    vector<vector<pair<int, long long>>> squares;
    vector<int> index;
    vector<Int> gram;
    int width = 0;
    void prepare(int r, int size) {
        int k = (size - r) / 2;
        set<int> canonical;
        // Lookup all orderings of the fresh positions. The first index,
        // zero, represents a flag absent from every square.
        index.assign(1 << (bits(r + k) - bits(r)), 0);
        for (const auto &row : squares)
            for (auto [f, w] : row) {
                if (index[f >> bits(r)]) {
                    require(canonical.count(f) == 1, "noncanonical flag");
                    continue;
                }
                canonical.insert(f);
                int id = ++width;
                Order p{};
                iota(p.begin(), p.end(), 0);
                do {
                    Code u = restrict_to(f, p, r + k);
                    require(u >= Code(f), "flag is not canonical");
                    index[u >> bits(r)] = id;
                } while (next_permutation(p.begin() + r, p.begin() + r + k));
            }
        ++width;
        gram.assign(width * width, 0);
        for (const auto &row : squares) {
            vector<pair<int, long long>> ids;
            for (auto [f, w] : row)
                ids.emplace_back(index[f >> bits(r)], w);
            for (auto [i, x] : ids)
                for (auto [j, y] : ids) {
                    auto &v = gram[i * width + j];
                    v = add(v, mul(x, y));
                }
        }
    }
};

// The same flag is looked up for every ordering of the fresh vertices.
// Bits within the ordered root graph are removed before indexing.
inline Int product(const Rule &rule, Code g, int r, int size) {
    if (rule.squares.empty()) return 0;
    int k = (size - r) / 2;
    auto lookup = [&](int offset) {
        int code = 0;
        for (int j = 0; j < k; ++j)
            for (int i = 0; i < r + j; ++i)
                code |= edge(g, i < r ? i : i + offset, j + r + offset)
                        << (bits(j + r) + i - bits(r));
        return rule.index[code];
    };
    return rule.gram[lookup(0) * rule.width + lookup(k)];
}

// The audit explicitly reorders the positions of the second extension.
inline Int direct_product(const Rule &rule, Code g, int r, int size) {
    if (rule.squares.empty()) return 0;
    int d = (size - r) / 2;
    Order order{};
    iota(order.begin(), order.end(), 0);
    int i = rule.index[(g % (Code(1) << bits(r + d))) >> bits(r)];
    for (int j = r; j < r + d; ++j) order[j] += d;
    int j = rule.index[restrict_to(g, order, r + d) >> bits(r)];
    return rule.gram[i * rule.width + j];
}

struct Assignment {
    Order p;
    Rule *rule;
};
struct Subset {
    int mask;
    Order pos;
};
inline vector<Subset> subsets(int m, int k) {
    vector<Subset> subs;
    for (int u = 0; u < (1 << m); ++u)
        if (__builtin_popcount(u) == k) {
            Order p{};
            int j = 0;
            for (int i = 0; i < m; ++i)
                if ((u >> i) & 1) p[j++] = i;
            for (int i = 0; i < m; ++i)
                if (!((u >> i) & 1)) p[j++] = i;
            subs.push_back({u, p});
        }
    return subs;
}

using Assignments = unordered_map<Code, vector<Assignment>>;
inline void prepare_rules(map<Code, Rule> &rules, Assignments &assignments, int r, int size) {
    // For each unordered root set keep every ordering that gives t.
    for (auto &[t, rule] : rules) {
        rule.prepare(r, size);
        Order p{};
        iota(p.begin(), p.end(), 0);
        do {
            Order inv{};
            for (int i = 0; i < r; ++i)
                inv[p[i]] = i;
            assignments[restrict_to(t, p, r)].push_back({inv, &rule});
        } while (next_permutation(p.begin(), p.begin() + r));
    }
}

inline void read_square(istream &row, Rule &rule, int r, int t, int size) {
    int f, k = (size - r) / 2;
    long long w;
    rule.squares.emplace_back();
    set<int> used;
    while (row >> ws && !row.eof()) {
        require(bool(row >> f >> w) && used.insert(f).second && w != 0 &&
                    0 <= f && f < (1 << bits(r + k)) &&
                    (f & ((1 << bits(r)) - 1)) == t,
                "invalid flag");
        rule.squares.back().emplace_back(f, w);
    }
    require(row.eof() && !rule.squares.back().empty(), "invalid square");
}
} // namespace nine_vertex
