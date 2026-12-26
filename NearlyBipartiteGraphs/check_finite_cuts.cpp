// Integer certificate for bipartizing triangle-free graphs of orders 13 to 25.
// Build with c++ -std=c++17 -O3 check_finite_cuts.cpp -o /tmp/check-finite
// Run /tmp/check-finite finite_cuts.txt, optionally appending --direct to
// compare with a second evaluator visiting all 9! orderings of each graph.
// Input integers are signed 64-bit. All certificate arithmetic uses checked
// signed 128-bit sums and products (GCC or Clang).
#include "nine_vertex_types.hpp"

namespace {
using namespace nine_vertex;
constexpr int first_n = 13, last_n = 25;

struct Prefix {
    map<Code, Rule> rules;
    unordered_map<Code, vector<Assignment>> assignments;
    vector<Subset> anchors, fresh;
    vector<vector<long long>> factor;
    // Of the n vertices, r are roots, z are nonroots and m of those z are
    // observed. Each independent choice for a square uses k of the z.
    int r = 0, k = 0, m = 0, z = 0;
    long long den = 0;
    void prepare(int roots, int n, long long unit) {
        r = roots;
        m = N - r;
        k = m / 2;
        z = n - r;
        den = unit;
        anchors = subsets(N, r);
        fresh = subsets(m, k);
        prepare_rules(rules, assignments, r, N);
        // Two independent k-subsets of the n-r other vertices can
        // overlap. For each intersection size s distribute its weight
        // over the ordered pairs of k-subsets of the sample complement.
        long long sum = 0;
        for (const auto &x : fresh) {
            factor.emplace_back();
            for (const auto &y : fresh) {
                int s = __builtin_popcount(x.mask & y.mask);
                long long h = den / choose(z, k) * choose(k, s) * choose(z - k, k - s);
                h *= fact[s] * fact[k - s] * fact[k - s] * fact[m - 2 * k + s];
                sum += h;
                factor.back().push_back(h);
            }
        }
        require(sum == fact[m] * den, "incorrect overlap factors");
    }
    Int evaluate(Code g, int n, int lo, int hi) const {
        if (rules.empty()) return 0;
        Int result = 0;
        int target = n * n / 25 + 1;
        for (const auto &root : anchors) {
            const auto &p = root.pos;
            auto it = assignments.find(restrict_to(g, p, r));
            if (it == assignments.end()) continue;
            Order links{}, internal{};
            for (int j = 0; j < m; ++j) {
                for (int i = 0; i < r; ++i)
                    links[j] |= edge(g, p[i], p[r + j]) << i;
                for (int i = 0; i < j; ++i)
                    internal[j] |= edge(g, p[r + i], p[r + j]) << i;
            }
            for (const auto &entry : it->second) {
                auto &rule = *entry.rule;
                Order labels{};
                for (int j = 0; j < m; ++j)
                    for (int i = 0; i < r; ++i)
                        labels[j] |= ((links[j] >> entry.p[i]) & 1) << i;
                // Sum over every ordering of the m remaining vertices.
                auto cost = [&](const string &color) {
                    int a = 0, b = 0, c = 0;
                    for (int j = 1; j < r; ++j)
                        for (int i = 0; i < j; ++i)
                            if (color.empty() || color[i] == color[j])
                                a += edge(g, p[entry.p[i]], p[entry.p[j]]);
                    for (int j = 0; j < m; ++j) {
                        for (int i = 0; i < r; ++i)
                            if (color.empty() || color[i] == color[r + labels[j]])
                                b += (labels[j] >> i) & 1;
                        for (int i = 0; i < j; ++i)
                            if (color.empty() || color[r + labels[i]] == color[r + labels[j]])
                                c += (internal[j] >> i) & 1;
                    }
                    return fact[m] * a + fact[m - 1] * z * b + fact[m - 2] * z * (z - 1) * c;
                };
                Int linear = 0;
                for (const auto &cut : rule.cuts)
                    linear = add(linear, mul(cut.weight, cost(cut.color) - fact[m] * target));
                for (long long w : rule.densities)
                    linear = add(linear, mul(w, cost("") - fact[m] * (w > 0 ? lo : hi)));
                for (auto [j, w] : rule.degrees) {
                    int d = -7, x = 0;
                    for (int i = 0; i < r; ++i)
                        if (i != j) d += edge(g, p[entry.p[i]], p[entry.p[j]]);
                    for (int i = 0; i < m; ++i)
                        x += (labels[i] >> j) & 1;
                    int score = fact[m] * d * (d - 1) + 2 * fact[m - 1] * z * d * x +
                                fact[m - 2] * z * (z - 1) * x * (x - 1);
                    linear = add(linear, mul(w, score));
                }
                result = add(result, mul(den, linear));
                if (rule.squares.empty()) continue;
                array<int, 70> ids{};
                for (size_t a = 0; a < fresh.size(); ++a) {
                    const auto &f = fresh[a].pos;
                    int suffix = 0;
                    for (int j = 0; j < k; ++j) {
                        int v = labels[f[j]];
                        for (int i = 0; i < j; ++i)
                            v |= ((internal[f[j]] >> f[i]) & 1) << (r + i);
                        suffix |= v << (bits(r + j) - bits(r));
                    }
                    ids[a] = rule.index[suffix];
                    if (ids[a] == 0) continue;
                    for (size_t b = 0; b <= a; ++b)
                        if (ids[b]) {
                            Int coef = rule.gram[ids[a] * rule.width + ids[b]];
                            result = add(result, mul(coef, factor[a][b] * (a == b ? 1 : 2)));
                        }
                }
            }
        }
        return result;
    }
};

struct Certificate {
    array<Prefix, 8> prefix;
    int n, lo, hi;
    long long unit = 1;
    vector<long long> moment;
    map<char, int> count;
    bool read(istream &in) {
        string line;
        if (!getline(in, line)) return false;
        istringstream head(line);
        char kind;
        require(bool(head >> kind >> n >> lo >> hi) && kind == 'B' && first_n <= n &&
                    n <= last_n && 0 <= lo && lo <= hi && hi <= n * n / 4,
                "invalid interval");
        head >> ws;
        require(head.eof(), "extra interval data");
        for (int r = 1; r <= 7; ++r)
            unit = lcm(unit, choose(n - r, (N - r) / 2));
        while (getline(in, line)) {
            if (line == "E") {
                for (int r = 1; r <= 7; ++r)
                    prefix[r].prepare(r, n, unit);
                return true;
            }
            istringstream row(line);
            require(bool(row >> kind), "empty row");
            ++count[kind];
            long long w;
            if (kind == 'M') {
                require(bool(row >> w) && w > 0, "invalid density moment");
                moment.push_back(w);
            } else {
                int r, t;
                require(bool(row >> r >> t) && r >= 1 && r <= 7 && 0 <= t &&
                            t < (1 << bits(r)),
                        "invalid prefix");
                auto &rule = prefix[r].rules[t];
                if (kind == 'C') {
                    string colors;
                    require(bool(row >> colors >> w) && w > 0 &&
                                int(colors.size()) == r + (1 << r) &&
                                colors.find_first_not_of("01") == string::npos,
                            "invalid cut");
                    rule.cuts.push_back({colors, w});
                } else if (kind == 'D') {
                    require(bool(row >> w) && w != 0, "invalid density multiplier");
                    rule.densities.push_back(w);
                } else if (kind == 'I') {
                    int j;
                    require(bool(row >> j >> w) && w > 0 && j >= 0 && j < r,
                            "invalid degree test");
                    rule.degrees.emplace_back(j, w);
                } else {
                    require(kind == 'Q', "unknown row");
                    read_square(row, rule, r, t, N);
                    continue;
                }
            }
            row >> ws;
            require(row.eof(), "extra coefficient");
        }
        throw runtime_error("unterminated certificate");
    }
    // The ordered pairs of edges in m(G)^2 span 2, 3 or 4 vertices.
    Int density(Code g) const {
        int e = 0;
        Order d{};
        for (int j = 1; j < N; ++j)
            for (int i = 0; i < j; ++i)
                if (edge(g, i, j)) {
                    ++e;
                    ++d[i];
                    ++d[j];
                }
        int adjacent = 0;
        for (int v : d)
            adjacent += v * (v - 1);
        long long first = falling(n, 2) * fact[N - 2] * e;
        long long second = first + falling(n, 3) * fact[N - 3] * adjacent +
                           falling(n, 4) * fact[N - 4] * (e * (e - 1) - adjacent);
        long long score = (lo + hi) * first - second - 1LL * lo * hi * fact[N];
        Int v = 0;
        for (long long w : moment)
            v = add(v, mul(w, score));
        return mul(v, unit);
    }
    Int score(Code g) const {
        Int v = density(g);
        for (int r = 1; r <= 7; ++r)
            v = add(v, prefix[r].evaluate(g, n, lo, hi));
        return v;
    }
    void check(const set<Code> &types) const {
        cout << "n " << n << ", edges " << lo << " to " << hi;
        for (auto [k, c] : count)
            cout << ", " << k << " " << c;
        cout << endl;
        bool first = true;
        Int worst = 0;
        Code arg = 0;
        for (Code g : types) {
            Int v = score(g);
            if (first || v > worst) {
                first = false;
                worst = v;
                arg = g;
            }
        }
        cout << "largest sum " << decimal(worst) << " on " << arg << ", factor "
             << fact[N] * unit << endl;
        require(worst < 0, "nonnegative sum");
    }
};
// Independent direct evaluation. Process each permutation with multiplicity,
// use a sliding pair of fresh groups and single designated probe slots. No
// root-isomorphism lists or subset-pair multiplicities enter these sums.
struct Direct {
    const Certificate &c;
    array<vector<const Rule *>, 8> tab;
    long long omega[8][5] = {};
    Direct(const Certificate &a) : c(a) {
        for (int r = 1; r <= 7; ++r) {
            tab[r].assign(1 << bits(r), nullptr);
            for (auto &p : c.prefix[r].rules)
                tab[r][p.first] = &p.second;
            int k = (9 - r) / 2;
            for (int s = 0; s <= k; ++s)
                omega[r][s] =
                    c.unit / choose(c.n - r, k) * choose(k, s) * choose(c.n - r - k, k - s);
        }
    }
    // The first k fresh positions are one flag. Shift the start by
    // k-s for the second flag. Read ranks within the suffix directly.
    int flag(const int *col, int r, int k, int start) const {
        int f = 0;
        for (int h = 0; h < k; ++h) {
            int q = col[start + h];
            int v = q & ((1 << r) - 1);
            v |= ((q >> start) & ((1 << h) - 1)) << r;
            f |= v << (bits(r + h) - bits(r));
        }
        return f;
    }
    Int direct(const int *col, const Code *pre) const {
        Int out = 0;
        for (long long w : c.moment) {
            int m = c.n * (c.n - 1) / 2 * col[1];
            int second = m * (1 + 2 * (c.n - 2) * (col[2] & 1) +
                              (c.n - 2) * (c.n - 3) / 2 * ((col[3] >> 2) & 1));
            out = add(out, mul(mul(w, c.unit), (c.lo + c.hi) * m - second - c.lo * c.hi));
        }
        for (int r = 1; r <= 7; ++r) {
            const Rule *q = tab[r][pre[r]];
            if (!q) continue;
            int k = (9 - r) / 2, z = c.n - r;
            int L = q->index[flag(col, r, k, r)];
            if (L)
                for (int s = 0; s <= k; ++s) {
                    int R = q->index[flag(col, r, k, r + k - s)];
                    out = add(out, mul(q->gram[L * q->width + R], omega[r][s]));
                }
            if (q->cuts.empty() && q->densities.empty() && q->degrees.empty()) continue;
            auto test = [&](const string &colors) {
                int b = 0;
                for (int j = 1; j < r + 2; ++j)
                    for (int i = 0; i < j; ++i) {
                        if (!(col[j] >> i & 1)) continue;
                        auto idx = [&](int h) {
                            return h < r ? h : r + (col[h] & ((1 << r) - 1));
                        };
                        if (!colors.empty() && colors[idx(i)] != colors[idx(j)]) continue;
                        b += j < r ? 1 : (j == r ? z : (i == r ? z * (z - 1) / 2 : 0));
                    }
                return b;
            };
            for (const auto &cut : q->cuts)
                out = add(out,
                          mul(mul(cut.weight, c.unit), test(cut.color) - c.n * c.n / 25 - 1));
            for (long long w : q->densities)
                out = add(out, mul(mul(w, c.unit), test("") - (w > 0 ? c.lo : c.hi)));
            for (auto p : q->degrees) {
                int d = -7, j = p.first;
                for (int i = 0; i < r; ++i)
                    if (i != j) d += col[max(i, j)] >> min(i, j) & 1;
                int a = col[r] >> j & 1, b = col[r + 1] >> j & 1;
                out = add(out, mul(mul(p.second, c.unit),
                                   d * (d - 1) + z * d * (a + b) + z * (z - 1) * a * b));
            }
        }
        return out;
    }
};

void compare(const set<Code> &types, const vector<unique_ptr<Certificate>> &rows) {
    vector<Direct> direct;
    for (const auto &c : rows)
        direct.emplace_back(*c);
    for (Code g : types) {
        vector<Int> total(rows.size());
        Order p{};
        iota(p.begin(), p.end(), 0);
        do {
            int col[N] = {};
            Code pre[N + 1] = {};
            for (int j = 1; j < N; ++j) {
                for (int i = 0; i < j; ++i)
                    col[j] |= edge(g, p[i], p[j]) << i;
                pre[j + 1] = pre[j] + (Code(col[j]) << bits(j));
            }
            for (size_t j = 0; j < direct.size(); ++j)
                total[j] = add(total[j], direct[j].direct(col, pre));
        } while (next_permutation(p.begin(), p.end()));
        for (size_t j = 0; j < direct.size(); ++j)
            require(total[j] == rows[j]->score(g), "permutation totals disagree");
    }
    cout << "All " << types.size() << " direct comparisons agree for n = " << rows.front()->n
         << endl;
}
void verify(istream &in, bool audit) {
    const auto types = graphs();
    cout << types.size() << " triangle-free types of order nine" << endl;
    // Read intervals by increasing order. The blocks for an order may overlap.
    auto c = make_unique<Certificate>();
    bool have = c->read(in);
    for (int n = first_n; n <= last_n; ++n) {
        vector<bool> covered(n * n / 4 + 1);
        vector<unique_ptr<Certificate>> block;
        while (have && c->n == n) {
            c->check(types);
            fill(covered.begin() + c->lo, covered.begin() + c->hi + 1, true);
            if (audit) block.push_back(std::move(c));
            c = make_unique<Certificate>();
            have = c->read(in);
        }
        require(all_of(covered.begin(), covered.end(), [](bool v) { return v; }),
                "missing edge counts for n = " + to_string(n));
        if (audit) compare(types, block);
    }
    require(!have && in.eof() && !in.bad(), "unexpected data or read error");
    cout << "Checked all edge counts for n = " << first_n << " through " << last_n << endl;
}
} // namespace

int main(int argc, char **argv) {
    try {
        require(argc == 2 || (argc == 3 && string(argv[2]) == "--direct"),
                "usage: check-finite finite_cuts.txt [--direct]");
        ifstream in(argv[1]);
        require(bool(in), "cannot read certificate file");
        verify(in, argc == 3);
        return 0;
    } catch (const exception &e) {
        cerr << e.what() << endl;
        return 1;
    }
}
