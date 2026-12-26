// Exact nine-position certificates for cuts, paths, matchings and walk moments.
// Build with a C++17 compiler supporting __int128 and overflow intrinsics.
// The first eight positions are averaged directly. On nine positions we
// group orders by their roots and the two disjoint extensions.
#include "nine_vertex_types.hpp"
#include "pentagon_samples.hpp"
#include "walk_moments.hpp"

namespace {
using namespace nine_vertex;
constexpr int prefix_count = 1 << 21;
enum class Test {
    Paths, Pentagons, Common, Optimized, Boundary, Hit, Records, Three,
    Five, Recolor, Separated, Diagonals, Cycles, Walks, Packing
};

void end_row(istream &row) {
    row >> ws;
    require(row.eof(), "trailing fields");
}

Int probes(const Rule &rule, int a, int b, int e, long long unit) {
    long long cost = 3999 * (unit / 100000);
    long long density = 3197 * (unit / 10000);
    Int value = 0;
    for (const auto &c : rule.cuts) {
        bool kept = e && c.color[a] == c.color[b];
        value = add(value, mul(c.weight, (kept ? unit / 2 : 0) - cost));
    }
    // D stores a positive weight, B its negative for the lower bound.
    for (auto w : rule.densities)
        value = add(value, w > 0 ? mul(w, density - e * unit) :
                                   mul(-w, e * unit - 24858 * (unit / 100000)));
    return value;
}

struct Local {
    // S contributes to the score. T is an auxiliary square for its upper bound.
    map<Code, Rule> terms[2][6];
    map<int, Int> prices;
    vector<Int> scores;
    Int square(Code g, int which) const {
        Int value = 0;
        for (int r : {3, 5}) {
            auto &rules = terms[which][r];
            auto it = rules.find(g % (1 << bits(r)));
            if (it != rules.end()) value = add(value, product(it->second, g, r, 7));
        }
        return value;
    }
    void verify(Int scale, int k, int theta10, Test test) {
        for (auto &family : terms)
            for (int r : {3, 5})
                for (auto &[t, rule] : family[r]) rule.prepare(r, 7);
        vector<bool> seen(prefix_count);
        scores.assign(prefix_count, 0);
        int groups = 0, used = 0;
        for (int g = 0; g < prefix_count; g += 2) {
            if (seen[g]) continue;
            bool triangle = false;
            for (int j = 1; j < 7; ++j)
                for (int i = 0; i < j; ++i)
                    if (edge(g, i, j))
                        for (int h = 0; h < i; ++h)
                            if (edge(g, h, i) && edge(g, h, j)) triangle = true;
            if (triangle) continue;
            ++groups;
            // The two internal positions and a separate probe are ordered.
            // theta10 is ten times the tilt used in the local upper bound.
            int paths = 0;
            for (int i = 2; i < 7; ++i)
                for (int j = 2; j < 7; ++j)
                    if (i != j && edge(g, 0, i) && edge(g, i, j) && edge(g, j, 1))
                        for (int l = 2; l < 7; ++l) {
                            if (l == i || l == j) continue;
                            int a = edge(g, 0, l), b = edge(g, 1, l);
                            // For a pentagon the probe must close the path.
                            paths += test == Test::Pentagons ? 10 * a * b :
                                     10 - theta10 * (a + b - (k + 1) * a * b);
                        }
            if (test == Test::Common) {
                // In this test the score is capped by the fraction of
                // common neighbors among the five fresh positions.
                paths = 0;
                for (int i = 2; i < 7; ++i)
                    paths += 120 * edge(g, 0, i) * edge(g, 1, i);
            }
            // g is the least code in its orbit. P is constant on the orbit.
            used += prices.count(g);
            Int direct = prices.count(g) ? prices.at(g) : 0;
            Int total = 0;
            Order p{};
            iota(p.begin(), p.end(), 0);
            do {
                do {
                    Code h = restrict_to(g, p, 7);
                    seen[h] = true;
                    scores[h] = add(direct, square(h, 0));
                    total = add(total, add(scores[h], square(h, 1)));
                } while (next_permutation(p.begin() + 2, p.begin() + 7));
            } while (next_permutation(p.begin(), p.begin() + 2));
            require(mul(600, total) <= mul(2 * fact[5] * paths, scale),
                    "path cap exceeded on " + to_string(g));
        }
        require(groups == 700 && size_t(used) == prices.size(), "invalid prefix or price");
    }
};

// The positions v,u,i in the proof are 0,1,2. Positions 3 and 4
// sample c_iv (d_v-c_iv), positions 5 and 6 probe the cost, and
// two fresh positions are used for the degree polynomial.
struct SideGain {
    int a = 0, b = 0, c = 0;
    static constexpr int unit = 100000000;

    long long variance(Code t) const {
        int vu = edge(t, 0, 1), vi = edge(t, 0, 2);
        return 1LL * vu * vi * (edge(t, 1, 3) - edge(t, 2, 3)) *
               (edge(t, 1, 4) - edge(t, 2, 4)) * (unit / 50);
    }

    // With the fixed polynomial, the probe contribution before scaling
    // is at most 1700 * (233^2 + 6) per order. Even the sum over 9!
    // orders multiplied by unit / 160000 fits in a signed 64-bit word.
    // Group by the ordered incident edge and the vertex i. The last
    // two pairs are unordered. Average the two orders of the degree
    // probes and give each choice its permutation multiplicity of four.
    long long sum9(Code g) const {
        long long result = 0;
        for (int v = 0; v < 9; ++v)
            for (int u = 0; u < 9; ++u) {
                if (v == u || !edge(g, v, u)) continue;
                for (int i = 0; i < 9; ++i) {
                    if (i == u || i == v || edge(g, v, i)) continue;
                    int remaining[6], n = 0;
                    for (int j = 0; j < 9; ++j)
                        if (j != u && j != v && j != i) remaining[n++] = j;
                    for (int s : remaining) {
                        if (!edge(g, v, s) || !edge(g, i, s)) continue;
                        for (int t : remaining) {
                            if (!edge(g, v, t) || edge(g, i, t)) continue;
                            int w[4], h[4], z[4], k = 0;
                            for (int j : remaining) {
                                if (j == s || j == t) continue;
                                w[k] = edge(g, v, j);
                                h[k] = 1 - w[k] - edge(g, u, j);
                                z[k] = (200 - 400 * w[k]) * edge(g, i, j) - 33 * h[k];
                                ++k;
                            }
                            for (int j = 0; j < 4; ++j)
                                for (int l = 0; l < j; ++l) {
                                    int x = 0;
                                    while (x == j || x == l) ++x;
                                    int y = 6 - j - l - x;
                                    int weight = 2 * a + b * (w[x] + w[y]) +
                                                 2 * c * w[x] * w[y];
                                    result += 2LL * weight * (z[j] * z[l] - 6 * h[j] * h[l]);
                                }
                        }
                    }
                }
            }
        return result * (unit / 160000);
    }

    // Here the degree probes follow the ordered formula in the paper.
    long long audit(Code g) const {
        if (!(g & 1) || !edge(g, 0, 3) || !edge(g, 2, 3) ||
            !edge(g, 0, 4) || edge(g, 2, 4)) return 0;
        int f = 400 * edge(g, 0, 5), s = 400 * edge(g, 0, 6);
        int h = 1 - edge(g, 0, 5) - edge(g, 1, 5);
        int k = 1 - edge(g, 0, 6) - edge(g, 1, 6);
        int z = (200 - f) * edge(g, 2, 5) - 33 * h;
        int y = (200 - s) * edge(g, 2, 6) - 33 * k;
        return 1LL * (a + edge(g, 0, 7) * (b + c * edge(g, 0, 8))) *
               (z * y - 6 * h * k) * (unit / 160000);
    }
};

// Each score below has two expressions with the same permutation average.
// The roots are 0,1 and the second edge is 2,3. Repeated vertex draws
// (as opposed to repeated positions) are allowed throughout.
struct Exterior {
    static constexpr long long unit = 100000000;

    static long long score(Code t, Test test) {
        if (!(t & 1)) return 0;
        auto out = [&](int i) { return 1 - edge(t, 0, i) - edge(t, 1, i); };
        int e = edge(t, 2, 3);
        if (test == Test::Boundary) {
            // Half the boundary mass minus (9/200) times the lost square mass.
            return e * out(2) * (1 - out(3)) * (unit / 2)
                   - 9 * (1 - out(2) * out(3)) * (unit / 200);
        }
        if (test == Test::Recolor) {
            // D^2/2 minus the four-cycle density and (2b + 11/1000) D.
            return e * (unit / 2 - unit * edge(t, 0, 2) * edge(t, 1, 3))
                   - 9098 * (unit / 100000);
        }
        int path = e * edge(t, 0, 2) * edge(t, 1, 3);
        int miss = out(4) * out(5) * edge(t, 4, 5);
        int xi = edge(t, 6, 7) * (1 - out(6) - edge(t, 0, 6) * edge(t, 1, 7));
        int cross = edge(t, 0, 2) - edge(t, 0, 3) - edge(t, 1, 2) + edge(t, 1, 3);
        int sign = (cross > 0) - (cross < 0);
        int boundary = out(4) * edge(t, 4, 5) * (edge(t, 0, 5) - edge(t, 1, 5))
                       * (edge(t, 2, 4) - edge(t, 3, 4));
        return unit * path * miss * (8 - 32 * xi)
               + (unit / 8) * 25 * sign * e * boundary - unit / 200;
    }

    static long long audit(Code t, Test test) {
        if (!(t & 1)) return 0;
        auto hit = [&](int i) { return edge(t, 0, i) || edge(t, 1, i); };
        int e = edge(t, 2, 3);
        if (test == Test::Boundary) {
            // Count edges with exactly one endpoint hit, in either order.
            return e * (hit(2) != hit(3)) * (unit / 4)
                   - (hit(2) || hit(3)) * 45 * (unit / 1000);
        }
        // Both ends hit has weight 2p, and at least one hit has weight 2 xi.
        int both = e && hit(2) && hit(3);
        if (test == Test::Recolor)
            return (e - both) * (unit / 2) - (2 * 3999 + 1100) * (unit / 100000);
        int outside = edge(t, 4, 5) && !hit(4) && !hit(5);
        int either = edge(t, 6, 7) && (hit(6) || hit(7));
        // Exchange the ends of each root edge independently. The four
        // terms in the signed product then have the same mean.
        int same = edge(t, 0, 2) || edge(t, 1, 3);
        int other = edge(t, 0, 3) || edge(t, 1, 2);
        int term = e && !hit(4) && edge(t, 2, 4) && edge(t, 4, 5) && edge(t, 0, 5);
        return unit * both * outside * (4 - 8 * either)
               + (unit / 2) * 25 * term * (same - other) - unit / 200;
    }
};

// Given a marked pair 0,1 the other two positions complete its record.
// The first formula distinguishes paths by the role of the pair. The
// audit recognizes induced paths from the four degrees alone.
struct RecordLoad {
    static constexpr long long unit = 100000000;
    static long long score(Code t) {
        auto load = [&](int i) {
            int j = i + 1;
            if (!(t & 1)) return edge(t, 0, i) * edge(t, i, j) * edge(t, 1, j);
            int middle = edge(t, 0, i) * (1 - edge(t, i, j)) * edge(t, 1, j);
            int outer = (1 - edge(t, 0, i) - edge(t, 1, i)) * edge(t, i, j)
                        * (edge(t, 0, j) + edge(t, 1, j));
            return middle + outer;
        };
        int p = edge(t, 0, 1) * edge(t, 0, 2) * (1 - edge(t, 2, 3)) * edge(t, 1, 3);
        return 4 * (unit / 5) * p - unit * load(2) * load(4)
               - 2 * (unit / 125) * edge(t, 0, 1);
    }
    static long long audit(Code t) {
        auto contains = [&](int i) {
            int j = i + 1;
            int a = edge(t, 0, 1) + edge(t, 0, i) + edge(t, 0, j);
            int b = edge(t, 0, 1) + edge(t, 1, i) + edge(t, 1, j);
            int c = edge(t, 0, i) + edge(t, 1, i) + edge(t, i, j);
            int d = edge(t, 0, j) + edge(t, 1, j) + edge(t, i, j);
            if (a + b + c + d != 6 || a*a + b*b + c*c + d*d != 10) return false;
            return (t & 1) || (a == 1 && b == 1);
        };
        int x = contains(2), y = contains(4);
        return 40 * (unit / 100) * (1 - edge(t, 0, 1)) * x
               - (unit / 4) * x * y - 16 * (unit / 1000) * edge(t, 0, 1);
    }
};

// I counts prescribed copies of 2K2, and P counts ordered induced
// five-vertex paths. For a fixed pair the three load tests record
// respectively the outer edges, all edges and the ends, or every pair.
struct FivePath {
    enum Mode { Matching, Bridges, Outer, Ends, All, Count };
    static constexpr long long unit = 100000000;
    static constexpr int constants[Count] = {200, 61, 6, 21, 43};
    int mode = Matching;
    int path[1024]{}, load[1024]{}, outer[1024]{}, record[1024]{};

    static int diagram(array<int, 5> walk) {
        int g = 0;
        for (int i = 1; i < 5; ++i) {
            int a = walk[i-1], b = walk[i];
            g |= 1 << (bits(max(a, b)) + min(a, b));
        }
        return g;
    }
    void prepare() {
        // Fix the marked positions along the path, and put the three
        // remaining positions in increasing order from left to right.
        for (int i = 0; i < 4; ++i)
            for (int j = i + 1; j < 5; ++j) {
                bool end_pair = i == 0 && j == 4;
                bool outside = j == i + 1 && (i == 0 || j == 4);
                bool use = mode == All || (mode == Outer && outside)
                           || (mode == Ends && (j == i + 1 || end_pair));
                // Orient the path so that position 0 precedes position 1.
                array<int, 5> p{};
                int k = 2;
                for (int l = 0; l < 5; ++l)
                    p[l] = l == i ? 0 : l == j ? 1 : k++;
                int g = diagram(p);
                if (end_pair) path[g] = 1;
                if (use) ++load[g];
            }
        // The audit instead recognizes a path by its degrees on a
        // triangle-free diagram, ignoring the order of the probes.
        for (int g = 0; g < 1024; ++g) {
            int deg[5]{};
            for (int j = 1; j < 5; ++j)
                for (int i = 0; i < j; ++i)
                    if (edge(g, i, j)) ++deg[i], ++deg[j];
            if (count(deg, deg + 5, 1) != 2 || count(deg, deg + 5, 2) != 3) continue;
            outer[g] = (g & 1) && deg[0] + deg[1] == 3;
            record[g] = mode == Outer ? outer[g] :
                        mode == Ends ? (g & 1) || deg[0] + deg[1] == 2 : mode == All;
        }
    }
    static int second(Code t) {
        // Keep positions 0,1,5,6,7 in that order.
        return (t & 1) | ((t >> 9) & 6) | ((t >> 12) & 24) | ((t >> 15) & 32)
               | ((t >> 15) & 192) | ((t >> 18) & 768);
    }
    long long value(int h, int copies, int paths, int product) const {
        if (mode == Matching) return unit * copies - constants[mode] * (unit / 10000) * h;
        if (mode == Bridges)
            return unit * 4 * paths - unit / 10 * copies - constants[mode] * (unit / 10000) * h;
        return constants[mode] * (unit / 160000) * (800 * paths - h) - unit * product;
    }
    long long score(Code t) const {
        int g = t & 1023;
        return value(t & 1, (t & 63) == 33, path[g], load[g] * load[second(t)]);
    }
    long long audit36(Code t) const {
        // There are three possible matchings, twelve orders per outer
        // pair, and six permutations of each independent probe triple.
        int g = t & 1023;
        int matching = (g & 63) == 33 || (g & 63) == 18 || (g & 63) == 12;
        int q = restrict_to(t, Order{0, 1, 5, 6, 7}, 5);
        return value(36 * (t & 1), 12 * matching, 3 * outer[g], record[g] * record[q]);
    }
};

// Optimize the relative orientations of three layers. A sign choice is
// indexed only by the three pairs and the edges between their endpoints.
struct Third {
    static constexpr int masks = 1 << 15;
    static constexpr long long unit = 100000000;
    map<Code, pair<int, int>> choices;
    vector<array<int, 3>> signs;

    void read(istream &row) {
        int t, s, z;
        require(bool(row >> t >> s >> z) && 0 <= t && t < masks &&
                    (s == 1 || s == -1) && (z == 1 || z == -1) &&
                    choices.emplace(t, make_pair(s, z)).second, "invalid orientation");
        end_row(row);
    }

    void prepare() {
        signs.resize(masks);
        set<Code> seen;
        for (Code t = 0; t < masks; ++t) {
            if (!edge(t, 0, 1) || !edge(t, 2, 3) || !edge(t, 4, 5)) continue;
            bool triangle = false;
            for (int i = 0; i < 6; ++i)
                for (int j = 0; j < i; ++j)
                    for (int k = 0; k < j; ++k)
                        if (edge(t, i, j) && edge(t, i, k) && edge(t, j, k)) triangle = true;
            if (triangle) continue;
            Code best = masks;
            int flips = 0;
            for (int m = 0; m < 8; ++m) {
                Order p{};
                for (int i = 0; i < 6; ++i)
                    p[i] = i ^ ((m >> (2 - i / 2)) & 1);
                Code u = restrict_to(t, p, 6);
                if (u < best) {
                    best = u;
                    flips = m;
                }
            }
            require(choices.count(best), "missing orientation");
            seen.insert(best);
            auto [s, z] = choices.at(best);
            signs[t] = {flips & 4 ? -1 : 1, flips & 2 ? -s : s, flips & 1 ? -z : z};
        }
        require(seen.size() == 42 && choices.size() == seen.size(), "unexpected orientation");
    }

    long long score(Code t, bool audit) const {
        if (!(t & 1)) return 0;
        auto hit = [&](int k) { return edge(t, 0, k) + edge(t, 1, k); };
        int e = edge(t, 2, 3);
        int f = edge(t, 4, 5);
        int h = edge(t, 6, 7);
        int miss = f * (1 - hit(4)) * (1 - hit(5));
        long long value = -3 * (unit / 500);
        if (audit) {
            int both = e && hit(2) && hit(3);
            int either = h && (hit(6) || hit(7));
            value += both * miss * (unit / 32) * (152 - 361 * either);
        } else {
            int path = e * edge(t, 0, 2) * edge(t, 1, 3);
            int xi = h * (hit(6) - edge(t, 0, 6) * edge(t, 1, 7));
            value += path * miss * (unit / 8) * (76 - 361 * xi);
        }
        if (!e || !f || !h) return value;
        const auto &s = signs[t % masks];
        auto layer = [&](int i) {
            for (int j = 0; j < 3; ++j) {
                int v = edge(t, i, 2 * j) - edge(t, i, 2 * j + 1);
                if (v) return make_pair(j, v * s[j]);
            }
            return make_pair(3, 0);
        };
        auto [a, x] = layer(6);
        auto [b, y] = layer(7);
        // The audit takes half the contribution in both orders.
        if (audit) return value - (a != b) * x * y * 625 * (unit / 128);
        return value - (a < b) * x * y * 625 * (unit / 64);
    }
};

// With five fixed roots, weight the surplus of a cut by the square of
// a linear form in the distribution of the 32 neighborhood labels.
struct WeightedCut {
    string color;
    array<long long, 32> v{};
    void read(istream &row) {
        require(bool(row >> color) && color.size() == 32 &&
                    color.find_first_not_of("01") == string::npos, "invalid local cut");
        int i, count = 0;
        long long w;
        while (row >> ws && !row.eof()) {
            require(bool(row >> i >> w) && i >= 0 && i < 32 && w && !v[i],
                    "invalid local coefficient");
            v[i] = w;
            ++count;
        }
        require(row.eof() && count, "empty local square");
    }
};

// The adjusted four-position score has mean Z in millionths. Use two
// disjoint quadruples to evaluate the quadratic in the last two blocks.
struct Separated {
    static constexpr long long unit = 1000000000000LL;
    static constexpr int matching = 4;
    static constexpr int remote = 2;
    static constexpr int level[] = {19012, 19200, 19420};
    static constexpr int target = 33000;
    static constexpr int threshold[] = {5000, 1000};
    int mode = -1;
    long long box = 0;
    array<vector<WeightedCut>, 1024> rows;

    void read(istream &head, int &root_scale) {
        int k;
        require(bool(head >> mode >> k >> box >> root_scale) && root_scale == 100000000 &&
                    mode >= 0 && mode < matching + remote, "invalid separation header");
        if (mode < matching) {
            require(k == target && (mode < 2 ? box == 0 : box > 0), "invalid matching block");
        } else {
            require(k == threshold[mode - matching] && box == 0, "invalid pentagon threshold");
        }
    }

    static long long adjusted(Code t, int i, bool audit) {
        int a = i, b = i + 1, c = i + 2, d = i + 3;
        int cycle = audit ? edge(t, a, c) * edge(t, c, b) * edge(t, b, d) * edge(t, d, a) :
                            edge(t, a, b) * edge(t, b, c) * edge(t, c, d) * edge(t, d, a);
        return 1000000 * cycle - 212000 * edge(t, a, b) + 67840;
    }

    Int score(Code t, Int scale, bool audit) const {
        if (mode >= matching) {
            // The two products test the five-cycle and the separate edge.
            // The second bound also charges their product before testing the cross edges.
            constexpr Code pair = (1u << 0) | (1u << 2) | (1u << 5) |
                                  (1u << 6) | (1u << 9) | (1u << 20);
            bool both = (t & pair) == pair;
            bool apart = (t & ((1u << 21) - 1)) == pair;
            if (audit) {
                // Put the edge first. The cycle already excludes its chords.
                both = edge(t, 0, 1);
                int cross = 0;
                for (int i = 2; i < 7; ++i) {
                    both = both && edge(t, i, i == 6 ? 2 : i + 1);
                    cross += edge(t, 0, i) + edge(t, 1, i);
                }
                apart = both && !cross;
            }
            long long cost = mode == matching + 1 && both ? unit / 100000 : 0;
            return mul(scale, threshold[mode - matching] + cost - unit * apart);
        }
        bool separated;
        if (audit) {
            int edges = 0;
            for (int j = 1; j < 6; ++j)
                for (int i = 0; i < j; ++i) edges += edge(t, i, j);
            separated = edges == 3 && edge(t, 0, 3) && edge(t, 1, 4) && edge(t, 2, 5);
        } else {
            constexpr Code three_edges = (1u << 0) | (1u << 5) | (1u << 14);
            separated = (t & ((1u << 15) - 1)) == three_edges;
        }
        long long a = adjusted(t, 0, audit);
        long long value = target - unit * separated;
        if (mode == 0) return mul(scale, value + 650 * (level[0] - a));
        if (mode == 1) return mul(scale, value + 650 * (a - level[2]));
        long long b = adjusted(t, 4, audit);
        long long l = level[mode - 2], h = level[mode - 1];
        long long w = audit ? (b - l) * (h - a) : (l + h) * a - a * b - l * h;
        return add(mul(scale, value), mul(box, w));
    }

    Int local(Code g, bool audit, long long scale) const {
        const auto &list = rows[g & 1023];
        if (list.empty()) return 0;
        int a, b, c, d, e;
        if (audit) {
            // Reverse the roles of the two pairs, and reconstruct each label.
            auto label = [&](int i) {
                int x = 0;
                for (int j = 0; j < 5; ++j) x += edge(g, j, i) << j;
                return x;
            };
            a = label(7); b = label(8); c = label(5); d = label(6); e = edge(g, 5, 6);
        } else {
            a = (g >> 10) & 31; b = (g >> 15) & 31;
            c = (g >> 21) & 31; d = (g >> 28) & 31; e = edge(g, 7, 8);
        }
        Int total = 0;
        for (const auto &r : list) {
            long long surplus = -3999 * (scale / 100000);
            if (e && r.color[c] == r.color[d]) surplus += scale / 2;
            total = add(total, mul(mul(r.v[a], r.v[b]), surplus));
        }
        return total;
    }
};

// A diagonal has ends 0,1 and a common neighbor 2. Pairs 34,56,78
// independently test for a path of length three between the ends.
struct Diagonals {
    static constexpr long long unit = 236000000;
    static constexpr long long cycle_unit = 1200000000;
    static long long cycle(Code g, bool audit) {
        if (!audit) {
            for (int i = 0; i < 5; ++i)
                if (!edge(g, i, (i+1)%5)) return 0;
            return cycle_unit;
        }
        for (int i = 0; i < 5; ++i) {
            int degree = 0;
            for (int j = 0; j < 5; ++j) if (i != j) degree += edge(g, i, j);
            if (degree != 2) return 0;
        }
        // Ten of 5! orders go around a cycle.
        return cycle_unit / 12;
    }
    static constexpr int n = 59, k = 58, t = 40, s = 800;
    static constexpr long long q = 5 * unit / (4 * n);
    static_assert(q * (4 * n) == 5 * unit && unit % 100000 == 0 &&
                  q * t % 1000 == 0 && q * 1000 % t == 0 &&
                  q * s % 1000000 == 0 && q * 1000000 % s == 0);

    static void read(istream &head, int &root_scale) {
        int order, weight, first, second;
        require(bool(head >> order >> weight >> first >> second >> root_scale) &&
                    order == n && weight == k && first == t && second == s &&
                    root_scale == 50000000, "invalid diagonal bound");
    }

    // All input-dependent factors here are edge indicators. The largest
    // product of two linear probes is below 12*10^6 before applying q*s/10^6.
    template<class Edge> static long long score(Edge e) {
        if (!e(0,2) || !e(1,2)) return 0;
        auto path = [&](int i) { return e(0,i) * e(i,i+1) * e(1,i+1); };
        auto diff = [&](int i) { return e(0,i) - e(1,i); };
        auto left = [&](int i) { return e(0,i) * e(4,i); };
        auto right = [&](int i) { return e(1,i) * e(3,i); };
        int a = path(3), b = path(5), c = path(7);
        int theta = (1 - k*b) * (1 - k*c);
        int l = k*(2-k*b), r = k*(2-k*c);
        long long base = 2*q*(e(0,3) != e(1,3)) + q*t/1000 +
                         (q*1000/t)*diff(3)*diff(4);
        long long inside = 2*q*r*(left(5)+right(5)) + (q*s/1000000)*l*r +
                           (q*1000000/s)*(left(5)-right(5))*(left(6)-right(6));
        return unit*a - theta*base - a*inside;
    }

    static Int sum(Code g) {
        Order p{};
        iota(p.begin(), p.end(), 0);
        Int value = 0;
        do {
            value = add(value, score([&](int i, int j) { return edge(g, p[i], p[j]); }));
        } while (next_permutation(p.begin(), p.end()));
        return value;
    }

    // Expand the squares. Use one exclusive side by symmetry, subtracting
    // the weighted deficit of the degree at the opposite middle vertex.
    static long long audit(Code g) {
        if (!edge(g,0,2) || !edge(g,1,2)) return 0;
        int a = edge(g,0,3) && edge(g,3,4) && edge(g,1,4);
        int b = edge(g,0,5) && edge(g,5,6) && edge(g,1,6);
        int c = edge(g,0,7) && edge(g,7,8) && edge(g,1,8);
        int side = edge(g,0,5) && !edge(g,1,5);
        int u = edge(g,0,5) * edge(g,4,5);
        int v = edge(g,0,6) * edge(g,4,6) - edge(g,1,6) * edge(g,3,6);
        int w = edge(g,0,5) * (edge(g,0,6) - edge(g,1,6));
        int theta = 1 - 2*k*a + k*k*a*c;
        int square = k*k*(4 - 4*k*c + k*k*b*c);
        return unit*a - 4*q*(side - a*(2*k-k*k*c)*(side-u)) -
               theta*(q*t/1000 + 2*(q*1000/t)*w) -
               a*((q*s/1000000)*square + 2*(q*1000000/s)*u*v);
    }
};

struct Block {
    Separated induced;
    WalkMoments walks;
    Third third;
    FivePath five;
    SideGain side{};
    PentagonSamples samples;
    long long band = 0;
    int k = 0, rho = 0, theta10 = 0, root_scale;
    Test test;
    long long unit = 88200000; // multiple of 100000 and 420^2
    int lo = 2486, hi = 3197, slope = 0, offset = 0;
    long long moment = 0;
    map<Code, long long> degree;
    using DegreeTable = array<array<Int, N>, N>;
    bool local_cuts() const {
        return test == Test::Separated || test == Test::Diagonals ||
               test == Test::Cycles || test == Test::Walks;
    }
    bool exterior() const {
        return test == Test::Boundary || test == Test::Hit ||
               test == Test::Records || test == Test::Three || test == Test::Five ||
               test == Test::Recolor || local_cuts();
    }
    bool uses_band() const {
        return test == Test::Optimized || exterior() || test == Test::Packing;
    }

    // 200 times the denominator correction in the quadratic bound.
    int factor() const {
        if (test == Test::Common || uses_band()) return 1;
        return 200 + theta10 * (k + 1);
    }
    Int scale;
    Local local;
    map<Code, Rule> rules[8];
    Assignments assignments[8];
    vector<Subset> anchors[8], extensions[8];
    vector<const Rule *> lookup[8];
    map<char, int> counts;

    void read(istream &in) {
        string line;
        require(bool(getline(in, line)), "missing block");
        istringstream head(line);
        char kind;
        int shift;
        require(bool(head >> kind), "empty header");
        if (kind == 'L' || kind == 'V') {
            samples.by_vertex = kind == 'V';
            test = Test::Packing;
            unit = 100000000;
            if (samples.by_vertex) {
                require(bool(head >> lo >> hi >> offset >> root_scale) &&
                            root_scale == 10000000 && offset == 1000,
                        "invalid vertex packing target");
            } else {
                require(bool(head >> slope >> offset >> root_scale) && root_scale == 10000000 &&
                            slope == 400 && offset == 34,
                        "invalid edge packing target");
            }
        } else if (kind == 'W') {
            int tilt, divisor;
            test = Test::Records;
            unit = RecordLoad::unit;
            require(bool(head >> tilt >> divisor >> root_scale) && root_scale == 10000000 &&
                        tilt == 400 && divisor == 10, "invalid record target");
        } else if (kind == 'I') {
            test = Test::Cycles;
            unit = Diagonals::cycle_unit;
            int bound;
            require(bool(head >> bound >> root_scale) && bound == 540 && root_scale == 50000000,
                    "invalid pentagon density");
        } else if (kind == 'R') {
            test = Test::Walks;
            unit = WalkMoments::unit;
            walks.read(head, in, root_scale);
        } else if (kind == 'Z') {
            test = Test::Diagonals;
            unit = Diagonals::unit;
            Diagonals::read(head, root_scale);
        } else if (kind == 'K') {
            test = Test::Separated;
            unit = Separated::unit;
            induced.read(head, root_scale);
        } else if (kind == 'Y') {
            test = Test::Five;
            unit = FivePath::unit;
            int threshold;
            require(bool(head >> five.mode >> threshold >> root_scale) &&
                        0 <= five.mode && five.mode < FivePath::Count &&
                        threshold == FivePath::constants[five.mode] && root_scale == 10000000,
                    "invalid five-vertex path target");
        } else if (kind == 'T') {
            test = Test::Three;
            unit = Third::unit;
            int tangent, gain;
            require(bool(head >> tangent >> gain >> root_scale) &&
                        tangent == 19 && gain == 6 && root_scale == 10000000,
                    "invalid third-layer target");
        } else if (kind == 'G') {
            test = Test::Recolor;
            unit = Exterior::unit;
            int gain;
            require(bool(head >> gain >> root_scale) && gain == 11000 && root_scale == 10000000,
                    "invalid recoloring gain");
        } else if (kind == 'U' || kind == 'H') {
            test = kind == 'U' ? Test::Boundary : Test::Hit;
            unit = Exterior::unit;
            int tilt, target;
            if (test == Test::Hit)
                require(bool(head >> tilt) && tilt == 8, "invalid first-hit tilt");
            require(bool(head >> target >> root_scale) && root_scale == 10000000 &&
                        target == (test == Test::Boundary ? 45 : 5), "invalid exterior target");
        } else if (kind == 'A') {
            test = Test::Optimized;
            unit = SideGain::unit;
            require(bool(head >> side.a >> side.b >> side.c >> root_scale) &&
                        root_scale == 10000000 && side.a == 170 && side.b == -720 &&
                        side.c == 800,
                    "invalid side polynomial");
        } else if (kind == 'N') {
            test = Test::Common;
            unit = 100000000;
            require(bool(head >> lo >> hi >> slope >> offset >> root_scale) &&
                        root_scale == 10000000,
                    "invalid degree interval");
        } else {
            require(bool(head >> k >> rho >> shift >> theta10 >> root_scale) &&
                        (kind == 'B' || kind == 'F') && (k == 4 || k == 5) && shift == 500 &&
                        root_scale == 100000000,
                    "invalid block header");
            test = kind == 'F' ? Test::Pentagons : Test::Paths;
            require(test == Test::Pentagons ? rho == 0 && theta10 == 0 :
                    (k == 5 ? rho == 50 && theta10 == 7 : rho == 1000 && theta10 == 8),
                    "unexpected threshold or tilt");
        }
        end_row(head);
        scale = mul(root_scale, root_scale);
        while (getline(in, line)) {
            if (line == "E") return;
            istringstream row(line);
            require(bool(row >> kind), "empty line");
            ++counts[kind];
            int r, t;
            long long w = 0;
            if (kind == 'L') {
                require(bool(row >> t) && local_cuts() && 0 <= t && t < 1024,
                        "invalid five-root type");
                rules[5].try_emplace(t);
                induced.rows[t].emplace_back();
                induced.rows[t].back().read(row);
                continue;
            } else if (kind == 'F') {
                require(test == Test::Three, "unexpected orientation");
                third.read(row);
                continue;
            } else if (kind == 'J') {
                require(test == Test::Packing, "unexpected cycle");
                samples.read_cycle(row);
            } else if (kind == 'M') {
                require(uses_band() && (!local_cuts() || test == Test::Walks) &&
                            !band && bool(row >> w) && w > 0,
                        "invalid density moment");
                band = w;
            } else if (kind == 'Z') {
                require(test == Test::Common && !moment && bool(row >> w) && w > 0,
                        "invalid degree moment");
                moment = w;
            } else if (kind == 'I') {
                require(test == Test::Common && bool(row >> t >> w) &&
                            0 <= t && t < (1 << bits(8)) && w && degree.emplace(t, w).second,
                        "invalid degree row");
            } else if (kind == 'P') {
                require(!uses_band() && bool(row >> t >> w) && w > 0 &&
                            t >= 0 && t < prefix_count &&
                            local.prices.emplace(t, w).second,
                        "invalid price");
            } else {
                require(bool(row >> r >> t) && r >= 1 && r <= 7 && 0 <= t && t < (1 << bits(r)),
                        "invalid root type");
                if (kind == 'O' || kind == 'Y') {
                    require(test == Test::Packing && samples.valid(r, t),
                            "invalid marked square");
                    read_square(row, samples.flags[kind == 'Y'][r][t], r, t, samples.order());
                    continue;
                }
                if (kind == 'S' || kind == 'T') {
                    require(!uses_band() && (r == 3 || r == 5) && !(t & 1),
                            "invalid local square");
                    read_square(row, local.terms[kind == 'T'][r][t], r, t, 7);
                    continue;
                }
                auto &rule = rules[r][t];
                if (kind == 'Q') {
                    read_square(row, rule, r, t, r % 2 ? 9 : 8);
                    continue;
                }
                if (kind == 'C') {
                    if (test == Test::Recolor)
                        require(r == 7 && t > 0, "expected a nonempty seven-root cut");
                    string color;
                    require(bool(row >> color >> w) && w > 0 && color.size() == (1u << r) &&
                                color.find_first_not_of("01") == string::npos,
                            "invalid cut");
                    rule.cuts.push_back({color, w});
                } else {
                    require((kind == 'D' || (kind == 'B' && (test == Test::Diagonals || test == Test::Cycles))) &&
                                r == 7 && bool(row >> w) && w > 0,
                            "invalid density multiplier");
                    rule.densities.push_back(kind == 'D' ? w : -w);
                }
            }
            end_row(row);
        }
        throw runtime_error("missing block terminator");
    }

    void prepare() {
        if (!uses_band()) local.verify(scale, k, theta10, test);
        if (test == Test::Three) third.prepare();
        if (test == Test::Five) five.prepare();
        for (int r = 1; r <= 7; ++r) {
            if (r % 2) {
                prepare_rules(rules[r], assignments[r], r, 9);
                anchors[r] = subsets(9, r);
                extensions[r] = subsets(9 - r, (9 - r) / 2);
            } else {
                for (auto &[t, rule] : rules[r]) rule.prepare(r, 8);
            }
            lookup[r].resize(1 << bits(r));
            for (auto &[t, rule] : rules[r]) lookup[r][t] = &rule;
        }
    }

    // Sum over all 8! orders, including automorphism multiplicities.
    Int eight(Code g) const {
        Int sum = 0, correction = 0;
        Order p{};
        iota(p.begin(), p.end(), 0);
        do {
            Code t = restrict_to(g, p, 8);
            if (test == Test::Walks) {
                sum = add(sum, mul(band, walks.interval(t, false)));
            } else if (test == Test::Cycles) {
                sum = add(sum, mul(scale, -Diagonals::cycle(t, false)));
            } else if (test == Test::Diagonals) {
                // The diagonal score needs all nine slots.
            } else if (test == Test::Separated) {
                sum = add(sum, induced.score(t, scale, false));
            } else if (uses_band()) {
                // Independent edge probes have mean D, giving
                // (D - lo/10000) (hi/10000 - D).
                int m = edge(t, 0, 1) * (10000 * (lo + hi) - 100000000 * edge(t, 2, 3));
                sum = add(sum, mul(band, m - lo * hi));
                long long value = test == Test::Packing ?
                                      -(unit / 10000) * (offset + slope * edge(t, 0, 1)) :
                                  test == Test::Records ? RecordLoad::score(t) :
                                  test == Test::Three ? third.score(t, false) :
                                  test == Test::Five ? five.score(t) :
                                  exterior() ? Exterior::score(t, test) : side.variance(t);
                sum = add(sum, mul(scale, -value));
            } else if (test == Test::Common) {
                int a = edge(t, 0, 7), b = edge(t, 1, 7);
                int gap = slope * (a + b) + 2 * offset - 20000 * a * b;
                sum = add(sum, mul(local.scores[t % prefix_count], -gap * (unit / 20000)));
                // (lo+hi) E[d] - E[d^2] - lo*hi, with units 10^-8.
                int z = edge(t, 0, 1) * (10000 * (lo + hi) - 100000000 * edge(t, 0, 2));
                sum = add(sum, mul(moment, z - lo * hi));
            } else if (!(t & 1)) {
                auto gap = [&](int i) {
                    int a = edge(t, 0, i), b = edge(t, 1, i);
                    return (a + b) * (420 / (k + 1)) - 420 * a * b;
                };
                // The score measures c - (d_u+d_v)/(k+1). Two separate
                // probes give the square majorizing the positive deficit.
                Int v = local.scores[t % prefix_count];
                sum = add(sum, mul(v, -gap(7) * (unit / 420)));
                Int w = mul(scale / 1000000, rho * 5LL * (unit / (420 * 420)));
                correction = add(correction, mul(w, (21 + gap(2)) * (21 + gap(3))));
            }
            for (int r = 1; r <= 6; ++r) {
                auto rule = lookup[r][t % (1 << bits(r))];
                if (!rule) continue;
                int a = (t >> bits(r)) % (1 << r), b = (t >> bits(r + 1)) % (1 << r);
                sum = add(sum, probes(*rule, a, b, edge(t, r, r + 1), unit));
                if (!(r % 2)) sum = add(sum, mul(unit, product(*rule, t, r, 8)));
            }
        } while (next_permutation(p.begin(), p.begin() + 8));
        return add(mul(factor(), sum), mul(200, correction));
    }

    // Q rows with odd root count and C,D rows with seven roots.
    Int nine(Code g) const {
        Int sum = 0;
        for (int r : {1, 3, 5, 7}) {
            int k0 = (9 - r) / 2;
            for (const auto &root : anchors[r]) {
                auto it = assignments[r].find(restrict_to(g, root.pos, r));
                if (it == assignments[r].end()) continue;
                for (const auto &entry : it->second) {
                    Order p{};
                    for (int i = 0; i < r; ++i) p[i] = root.pos[entry.p[i]];
                    auto &rule = *entry.rule;
                    for (const auto &choice : extensions[r]) {
                        for (int j = r; j < 9; ++j) p[j] = root.pos[r + choice.pos[j - r]];
                        Code t = restrict_to(g, p, 9);
                        Int value = mul(unit, product(rule, t, r, 9));
                        if (r == 5 && local_cuts())
                            value = add(value, induced.local(t, false, unit));
                        if (r == 7) {
                            int a = (t >> 21) & 127, b = (t >> 28) & 127;
                            value = add(value, probes(rule, a, b, edge(t, 7, 8), unit));
                        }
                        sum = add(sum, mul(value, fact[k0] * fact[k0]));
                    }
                }
            }
        }
        return sum;
    }

    // For every ordered choice of the distinguished vertex and the ninth
    // position, evaluate the conditional lower or upper degree bound.
    DegreeTable degrees(Code g, const vector<Subset> &choices, set<Code> &seen) const {
        DegreeTable table{};
        if (test != Test::Common) return table;
        for (const auto &s : choices) {
            Code h = restrict_to(g, s.pos, 8);
            for (int i = 0; i < 8; ++i) {
                Code t = canonical(h, 8, i);
                seen.insert(t);
                auto it = degree.find(t);
                if (it == degree.end()) continue;
                auto w = it->second;
                int a = s.pos[i], b = s.pos[8];
                table[a][b] = mul(w, (10000 * edge(g, a, b) - (w > 0 ? lo : hi))
                                      * (unit / 10000));
            }
        }
        return table;
    }

    // Audit every labelling, without omitted-position tables or grouped
    // extensions. Clear the two probe denominators directly using m = k+1.
    Int direct(Code g, const DegreeTable &table) const {
        int m = k + 1;
        Int correction = mul(scale / 1000000, rho * (unit / (80 * m * m)));
        Int ordinary = 0, penalty = 0, five_sum = 0;
        Order p{};
        iota(p.begin(), p.end(), 0);
        do {
            Code t = restrict_to(g, p, 9);
            if (test == Test::Walks) {
                ordinary = add(ordinary, mul(band, walks.interval(t, true)));
                ordinary = add(ordinary, mul(scale, -walks.audit(t)));
            } else if (test == Test::Cycles) {
                ordinary = add(ordinary, mul(scale, -Diagonals::cycle(t, true)));
            } else if (test == Test::Diagonals) {
                ordinary = add(ordinary, mul(scale, -Diagonals::audit(t)));
            } else if (test == Test::Separated) {
                ordinary = add(ordinary, induced.score(t, scale, true));
            } else if (uses_band()) {
                if (test == Test::Five) five_sum = add(five_sum, five.audit36(t));
                ordinary = add(ordinary, mul(band, (10000 * edge(t, 0, 1) - lo)
                                                 * (hi - 10000 * edge(t, 2, 3))));
                long long value = test == Test::Packing ?
                                      -(unit / 10000) * (offset + slope * edge(t, 0, 1)) :
                                  test == Test::Records ? RecordLoad::audit(t) :
                                  test == Test::Three ? third.score(t, true) :
                                  test == Test::Five ? 0 :
                                  exterior() ? Exterior::audit(t, test) :
                                  side.variance(t) + side.audit(t);
                ordinary = add(ordinary, mul(scale, -value));
            } else if (test == Test::Common) {
                Int v = local.scores[t % prefix_count];
                int x = edge(t, 0, 7), y = edge(t, 1, 7);
                ordinary = add(ordinary, mul(v, x * y * unit - slope * (unit / 20000) * (x + y)
                                                 - offset * (unit / 10000)));
                // Use the product of the differences on the two probes.
                ordinary = add(ordinary, mul(moment, (10000 * edge(t, 0, 1) - lo)
                                                      * (hi - 10000 * edge(t, 0, 2))));
                ordinary = add(ordinary, table[p[0]][p[8]]);
            } else if (!(t & 1)) {
                auto diff = [&](int i) {
                    return edge(t, 0, i) + edge(t, 1, i) -
                           m * edge(t, 0, i) * edge(t, 1, i);
                };
                ordinary = add(ordinary, mul(local.scores[t % prefix_count],
                                             -diff(7) * (unit / m)));
                penalty = add(penalty, mul(correction, (m + 20 * diff(2)) * (m + 20 * diff(3))));
            }
            for (int r = 1; r <= 7; ++r) {
                auto q = lookup[r][t % (1 << bits(r))];
                if (!q) continue;
                int a = (t >> bits(r)) % (1 << r);
                int b = (t >> bits(r + 1)) % (1 << r);
                if (r == 5 && local_cuts())
                    ordinary = add(ordinary, induced.local(t, true, unit));
                ordinary = add(ordinary, probes(*q, a, b, edge(t, r, r + 1), unit));
                ordinary = add(ordinary, mul(unit, direct_product(*q, t, r, r % 2 ? 9 : 8)));
            }
        } while (next_permutation(p.begin(), p.end()));
        if (test == Test::Five) {
            require(five_sum % 36 == 0, "nonintegral path score");
            ordinary = add(ordinary, mul(scale, -five_sum / 36));
        }
        return add(mul(factor(), ordinary), mul(200, penalty));
    }

    // Every nonempty seven-vertex type must carry enough cut weight.
    // Deleting a vertex from all eight-vertex types covers every type
    // because an isolated vertex may always be appended.
    void coverage(const set<Code> &types8) const {
        set<Code> types;
        for (Code g : types8)
            for (const auto &choice : subsets(8, 7))
                types.insert(canonical(restrict_to(g, choice.pos, 7), 7));
        require(types.size() == 107 && types.count(0), "missing root types");
        for (Code t : types) {
            if (!t) continue;
            Order p{};
            iota(p.begin(), p.end(), 0);
            Int total = 0;
            int edges = 0;
            for (int j = 1; j < 7; ++j)
                for (int i = 0; i < j; ++i)
                    edges += edge(t, i, j);
            do {
                auto rule = lookup[7][restrict_to(t, p, 7)];
                if (rule)
                    for (const auto &c : rule->cuts)
                        total = add(total, c.weight);
            } while (next_permutation(p.begin(), p.begin() + 7));
            require(mul(21, total) >= mul(2 * edges * fact[7], scale),
                    "insufficient coverage for root " + to_string(t));
        }
    }

    void check(const set<Code> &types8, const set<Code> &types9, bool audit) {
        prepare();
        if (test == Test::Recolor) coverage(types8);
        map<Code, Int> values, sampled;
        if (test == Test::Packing) samples.prepare(types8);
        for (Code g : types8) {
            values[g] = eight(g);
            if (test != Test::Packing) continue;
            Int v = samples.score(g, scale, false);
            if (audit) require(v == samples.score(g, scale, true), "sample sums disagree");
            sampled[g] = mul(-unit, v);
        }
        Int largest = 0;
        bool first = true;
        auto choices = subsets(9, 8);
        set<Code> seen;
        for (Code g : types9) {
            Int sum = mul(factor(), nine(g));
            if (test == Test::Optimized) sum = add(sum, mul(scale, -side.sum9(g)));
            if (test == Test::Walks) sum = add(sum, mul(scale, -walks.sum(g)));
            if (test == Test::Diagonals) sum = add(sum, mul(scale, -Diagonals::sum(g)));
            auto table = degrees(g, choices, seen);
            for (const auto &row : table)
                for (Int v : row) sum = add(sum, mul(fact[7], v));
            Int packing_score = 0;
            for (const auto &choice : choices) {
                Code h = canonical(restrict_to(g, choice.pos, 8), 8);
                sum = add(sum, values.at(h));
                if (test == Test::Packing) packing_score = add(packing_score, sampled.at(h));
            }
            if (audit) require(sum == direct(g, table), "direct sum disagrees on " + to_string(g));
            sum = add(sum, packing_score);
            if (first || largest < sum) largest = sum;
            first = false;
        }
        Int den = mul(unit * fact[9], mul(factor(), scale));
        if (test == Test::Packing) {
            cout << "five-cycle packing, " << (samples.by_vertex ? "vertices" : "edges");
            if (samples.by_vertex) cout << ", density " << lo << " to " << hi;
        } else if (exterior()) {
            cout << (test == Test::Boundary ? "boundary cost" :
                     test == Test::Hit ? "first-hit saving" :
                     test == Test::Walks ? "walk moments" :
                     test == Test::Cycles ? "pentagon density" :
                     test == Test::Diagonals ? "five diagonals" :
                     test == Test::Three ? "third-layer saving" :
                     test == Test::Five ? "five-vertex paths " + to_string(five.mode) :
                     test == Test::Separated && induced.mode >= Separated::matching ?
                         "pentagon and edge " + to_string(induced.mode - Separated::matching) :
                     test == Test::Separated ? "induced matching " + to_string(induced.mode) :
                     test == Test::Recolor ? "seven-root recoloring" : "path records");
            if (test == Test::Walks) cout << ", density " << walks.low << " to " << walks.high;
        } else if (test == Test::Optimized) {
            cout << "optimized side";
        } else if (test == Test::Common) {
            require(seen.size() == 2022, "wrong number of rooted diagrams");
            for (auto [t, w] : degree) require(seen.count(t), "unknown rooted diagram");
            cout << "common, degrees " << lo << " to " << hi;
        } else {
            cout << (test == Test::Pentagons ? "pentagons" : "paths") << ", k = " << k
                 << ", rho = " << rho << "/1000000, theta = " << theta10 << "/10";
        }
        for (auto [tag, count] : counts) cout << ", " << tag << ' ' << count;
        cout << "\nlargest sum " << decimal(largest) << ", denominator " << decimal(den);
        if (test == Test::Separated)
            cout << ", margin (10^-12) " << decimal(mul(largest / (den / Separated::unit), -1)) << endl;
        else
            cout << ", margin (10^-9) " << decimal(mul(largest / (den / 1000000000), -1)) << endl;
        if (test == Test::Walks) {
            require(largest < mul(-WalkMoments::target, den / 100000), "insufficient walk bound");
            return;
        }
        if (test == Test::Cycles) {
            require(mul(largest, 1000000) < mul(-540, den), "insufficient pentagon density");
            return;
        }
        if (test == Test::Diagonals) {
            require(mul(largest, 4000000) < -den, "insufficient diagonal margin");
            return;
        }
        if (exterior() || test == Test::Packing) {
            require(largest < 0, "insufficient exterior margin");
            return;
        }
        int divisor = test == Test::Optimized ? 100000 : test == Test::Common ? 400000 :
                      test == Test::Pentagons ? 1000000 : k == 5 ? 300000 : 80000;
        int numerator = test == Test::Paths && k == 4 ? 7 : 1;
        require(den % divisor == 0 && largest < mul(-numerator, den / divisor),
                "insufficient margin");
    }
};
} // namespace

int main(int argc, char **argv) try {
    bool intervals = argc > 1 && string(argv[1]) == "--degrees";
    bool opt = argc > 1 && string(argv[1]) == "--side";
    bool exterior = argc > 1 && string(argv[1]) == "--exterior";
    bool recolor = argc > 1 && string(argv[1]) == "--recolor";
    bool third = argc > 1 && string(argv[1]) == "--third";
    bool five = argc > 1 && string(argv[1]) == "--five";
    bool walks = argc > 1 && string(argv[1]) == "--walks";
    bool diagonals = argc > 1 && string(argv[1]) == "--diagonals";
    bool remote = argc > 1 && string(argv[1]) == "--remote";
    bool matching = argc > 1 && string(argv[1]) == "--matching";
    bool packing = argc > 1 && string(argv[1]) == "--packing";
    bool vertices = argc > 1 && string(argv[1]) == "--vertices";
    int file = (intervals || opt || exterior || five || third || recolor || matching || remote ||
                diagonals || walks || packing || vertices) ? 2 : 1;
    bool audit = argc == file + 2 && string(argv[file + 1]) == "--direct";
    require(argc == file + 1 || audit,
            "usage: check-paths [--degrees|--side|--exterior|--five|--third|--recolor|--matching|--remote|--diagonals|--walks|--packing|--vertices] file [--direct]");
    ifstream in(argv[file]);
    require(bool(in), "cannot open input file");
    auto types8 = graphs(8), types9 = graphs();
    int blocks = matching ? Separated::matching : remote ? Separated::remote :
                 five ? FivePath::Count : (vertices || diagonals || walks) ? 2 :
                 (opt || third || recolor || packing) ? 1 : 3;
    for (int i = 0; i < blocks; ++i) {
        Block block;
        block.read(in);
        if (vertices) {
            constexpr int endpoints[] = {2486, 2800, 3197};
            require(block.test == Test::Packing && block.samples.by_vertex &&
                        block.lo == endpoints[i] && block.hi == endpoints[i+1],
                    "unexpected vertex packing interval");
        } else if (packing) {
            require(block.test == Test::Packing && !block.samples.by_vertex,
                    "expected edge packing");
        } else if (walks) {
            constexpr int endpoints[] = {24858, 27000, 31970};
            require(block.test == Test::Walks && block.walks.low == endpoints[i] &&
                        block.walks.high == endpoints[i+1], "unexpected walk interval");
        } else if (diagonals) {
            require(block.test == (i ? Test::Cycles : Test::Diagonals), "expected five diagonals or density");
        } else if (remote) {
            require(block.test == Test::Separated && block.induced.mode == i + Separated::matching,
                    "wrong pentagon and edge block");
        } else if (matching) {
            require(block.test == Test::Separated && block.induced.mode == i, "wrong matching block");
        } else if (five) {
            require(block.test == Test::Five && block.five.mode == i, "wrong path test order");
        } else if (third) {
            require(block.test == Test::Three, "expected a third-layer block");
        } else if (recolor) {
            require(block.test == Test::Recolor, "expected a recoloring block");
        } else if (exterior) {
            constexpr Test expected[] = {Test::Boundary, Test::Hit, Test::Records};
            require(block.test == expected[i], "expected boundary, first-hit and record blocks");
        } else if (opt) {
            require(block.test == Test::Optimized, "expected optimized side");
        } else if (intervals) {
            constexpr int lower[] = {2476, 2640, 2790}, upper[] = {2650, 2800, 3207};
            require(block.test == Test::Common && block.lo == lower[i] && block.hi == upper[i] &&
                        block.slope == (i == 0 ? 4980 : 6700) &&
                        block.offset == (i == 0 ? -400 : -855), "unexpected degree interval");
        } else {
            require(block.k == (i == 0 ? 5 : 4) && (block.test == Test::Pentagons) == (i == 2),
                    "expected fifth, quarter and pentagon blocks in order");
        }
        block.check(types8, types9, audit);
    }
    require(in.peek() == EOF && in.eof() && !in.bad(), "extra block or input error");
} catch (const std::exception &err) {
    std::cerr << err.what() << '\n';
    return 1;
}
