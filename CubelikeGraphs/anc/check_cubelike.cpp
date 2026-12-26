// Integer certificate for the character cut of a triangle-free cubelike graph.
// c++ -O3 -std=c++17 check_cubelike.cpp -o /tmp/check-cubelike
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using namespace std;
using Mask = uint32_t;
using Int = __int128;

void require(bool ok, const string &message) {
    if (!ok) throw runtime_error(message);
}

string decimal(Int n) {
    if (n < 0) return "-" + decimal(-n);
    if (n < 10) return string(1, char('0' + n));
    return decimal(n / 10) + decimal(n % 10);
}

struct Row {
    char kind;
    unsigned root;
    array<int, 256> w{};
};

using Set6 = uint64_t;
using Histogram = array<int, 17>;
constexpr int types = 39, blocks = 8, group = 9999360;
constexpr int bound = 10000000;
struct Block {
    int lo, hi;
    int64_t lower[types], upper[types];
    vector<Row> rows;
    int64_t gram[10][types][types]{};
    Int unit[types]{};
    Int largest = 0;
};
Block cert[blocks];
Set6 plane[64];
Mask rep[types];
map<Histogram, int> indexOf;

void read(istream &in) {
    int endpoint = 0;
    for (Block &b : cert) {
        int count;
        require(bool(in >> b.lo >> b.hi >> count) && b.lo == endpoint &&
                    b.lo < b.hi && b.hi <= 300 && 0 < count && count <= 100, "bad block");
        endpoint = b.hi;
        for (auto weights : {b.lower, b.upper})
            for (int t = 0; t < types; ++t)
                require(bool(in >> weights[t]) && 0 <= weights[t] &&
                        weights[t] <= int64_t(bound) * bound, "bad density weight");
        for (int k = 0; k < count; ++k) {
            Row r{};
            require(bool(in >> r.kind >> r.root), "missing row");
            int size;
            switch (r.kind) {
                case 'A': size = 256; require(r.root < 256, "bad A root"); break;
                case 'B': case 'C': size = 128; require(r.root < 2, "bad B/C root"); break;
                case 'F': size = types; require(r.root < 10, "bad F root"); break;
                default: throw runtime_error("unknown row type");
            }
            for (int i = 0; i < size; ++i)
                require(bool(in >> r.w[i]) && -bound <= r.w[i] && r.w[i] <= bound,
                        "bad coefficient");
            if (r.kind == 'F') {
                for (int i = 0; i < types; ++i)
                    for (int j = 0; j < types; ++j)
                        b.gram[r.root][i][j] += int64_t(r.w[i]) * r.w[j];
            } else {
                b.rows.push_back(r);
            }
        }
    }
    in >> ws;
    require(in.eof() && endpoint == 300, "bad certificate length");
}

// Index a three-dimensional restriction by the seven nonzero vectors
// in binary order, with the shared root at position 1.
unsigned label(Mask s, unsigned y, unsigned w) {
    unsigned result = 0;
    for (unsigned j = 1; j < 8; ++j) {
        unsigned v = (j & 1) ^ ((j & 2) ? y : 0) ^ ((j & 4) ? w : 0);
        result |= ((s >> v) & 1u) << (j - 1);
    }
    return result;
}

// Sum of rows A, B, C in the given basis, multiplied by 1000.
Int score(Mask s, const vector<Row> &rows) {
    const unsigned a = label(s, 2, 4), b = label(s, 8, 16), c = label(s, 2, 16);
    Int total = 0;
    for (const Row &r : rows) {
        if (r.kind == 'A') {
            if ((s & 255) == r.root)
                total += Int(1000) * r.w[(s >> 8) & 255] * r.w[(s >> 16) & 255];
        } else if (((s >> 1) & 1) == r.root) {
            if (r.kind == 'B') {
                total += Int(1000) * r.w[a] * r.w[b];
            } else {
                // 2 xor 8 = 10. In the diagonal term the draw at 8 is fresh.
                if (s & (1u << 10)) total += Int(1000) * r.w[a] * r.w[b];
                total += Int((s & (1u << 8)) ? 876 : -124) * r.w[a] * r.w[c];
            }
        }
    }
    return total;
}

// Include the empty set. Adding j forbids every sum of j with a previous
// point. A strictly increasing list generates each sum-free set once.
void enumerate(Mask s, Mask available, vector<Mask> &sets) {
    sets.push_back(s);
    while (available) {
        unsigned j = __builtin_ctz(available);
        available &= available - 1;
        Mask next = available;
        for (Mask t = s; t; t &= t - 1)
            next &= ~(1u << (j ^ __builtin_ctz(t)));
        enumerate(s | (1u << j), next, sets);
    }
}

// Orbits under these two linear maps suffice if their hyperplane
// histograms are distinct. The latter are invariant under all basis changes.
Mask transform(Mask s, bool rotate) {
    Mask result = 0;
    for (; s; s &= s - 1) {
        unsigned j = __builtin_ctz(s);
        unsigned k = rotate ? ((j << 1) & 31) | (j >> 4) : j ^ ((j & 1) << 1);
        result |= 1u << k;
    }
    return result;
}

void classify() {
    for (int i = 0; i < 64; ++i)
        for (int x = 0; x < 64; ++x)
            if (!__builtin_parity(i & x)) plane[i] |= Set6(1) << x;
    vector<Mask> sets;
    sets.reserve(2534530);
    enumerate(0, ~Mask(1), sets);
    sort(sets.begin(), sets.end());
    require(sets.size() == 2534530 && adjacent_find(sets.begin(), sets.end()) == sets.end(),
            "incorrect enumeration");
    vector<bool> seen(sets.size());
    vector<Mask> orbit;
    int count = 0;
    for (size_t i = 0; i < sets.size(); ++i) {
        if (seen[i]) continue;
        seen[i] = true;
        orbit.clear();
        orbit.push_back(sets[i]);
        require(count < types, "too many types");
        for (size_t j = 0; j < orbit.size(); ++j) {
            Mask s = orbit[j];
            for (Block &b : cert) b.unit[count] += score(s, b.rows);
            for (bool rotate : {false, true}) {
                Mask t = transform(s, rotate);
                auto it = lower_bound(sets.begin(), sets.end(), t);
                require(it != sets.end() && *it == t, "missing image");
                size_t k = it - sets.begin();
                if (!seen[k]) {
                    seen[k] = true;
                    orbit.push_back(t);
                }
            }
        }
        require(group % orbit.size() == 0, "bad orbit size");
        // Each mask occurs equally often among all ordered bases.
        for (Block &b : cert) b.unit[count] *= group / orbit.size();
        rep[count] = sets[i];
        Histogram h{};
        for (int j = 1; j < 32; ++j) ++h[__builtin_popcount(sets[i] & Mask(plane[j]))];
        require(indexOf.emplace(h, count).second, "ambiguous type");
        ++count;
    }
    require(count == types, "incorrect orbit count");
    cout << sets.size() << " sum-free sets, " << count << " types in dimension 5\n";
}

// A four-point root with XOR zero has code 9. Other roots use their size.
int rootCode(int size, Set6 root) {
    if (size != 4) return size;
    int sum = 0;
    for (; root; root &= root - 1) sum ^= __builtin_ctzll(root);
    return sum == 0 ? 9 : 4;
}

int checked = 0;
void check(Set6 s) {
    int w[64], type[64];
    for (int i = 0; i < 64; ++i) w[i] = __builtin_popcountll(s & plane[i]);
    Int total[blocks]{};
    for (int i = 1; i < 64; ++i) {
        Histogram h{};
        // Within plane i, normals j and i xor j specify the same hyperplane.
        for (int j = 1; j < 64; ++j)
            if (j < (i ^ j)) ++h[(w[i] + w[j] + w[i ^ j] - w[0]) / 2];
        int t = type[i] = indexOf.at(h);
        int outside = w[0] - w[i];
        for (int k = 0; k < blocks; ++k) {
            const Block &b = cert[k];
            Int density = Int(b.lower[t]) * (125 * outside - 4 * b.lo)
                        + Int(b.upper[t]) * (4 * b.hi - 125 * outside);
            // Common denominator 4000 * group * 63 * 62.
            total[k] += 62 * (4 * b.unit[t] + group * density);
        }
    }
    // Each unordered pair represents two ordered draws. Gram entries are
    // at most 100 * 10^14 in absolute value. All totals fit in 128 bits.
    for (int i = 1; i < 64; ++i) {
        for (int j = i + 1; j < 64; ++j) {
            Set6 root = s & plane[i] & plane[j];
            int r = rootCode(__builtin_popcountll(root), root);
            for (int k = 0; k < blocks; ++k)
                total[k] += Int(8000) * group * cert[k].gram[r][type[i]][type[j]];
        }
    }
    for (int k = 0; k < blocks; ++k) {
        if (total[k] >= 0)
            throw runtime_error("nonnegative at " + to_string(s) + " in block " + to_string(k));
        if (!checked || total[k] > cert[k].largest) cert[k].largest = total[k];
    }
    ++checked;
}

// Fix a maximum-weight hyperplane H. The opposite coset is an independent
// set for differences from H. Its two halves along any nonzero normal
// must each fit alongside the part of H perpendicular to that normal.
struct Extensions {
    Mask base, forbidden[32];
    int limit[32];

    void visit(Mask top, Mask available) const {
        for (int j = 1; j < 32; ++j) {
            Mask half = Mask(plane[j]);
            if (__builtin_popcount(top & half) > limit[j] ||
                __builtin_popcount(top & ~half) > limit[j]) return;
        }
        check(base | (Set6(top) << 32));
        while (available) {
            int x = __builtin_ctz(available);
            available &= available - 1;
            visit(top | (1u << x), available & ~forbidden[x]);
        }
    }

    void run(Mask h) {
        base = h;
        for (int j = 0; j < 32; ++j) {
            forbidden[j] = 0;
            for (Mask t = h; t; t &= t - 1)
                forbidden[j] |= 1u << (j ^ __builtin_ctz(t));
            limit[j] = __builtin_popcount(h & ~Mask(plane[j]));
        }
        check(h);
        // A shear fixing H sends an arbitrary point of a nonempty top to zero.
        visit(1, ~Mask(1) & ~h);
    }
};
} // namespace

int main(int argc, char **argv) try {
    require(argc == 2, "usage: check-cubelike cubelike_cuts.txt");
    ifstream in(argv[1]);
    read(in);
    classify();
    for (Mask h : rep) Extensions{}.run(h);
    require(checked == 123618, "unexpected extension count");
    cout << checked << " normalized sets in dimension 6\n";
    for (const Block &b : cert)
        cout << b.lo << " to " << b.hi << " per thousand, maximum "
             << decimal(b.largest) << '\n';
} catch (const exception &error) {
    cerr << error.what() << '\n';
    return 1;
}
