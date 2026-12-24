// Find candidate bases for check_cut_covers.py. Only the independent
// integer checker decides whether any of these certificates is valid.
// Input: twin-free support file from search_bipartization.cpp, g=5, n<=17.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace {
using Mask = std::uint64_t;
using namespace std;
Mask bit(int i) { return Mask{1} << i; }
int low(Mask a) { return __builtin_ctzll(a); }
int size_of(Mask a) { return __builtin_popcountll(a); }

// A cut has objective coefficient one, and one incidence per uncut edge.
// With a weight ordering available, a column can instead have entries
// +1 and -factor with zero objective. Its code gives the comparison used.
struct Column {
    Mask positive;
    int code;
    int negative = -1;
    double factor = 0;
    double dot(const double* row) const {
        double result = 0;
        for (Mask z = positive; z; z &= z-1) result += row[low(z)];
        if (negative >= 0) result -= factor*row[negative];
        return result;
    }
};

// Maximize the sum of the cut coefficients subject to unit load bounds.
// Keep the inverse basis, right hand side, and objective row. A negative
// basis id denotes the corresponding original slack. We only need value 4.
struct Basis {
    int m;
    double b[65][65]{};
    int id[64]{};
    explicit Basis(int edges) : m(edges) {
        for (int i=0; i<m; ++i) {
            b[i][i] = b[i][m] = 1;
            id[i] = -i-1;
        }
    }

    bool solve(const vector<Column>& columns) {
        for (int iter=0; iter<2000; ++iter) {
            if (b[m][m] >= 4-1e-8) return true;
            int enter = 0;
            double value = 1;
            for (int j=0; j<m; ++j) {
                if (1+b[m][j] < value) {
                    enter = -j-1;
                    value = 1+b[m][j];
                }
            }
            for (int j=0; j<int(columns.size()); ++j) {
                const auto& c = columns[j];
                double p = c.dot(b[m]) + (c.negative >= 0);
                if (p < value) {
                    enter = j;
                    value = p;
                }
            }
            if (value >= 1-1e-8) return false;
            double a[65];
            for (int i=0; i<=m; ++i)
                a[i] = enter<0 ? b[i][-enter-1] : columns[enter].dot(b[i]);
            if (enter>=0 && columns[enter].negative<0) --a[m];

            // Break ratio ties lexicographically using the inverse basis.
            int r = -1;
            for (int i=0; i<m; ++i) {
                if (a[i] <= 1e-8) continue;
                if (r < 0) {
                    r = i;
                    continue;
                }
                for (int j=m; j>=0; --j) {
                    double diff = b[i][j]*a[r] - b[r][j]*a[i];
                    if (abs(diff) > 1e-7) {
                        if (diff < 0) r = i;
                        break;
                    }
                }
            }
            if (r < 0) return false;
            for (int i=0; i<=m; ++i)
                if (i != r && a[i] != 0)
                    for (int j=0; j<=m; ++j) b[i][j] -= a[i]*b[r][j]/a[r];
            for (int j=0; j<=m; ++j) b[r][j] /= a[r];
            id[r] = enter;
        }
        return false;
    }

    void emit(const vector<Column>& columns) const {
        Mask tight = bit(m)-1;
        for (int i=0; i<m; ++i)
            if (id[i]<0) tight ^= bit(-id[i]-1);
        cout << ' ' << tight;
        for (int i=0; i<m; ++i)
            if (id[i]>=0) cout << ' ' << columns[id[i]].code;
    }
};

struct Support {
    int n, m;
    Mask incident[17]{};
    int edge[17][17]{};
    Support(int order, const string& key) : n(order), m(0) {
        if (n<5 || n>17 || int(key.size()) != n*(n-1)/2 ||
            key.find_first_not_of("01") != string::npos || count(key.begin(),key.end(),'1') >= 64)
            throw invalid_argument("bad support");
        for (int j=0; j<n; ++j)
            for (int i=0; i<j; ++i)
                if (key[j*(j-1)/2+i]=='1') {
                    incident[i] |= bit(m);
                    incident[j] |= bit(m);
                    edge[i][j] = edge[j][i] = ++m;
                }
    }
    template<class Test>
    void append(vector<Column>& cols, Test accept) const {
        Mask uncut = bit(m)-1;
        for (int i=1; i<(1<<(n-1)); ++i) {
            uncut ^= incident[low(i)];
            if (accept(uncut)) cols.push_back({uncut, i^(i>>1)});
        }
    }

    bool find_cover(int region) const {
        vector<Column> cols;
        append(cols, [&](Mask e){ return size_of(e)<=m/4+2; });
        auto compare = [&](int u, int v, double factor, int offset) {
            for (int i=0; i<n; ++i)
                if (edge[u][i] && edge[v][i])
                    cols.push_back({bit(edge[v][i]-1), -1-offset-i, edge[u][i]-1, factor});
        };
        // Three cones according to x[10] / x[9]. No division by a weight.
        if (region==1) compare(10,9,1,0);
        if (region==2) {
            compare(10,9,0.5,0);
            compare(9,10,1,n);
        }
        if (region==3) compare(9,10,2,0);
        Basis p(m);
        for (int round=0; round<20; ++round) {
            if (p.solve(cols)) {
                p.emit(cols);
                return true;
            }
            // Add improving cuts from the full list. Failure to find any
            // is not used as an impossibility certificate.
            auto old = cols.size();
            append(cols, [&](Mask e){ return Column{e,0}.dot(p.b[m])<1-1e-7; });
            if (cols.size()==old) break;
        }
        return false;
    }
};
}  // namespace

int main() try {
    int n, beta;
    std::string key;
    while (std::cin >> n >> beta >> key) {
        if (n==2) continue;
        Support graph(n,key);
        std::cout << key;
        if (!graph.find_cover(0)) {
            if (n!=17) throw std::runtime_error("missing cover");
            for (int region=1; region<=3; ++region) {
                std::cout << " |";
                if (!graph.find_cover(region)) throw std::runtime_error("missing regional cover");
            }
        }
        std::cout << '\n';
    }
    return std::cin.eof() ? 0 : 1;
} catch (const std::exception& e) {
    std::cerr << e.what() << '\n';
    return 1;
}
