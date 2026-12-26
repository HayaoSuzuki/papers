// Find candidate bases for check_cut_covers.py. Only the independent
// integer checker decides whether any of these certificates is valid.
// Default input: supports from search_bipartization.cpp, g=5, n<=17.
// --targets: read upper triangles from search_bipartization --targets and
// emit integer cut trees for orders 18 and 19. X requests a cubic proof.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <sstream>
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
    alignas(64) double b[65][64]{};
    int cursor = 0;
    int id[64]{};
    explicit Basis(int edges) : m(edges) {
        for (int i=0; i<m; ++i) {
            b[i][i] = b[i][m] = 1;
            id[i] = -i-1;
        }
    }

    bool solve(const vector<Column>& columns, bool partial=false) {
        for (int iter=0; iter<2000; ++iter) {
            // The larger targets only require 3197/800. Leave a margin
            // for rounding the distribution at a leaf to integers.
            if (b[m][m] >= (partial ? 3.99626 : 4-1e-8)) return true;
            int enter = 0;
            double value = 1;
            for (int j=0; j<m; ++j) {
                if (1+b[m][j] < value) {
                    enter = -j-1;
                    value = 1+b[m][j];
                }
            }
            for (int work=0; work<int(columns.size()); ++work) {
                int j = cursor++;
                if (cursor==int(columns.size())) cursor = 0;
                const auto& c = columns[j];
                double p = c.dot(b[m]) + (c.negative >= 0);
                if (p < value) {
                    enter = j;
                    value = p;
                }
                if (partial && work>=79 && value<1-1e-8) break;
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
            for (int i=0; i<=m; ++i) {
                if (i==r || a[i]==0) continue;
                if (partial) {
                    double f = a[i]/a[r];
                    for (int j=0; j<64; ++j) b[i][j] -= f*b[r][j];
                } else {
                    for (int j=0; j<=m; ++j) b[i][j] -= a[i]*b[r][j]/a[r];
                }
            }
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
    Mask incident[19]{};
    int edge[19][19]{};
    Support(int order, const string& key) : n(order), m(0) {
        if (n<5 || n>19 || int(key.size()) != n*(n-1)/2 ||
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

struct Comparison {
    int i, j, a, b;   // a*x_i <= b*x_j
};

struct Target : Support {
    Mask higher[19]{};
    Comparison path[12]{};
    int nodes = 0;
    ostringstream proof;

    Target(int n, const string& key) : Support(n,key) {
        for (int i=0; i<n; ++i)
            for (int j=i+1; j<n; ++j)
                if (edge[i][j]) higher[i] |= bit(edge[i][j]-1);
    }

    // Color vertices in reverse order. Only the edges to already colored
    // vertices contribute to the running cost. Failed searches are harmless.
    void price(vector<Column>& cols, const double* row, int k,
               Mask same, Mask fixed, int code, double cost) const {
        if (k<0) {
            cols.push_back({fixed,code});
            return;
        }
        for (int side=0; side<2; ++side) {
            Mask colors = same ^ (side ? incident[k] : 0);
            Mask add = colors & higher[k];
            double next = cost + Column{add,0}.dot(row);
            if (next < 1-1e-7)
                price(cols,row,k-1,colors,fixed|add,code|(side<<k),next);
        }
    }

    // Product edge prices would order a*y_ik and b*y_jk the same way
    // for every common neighbor k. Prefer a comparison that excludes the
    // current prices by a large margin in both children.
    bool choose(const double* y, Comparison& best) const {
        double top = 1e-6;
        for (int u=0; u<n; ++u) for (int v=u+1; v<n; ++v) {
            int count = 0, common[19];
            for (int i=0; i<n; ++i)
                if (edge[u][i] && edge[v][i]) common[count++] = i;
            if (count<2) continue;
            for (int a=1; a<=10; ++a) for (int b=1; b<=10; ++b) {
                double left = 0, right = 0;
                for (int i=0; i<count; ++i) {
                    int k = common[i];
                    double d = a*y[edge[u][k]-1] - b*y[edge[v][k]-1];
                    left = max(left,d/b);
                    right = max(right,-d/a);
                }
                double score = min(left,right)/(1+.01*(a+b));
                if (score>top) {
                    best = {u,v,a,b};
                    top = score;
                }
            }
        }
        return top>1e-6;
    }

    bool leaf(const vector<Column>& cols, const Basis& p) {
        // The LP used +1 and -a/b. The checker uses +b and -a.
        long long w[64]{};
        int count = 0;
        for (int i=0; i<m; ++i) if (p.id[i]>=0) {
            int code = cols[p.id[i]].code;
            int divisor = code<0 ? path[(-1-code)/n].b : 1;
            double value = p.b[i][m];
            if (!isfinite(value) || abs(value)>1e4) return false;
            w[i] = llround(value*1e9/divisor);
            if (w[i]>0) ++count;
        }
        if (!count) return false;
        proof << ' ' << count;
        for (int i=0; i<m; ++i)
            if (w[i]>0) proof << ' ' << cols[p.id[i]].code << ' ' << w[i];
        return true;
    }

    bool visit(vector<Column>& cols, Basis& p, int depth) {
        if (++nodes>128) return false;
        for (int round=0; round<24; ++round) {
            if (p.solve(cols,true)) return leaf(cols,p);
            auto old = cols.size();
            price(cols,p.b[m],n-2,bit(m)-1,0,0,0);
            if (old==cols.size()) break;
        }
        Comparison c;
        if (depth>=12 || !choose(p.b[m],c)) return false;
        proof << " 0 " << c.i << ' ' << c.j << ' ' << c.a << ' ' << c.b;
        auto old = cols.size();
        for (int side=0; side<2; ++side) {
            path[depth] = c;
            for (int k=0; k<n; ++k)
                if (edge[c.i][k] && edge[c.j][k])
                    cols.push_back({bit(edge[c.j][k]-1),-1-depth*n-k,
                                    edge[c.i][k]-1,double(c.a)/c.b});
            Basis child(p);
            if (!visit(cols,child,depth+1)) return false;
            cols.resize(old);
            c = {c.j,c.i,c.b,c.a};
        }
        return true;
    }

    bool generate() {
        vector<Column> cols;
        cols.reserve(2000);
        append(cols,[&](Mask e){ return size_of(e)<=m/4+2; });
        Basis p(m);
        return visit(cols,p,0);
    }
};

void generate_trees() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    string key;
    int count = 0, missing = 0;
    while (cin >> key) {
        if (key.size()<=136) continue; // through order 17
        Target graph(key.size()==153 ? 18 : 19,key);
        if (graph.generate()) cout << key << graph.proof.str() << '\n';
        else {
            cout << key << " X\n";
            ++missing;
        }
        if (++count%100000==0) cerr << count << " targets processed\n";
    }
    if (!cin.eof() || !cout.flush()) throw runtime_error("target file I/O failed");
    cerr << count << " targets, " << missing << " require cubic proofs\n";
}
}  // namespace

int main(int argc, char** argv) try {
    if (argc==2 && string(argv[1])=="--targets") {
        generate_trees();
        return 0;
    }
    if (argc!=1) return 2;
    int n, beta;
    std::string key;
    while (std::cin >> n >> beta >> key) {
        if (n==2) continue;
        if (n>17) throw invalid_argument("use --targets for orders 18 and 19");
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
