// Independent integer verification for the order-18 and order-19 part of
// the small-target theorem. Input files: targets, cut trees, cubic proofs.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace {
using namespace std;
using Int = __int128;
constexpr int N = 19;
constexpr int counts[] = {0,0,0,0,0,1,0,0,1,1,2,4,8,24,91,441,2728,
                          22078,232454,3060073};

void require(bool condition, const char* message) {
    if (!condition) throw runtime_error(message);
}

long long number(istream& in, long long lo, long long hi) {
    long long v;
    require(bool(in>>v) && lo<=v && v<=hi,"missing or out-of-range integer");
    return v;
}

struct Comparison {
    int i, j, a, b;
};

struct Target {
    int n;
    vector<pair<int,int>> edges;
    int index[N][N]{};
    Comparison path[12]{};
    int leaves = 0;

    Target(int order, const string& key) : n(order) {
        int adj[N]{};
        int bit = 0;
        for (int j=0; j<n; ++j) for (int i=0; i<j; ++i) {
            if (key[bit++]!='1') continue;
            adj[i] |= 1<<j;
            adj[j] |= 1<<i;
            edges.emplace_back(i,j);
            index[i][j] = index[j][i] = edges.size();
        }
        for (int j=0; j<n; ++j) for (int i=0; i<j; ++i) {
            require(adj[i]!=adj[j],"twin vertices");
            require(bool(index[i][j])!=bool(adj[i]&adj[j]),"triangle or addable edge");
        }
    }

    // A zero starts a split followed by both subtrees in preorder.
    // At a leaf, nonnegative codes are two-colorings. A negative code
    // -1-t*n-k uses comparison t on the path and common neighbor k.
    void tree(istream& in, int depth=0) {
        int size = number(in,0,edges.size());
        if (!size) {
            require(depth<12,"tree too deep");
            int i = number(in,0,n-1), j = number(in,0,n-1);
            int a = number(in,1,10), b = number(in,1,10);
            require(i!=j,"repeated comparison vertex");
            path[depth] = {i,j,a,b};
            tree(in,depth+1);
            path[depth] = {j,i,b,a};
            tree(in,depth+1);
            return;
        }
        ++leaves;
        vector<Int> load(edges.size());
        Int total = 0;
        for (int r=0; r<size; ++r) {
            int code = number(in,-n*depth,(1<<n)-1);
            Int w = number(in,1,10000000000000LL);
            if (code>=0) {
                total += w;
                for (size_t e=0; e<edges.size(); ++e) {
                    auto [i,j] = edges[e];
                    if (((code>>i)^(code>>j))%2==0) load[e] += w;
                }
            } else {
                auto [i,j,a,b] = path[(-1-code)/n];
                int k = (-1-code)%n;
                require(index[i][k] && index[j][k],"invalid common neighbor");
                load[index[i][k]-1] -= a*w;
                load[index[j][k]-1] += b*w;
            }
        }
        require(total>0,"empty cut distribution");
        for (Int cost : load) require(3197*cost<=800*total,"excessive load");
    }

    // Each slice is the symmetric matrix multiplying x_k in 20000 P.
    // At most 10^5 rows, weights <=10^18 and |v_i|<=10^10 give an
    // absolute bound 6*10^29 on every cyclic sum, well within 128 bits.
    void cubic(istream& in, const string& key) const {
        string token;
        require(bool(in>>token) && token==key,"missing or mismatched cubic proof");
        Int base[N]{}, matrix[N][N][N]{};
        for (int rows=0;; ++rows) {
            require(bool(in>>token),"unfinished cubic proof");
            if (token==".") break;
            require(rows<100000,"too many cubic rows");
            int k = number(in,0,n-1);
            if (token=="Q") {
                Int v[N];
                for (int i=0; i<n; ++i)
                    v[i] = number(in,-10000000000LL,10000000000LL);
                for (int i=0; i<n; ++i) for (int j=0; j<n; ++j)
                    matrix[k][i][j] += 20000*v[i]*v[j];
            } else {
                require(token=="C" || token=="D","unknown cubic row");
                bool cut = token=="C";
                int mask = cut ? number(in,0,(1<<n)-1) : 0;
                Int w = number(in,1,1000000000000000000LL);
                base[k] += (cut ? -800 : 3197)*w;
                for (auto [i,j] : edges) {
                    if (((mask>>i)^(mask>>j))%2) continue;
                    Int change = (cut ? 10000 : -10000)*w;
                    matrix[k][i][j] += change;
                    matrix[k][j][i] += change;
                }
            }
        }
        for (int k=0; k<n; ++k) for (int i=0; i<=k; ++i) for (int j=0; j<=i; ++j) {
            Int sum = base[k]+base[i]+base[j]
                + matrix[k][i][j]+matrix[i][j][k]+matrix[j][k][i];
            require(sum<0,"nonnegative cubic coefficient");
        }
    }
};

void end_of_file(istream& file) {
    file >> ws;
    require(file.eof() && !file.bad(),"trailing data or input error");
}

void check(int last, istream& targets, istream& trees, istream& cubics) {
    require(last==18 || last==19,"expected final order 18 or 19");
    for (int n=5; n<=last; ++n) {
        string previous;
        int simple = 0, split = 0, cubic = 0;
        long long leaves = 0;
        for (int row=0; row<counts[n]; ++row) {
            string key;
            require(bool(targets>>key) && int(key.size())==n*(n-1)/2 &&
                    key.find_first_not_of("01")==string::npos && previous<key,
                    "missing, duplicated or unordered target");
            previous = key;
            Target graph(n,key);
            if (n<=17) continue;  // checked separately by check_cut_covers.py
            try {
                string line, label;
                require(bool(getline(trees,line)),"missing tree");
                istringstream in(line);
                require(bool(in>>label) && label==key,"mismatched tree");
                in >> ws;
                if (in.peek()=='X') {
                    in.get();
                    graph.cubic(cubics,key);
                    ++cubic;
                } else {
                    graph.tree(in);
                    leaves += graph.leaves;
                    if (graph.leaves==1) ++simple;
                    else ++split;
                }
                end_of_file(in);
            } catch (const exception& e) {
                throw runtime_error(key+" "+e.what());
            }
        }
        if (n>=18)
            cout << n << " vertices: " << simple << " single covers, " << split
                 << " trees, " << leaves << " leaves in all, " << cubic
                 << " cubic proofs" << endl;
    }
    end_of_file(targets);
    end_of_file(trees);
    end_of_file(cubics);
}
} // namespace

int main(int argc, char** argv) try {
    if (argc!=5) {
        std::cerr << "usage: check-targets last targets trees cubics\n";
        return 2;
    }
    std::ifstream targets(argv[2]), trees(argv[3]), cubics(argv[4]);
    require(targets && trees && cubics,"missing input file");
    check(std::stoi(argv[1]),targets,trees,cubics);
} catch (const std::exception& err) {
    std::cerr << err.what() << '\n';
    return 1;
}
