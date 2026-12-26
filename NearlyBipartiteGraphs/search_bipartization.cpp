// Enumerate edge-maximal graphs of odd girth at least g, up to isomorphism.
// Compile with c++ -std=c++17 -O3 search_bipartization.cpp -o search
// Run ./search g last [file of twin-free supports [blow-up order]]
// or ./search --support g blow-up-order upper-triangle-string.
// ./search --targets last prints the nonbipartite twin-free targets
// for g=5, one upper triangle per line, with no MaxCut computation.
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>

using namespace std;
using Mask = uint64_t;
using Graph = vector<Mask>;
using Edge = pair<int,int>;

Mask bit(int i) { return Mask(1) << i; }
int first(Mask s) { return __builtin_ctzll(s); }
int size_of(Mask s) { return __builtin_popcountll(s); }
void flip(Graph& graph, int i, int j) {
    graph[i] ^= bit(j);
    graph[j] ^= bit(i);
}

Mask neighbors(const Graph& graph, Mask vertices) {
    Mask result = 0;
    for (; vertices; vertices &= vertices-1) result |= graph[first(vertices)];
    return result;
}

// A missing edge can be added exactly when its ends have no even walk
// of length at most g-3 between them. Pad shorter walks by backtracking.
bool maximal(const Graph& graph, int g) {
    Mask all = bit(graph.size())-1;
    for (int i = 0; i < int(graph.size()); ++i) {
        Mask reached = bit(i);
        for (int k = 0; k < g-3; ++k) reached = neighbors(graph, reached);
        if (reached & graph[i]) throw logic_error("short odd walk");
        if ((reached | graph[i] | bit(i)) != all) return false;
    }
    return true;
}

// Canonical adjacency string by equitable refinement and individualization.
// Equal open neighborhoods are interchangeable throughout this procedure.
string canonical(const Graph& graph, vector<Mask> cells) {
    for (;;) {
        vector<Mask> next;
        for (Mask cell : cells) {
            if (size_of(cell) == 1) {
                next.push_back(cell);
                continue;
            }
            map<string,Mask> parts;
            for (Mask m = cell; m; m &= m-1) {
                int v = first(m);
                string counts;
                for (Mask c : cells)
                    counts.push_back(char(size_of(c & graph[v])));
                parts[counts] |= bit(v);
            }
            for (const auto& part : parts) next.push_back(part.second);
        }
        if (next.size() == cells.size()) break;
        cells.swap(next);
    }
    vector<int> order;
    for (int i = 0; i < int(cells.size()); ++i) {
        Mask cell = cells[i];
        set<Mask> seen;
        for (Mask m = cell; m; m &= m-1) seen.insert(graph[first(m)]);
        if (seen.size() > 1) {
            string best;
            seen.clear();
            for (Mask m = cell; m; m &= m-1) {
                int v = first(m);
                if (!seen.insert(graph[v]).second) continue;
                auto split = cells;
                split[i] ^= bit(v);
                split.insert(split.begin()+i, bit(v));
                string key = canonical(graph, split);
                if (best.empty() || key < best) best = key;
            }
            return best;
        }
        for (Mask m = cell; m; m &= m-1) order.push_back(first(m));
    }
    string result;
    for (int j = 1; j < int(order.size()); ++j)
        for (int i = 0; i < j; ++i)
            result.push_back((graph[order[i]] & bit(order[j])) ? '1' : '0');
    return result;
}

struct Support {
    Graph graph;
    vector<int> weight;
};

Support compress(const Graph& graph) {
    Support out;
    map<Mask,int> ids;
    vector<int> id;
    for (Mask row : graph) {
        int next = ids.size();
        auto [it, added] = ids.emplace(row, next);
        if (added) out.weight.push_back(0);
        id.push_back(it->second);
        ++out.weight[it->second];
    }
    out.graph.resize(ids.size());
    for (int i = 0; i < int(graph.size()); ++i)
        for (Mask e = graph[i]; e; e &= e-1)
            out.graph[id[i]] |= bit(id[first(e)]);
    return out;
}

// Branch on the vertex with the largest already colored neighborhood.
// The cheaper color at each uncolored vertex gives a lower bound, ignoring
// edges between uncolored vertices. A twin class can use just one color.
int bipartization(const Support& support) {
    const auto& graph = support.graph;
    const auto& weight = support.weight;
    int best = 100000000;
    auto visit = [&](auto& self, Mask left, Mask red, Mask blue, int cost) -> void {
        if (!left) {
            best = min(best, cost);
            return;
        }
        int score = -1, chosen = -1, add[2] = {}, bound = cost;
        for (Mask m = left; m; m &= m-1) {
            int u = first(m), penalty[2] = {};
            for (Mask t = graph[u] & (red | blue); t; t &= t-1)
                penalty[(blue & bit(first(t))) != 0] += weight[u]*weight[first(t)];
            bound += min(penalty[0],penalty[1]);
            if (bound >= best) return;
            int s = 64*(penalty[0]+penalty[1]) + size_of(graph[u]);
            if (s > score) {
                score = s;
                chosen = u;
                add[0] = penalty[0];
                add[1] = penalty[1];
            }
        }
        for (int i = 0; i < (red || blue ? 2 : 1); ++i) {
            int c = (add[1] < add[0]) ^ i;
            Mask v = bit(chosen);
            self(self, left ^ v, c ? red : red|v, c ? blue|v : blue, cost+add[c]);
        }
    };
    visit(visit, bit(graph.size())-1, 0, 0, 0);
    return best;
}

// A new vertex with prescribed neighborhood S creates a short odd cycle
// precisely when an odd walk of length <= g-4 connects two vertices of S.
vector<Edge> conflict(const Graph& graph, int g, Mask s) {
    Mask layer[64];
    layer[0] = s;
    for (int i = 1; i <= g-4; ++i) {
        layer[i] = neighbors(graph, layer[i-1]);
        if ((i&1) && (layer[i] & s)) {
            vector<Edge> path;
            int v = first(layer[i] & s);
            for (int j = i-1; j >= 0; --j) {
                int u = first(graph[v] & layer[j]);
                path.emplace_back(u,v);
                v = u;
            }
            return path;
        }
    }
    return {};
}

using Level = map<string,Graph>;

void extend(Graph& graph, int g, Mask s, int degree, Graph& locked, Level& next) {
    // Further deletions cannot create the required odd walk to a nonneighbor.
    Mask reach = s;
    for (int k = 0; k < g-4; ++k) reach = neighbors(graph,reach);
    if ((s|reach) != bit(graph.size())-1) return;
    auto path = conflict(graph,g,s);
    if (path.empty()) {
        int n = graph.size();
        graph.push_back(s);
        for (Mask m = s; m; m &= m-1) graph[first(m)] |= bit(n);
        if (maximal(graph,g))
            next.emplace(canonical(graph,{bit(n+1)-1}),graph);
        for (Mask m = s; m; m &= m-1) graph[first(m)] ^= bit(n);
        graph.pop_back();
        return;
    }
    // Partition completions by the first missing edge of this path.
    vector<Edge> changed;
    for (auto [u,v] : path) {
        if (locked[u] & bit(v)) continue;
        if (size_of(graph[u])+int(bool(s & bit(u))) > degree &&
            size_of(graph[v])+int(bool(s & bit(v))) > degree) {
            flip(graph,u,v);
            extend(graph,g,s,degree,locked,next);
            flip(graph,u,v);
        }
        flip(locked,u,v);
        changed.emplace_back(u,v);
    }
    for (auto [u,v] : changed) flip(locked,u,v);
}

// Delete a minimum-degree vertex in the desired child, then saturate the
// parent. To recover the child, enumerate its old neighbors and remove a
// minimal set of edges hitting all conflicts. Extra deletions would violate
// maximality. For a nonbipartite child the minimum degree is at most 2n/g
// by counting neighbors on a shortest odd cycle; complete bipartite children
// are inserted separately. A leaf has the same open neighborhood as every
// other neighbor of its parent by maximality, so it forces a star.
Level grow(const Level& prev, int n, int g) {
    Level next;
    for (int k = 1; k <= n/2; ++k) {
        Graph graph(n);
        for (int i = 0; i < k; ++i)
            for (int j = k; j < n; ++j) flip(graph,i,j);
        next.emplace(canonical(graph,{bit(n)-1}),graph);
    }
    // If removing the new vertex leaves a bipartite graph, map it to
    // the path 1,...,g-1 by distance from its neighbors on the first side,
    // capped at g-2 or g-1 by parity. Neighbors on opposite sides are at
    // distance >= g-2. Maximality then forces a complete C_g blow-up,
    // generated separately by duplicating vertices (or starting C_g).
    if (n == g) {
        Graph cycle(n);
        for (int i = 0; i < n; ++i) flip(cycle,i,(i+1)%n);
        next.emplace(canonical(cycle,{bit(n)-1}),cycle);
    }
    if (n <= g) return next;
    for (const auto& entry : prev) {
        Graph graph = entry.second, locked(n-1);
        if (compress(graph).graph.size() == 2) continue;
        set<Mask> rows(graph.begin(),graph.end());
        for (Mask row : rows) {
            Graph dup = graph;
            dup.push_back(row);
            for (Mask m = row; m; m &= m-1) dup[first(m)] |= bit(n-1);
            next.emplace(canonical(dup,{bit(n)-1}),dup);
        }
        for (int d = 2; d <= 2*n/g; ++d) {
            Mask forced = 0;
            bool possible = true;
            for (int i = 0; i < n-1; ++i) {
                int deg = size_of(graph[i]);
                if (deg < d-1) possible = false;
                if (deg < d) forced |= bit(i);
            }
            if (!possible || size_of(forced) > d) continue;
            auto choose = [&](auto& self, Mask s, int i, int remaining) -> void {
                if (remaining == 0) {
                    if (!rows.count(s)) extend(graph,g,s,d,locked,next);
                    return;
                }
                set<Mask> seen;
                for (; i <= n-1-remaining; ++i)
                    if (!(forced & bit(i)) && seen.insert(graph[i]).second)
                        self(self, s|bit(i), i+1, remaining-1);
            };
            choose(choose,forced,0,d-size_of(forced));
        }
    }
    return next;
}

// For one fixed order, visit every positive integral weight vector on a
// support. A short list of cheap cuts quickly discards most vectors. Any
// possible improvement is always checked by the full exact solver.
struct WeightedSearch {
    int total, g, best = -1;
    uint64_t count = 0;
    vector<int> witness;
    explicit WeightedSearch(int n, int girth) : total(n), g(girth) {}

    void scan(const Graph& graph) {
        int n = graph.size();
        if (!total || n > total || n < g) return;
        if (n > 24) throw invalid_argument("weighted support too large");
        vector<Edge> edges;
        for (int i = 0; i < n; ++i)
            for (Mask m = graph[i] & (bit(i)-1); m; m &= m-1)
                edges.emplace_back(i,first(m));
        vector<vector<Edge>> cuts;
        int cutoff = int(edges.size());
        for (Mask colors = 0; colors < bit(n-1); ++colors) {
            vector<Edge> cut;
            for (auto [u,v] : edges) {
                if (((colors>>u) ^ (colors>>v)) & 1) continue;
                cut.emplace_back(u,v);
                if (int(cut.size()) > cutoff) break;
            }
            if (int(cut.size()) <= cutoff) {
                cutoff = min(cutoff, int(cut.size())+1);
                cuts.push_back(std::move(cut));
            }
        }
        sort(cuts.begin(),cuts.end(),[](const auto& a, const auto& b) {
            return a.size() < b.size();
        });
        if (cuts.size() > 128) cuts.resize(128);
        Support s{graph,vector<int>(n,1)};
        auto visit = [&](auto& self, int i, int left) -> void {
            if (i < n-1) {
                for (int x=1; x<=left-(n-i-1); ++x) {
                    s.weight[i] = x;
                    self(self,i+1,left-x);
                }
                return;
            }
            s.weight[i] = left;
            if (count == numeric_limits<uint64_t>::max()) throw overflow_error("vector count");
            ++count;
            for (const auto& cut : cuts) {
                int cost = 0;
                for (auto [u,v] : cut) cost += s.weight[u]*s.weight[v];
                if (cost <= best) return;
            }
            int beta = bipartization(s);
            if (beta > best) {
                best = beta;
                witness = s.weight;
            }
        };
        visit(visit,0,total);
    }
};

Graph decode(const string& key) {
    int n = 1;
    while (n <= 62 && size_t(n*(n-1)/2) < key.size()) ++n;
    if (n > 62 || size_t(n*(n-1)/2) != key.size() || key.find_first_not_of("01") != string::npos)
        throw invalid_argument("bad upper triangle");
    Graph graph(n);
    for (int j=1; j<n; ++j)
        for (int i=0; i<j; ++i)
            if (key[j*(j-1)/2+i]=='1') flip(graph,i,j);
    return graph;
}

// Delete a minimum-degree vertex v of a twin-free maximal triangle-free
// graph. Complete the parent: only edges inside N(v) can be added. Each
// twin class of the completed parent has at most one vertex on each side
// of N(v). Hence we can start from its twin-free quotient h. Duplicate D
// and keep the original copies in N(v), together with the singletons T.
struct TargetExtensions {
    const Graph& h;
    int m, n, copies;
    Mask full;
    unordered_set<string>& output;

    TargetExtensions(const Graph& parent, int order, unordered_set<string>& dest)
        : h(parent), m(parent.size()), n(order), copies(n-1-m),
          full(bit(m)-1), output(dest) {}

    void insert(Mask D, Mask T, int d) {
        Mask S = D | T, covered = 0, outside = full ^ T;
        // Index the vertices outside S by their classes in h. For a
        // doubleton this index refers to its second copy.
        for (Mask a=S; a; a &= a-1) {
            int i = first(a);
            Mask row = h[i] & outside;
            if (size_of(row)+1 < d) return;
            for (Mask b=a&(a-1); b; b &= b-1)
                if ((h[first(b)] & outside) == row) return;
            covered |= h[i];
        }
        // A nonneighbor of v needs a common neighbor with v. A missing
        // edge across S needs a common neighbor outside S.
        if (outside & ~covered) return;
        for (Mask a=S; a; a &= a-1) {
            int i = first(a);
            Mask reached = h[i] | bit(i) | neighbors(h,h[i]&outside);
            if (outside & ~reached) return;
        }
        // Only a singleton parent can give a twin of v: an outside
        // neighbor of a doubled class sees both copies.
        if (!D)
            for (Mask a=outside; a; a &= a-1)
                if (h[first(a)] == S) return;

        Graph child = h;
        for (Mask a=D; a; a &= a-1) {
            int i = first(a), j = child.size();
            child.push_back(child[i]);
            for (Mask b=child[j]; b; b &= b-1) child[first(b)] |= bit(j);
        }
        for (Mask a=S; a; a &= a-1) {
            int i = first(a);
            child[i] = (child[i] & ~S) | bit(n-1);
        }
        child.push_back(S);
        if (!maximal(child,5) || int(compress(child).graph.size()) != n)
            throw logic_error("invalid twin-free extension");
        output.insert(canonical(child,{bit(n)-1}));
    }

    void singletons(Mask D, Mask T, Mask available, int left, int d) {
        if (!left) {
            insert(D,T,d);
            return;
        }
        for (; size_of(available)>=left; available &= available-1) {
            int i = first(available);
            if (size_of(h[i]&~T)+1 >= d)
                singletons(D,T|bit(i),available&(available-1),left-1,d);
        }
    }

    void choose_degree(Mask D) {
        // A selected vertex has degree at most deg_h(i)+1. An outside
        // vertex has degree deg_h(i)+|N_h(i) intersect D|. A doubleton
        // must meet both bounds, a singleton at least one.
        int high = 2*n/5;
        for (int i=0; i<m; ++i) {
            int extra = size_of(h[i]&D);
            int bound = D&bit(i) ? min(1,extra) : max(1,extra);
            high = min(high,size_of(h[i])+bound);
        }
        for (int d=max(2,copies); d<=high; ++d) {
            Mask forced = 0;
            for (int i=0; i<m; ++i)
                if (size_of(h[i])+size_of(h[i]&D) < d) forced |= bit(i);
            int left = d-copies-size_of(forced);
            if (left<0 || (forced&D)) continue;
            Mask a = D|forced;
            while (a && size_of(h[first(a)]&~forced)+1 >= d) a &= a-1;
            if (!a) singletons(D,forced,full&~(D|forced),left,d);
        }
    }

    void doubletons(Mask D, Mask available, int left) {
        if (!left) {
            choose_degree(D);
            return;
        }
        for (; size_of(available)>=left; available &= available-1)
            doubletons(D|bit(first(available)),available&(available-1),left-1);
    }
};

void enumerate_targets(int last) {
    if (last<5 || last>19) throw invalid_argument("expected order 5 through 19");
    vector<vector<string>> levels(last+1);
    levels[5].push_back("0011011100");
    for (int n=5; n<=last; ++n) {
        unordered_set<string> next;
        for (int m=max(5,n-1-2*n/5); m<n; ++m) {
            for (const string& key : levels[m]) {
                Graph parent = decode(key);
                TargetExtensions ext(parent,n,next);
                ext.doubletons(0,ext.full,ext.copies);
            }
        }
        auto& level = levels[n];
        level.reserve(next.size());
        while (!next.empty())
            level.push_back(std::move(next.extract(next.begin()).value()));
        sort(level.begin(),level.end());
        for (const string& key : level) cout << key << '\n';
        if (!cout.flush()) throw runtime_error("write failed");
        cerr << n << " vertices: " << level.size() << " targets\n";
    }
}

bool report(const WeightedSearch& weights, const string& key) {
    if (!weights.count) return false;
    int g = weights.g, total = weights.total;
    cout << "weights " << g << " " << weights.witness.size() << " " << total << " "
         << weights.count << " " << weights.best << " " << key;
    for (int x : weights.witness) cout << " " << x;
    cout << endl;
    return 1LL*weights.best*g*g > total*total;
}

int main(int argc, char** argv) try {
    if (argc == 3 && string(argv[1]) == "--targets") {
        enumerate_targets(stoi(argv[2]));
        return 0;
    }
    if (argc == 5 && string(argv[1]) == "--support") {
        int g = stoi(argv[2]), total = stoi(argv[3]);
        auto graph = decode(argv[4]);
        if (g < 5 || g%2 == 0 || int(graph.size()) < g ||
            total < int(graph.size()) || total > 1000) return 2;
        for (int i = 0; i < int(graph.size()); ++i)
            if (!conflict(graph,g,graph[i]).empty())
                throw invalid_argument("short odd cycle");
        WeightedSearch weights(total,g);
        weights.scan(graph);
        if (report(weights,argv[4])) {
            cout << "COUNTEREXAMPLE" << endl;
            return 1;
        }
        return 0;
    }
    if (argc < 3 || argc > 5) return 2;
    int g = stoi(argv[1]), last = stoi(argv[2]);
    if (g < 5 || g%2 == 0 || last < g || last > 62) return 2;
    ofstream output;
    if (argc >= 4) {
        output.open(argv[3]);
        if (!output) return 2;
    }
    int total = argc == 5 ? stoi(argv[4]) : 0;
    if (total < 0 || total > 1000 || (total && last > 24)) return 2;
    Level level = {{"",Graph(1)}};
    cout << "g n maximal twin_free max_beta max_twin_free_beta\n";
    for (int n=2; n<=last; ++n) {
        level = grow(level,n,g);
        WeightedSearch weights(total,g);
        string record;
        int best = 0, unique_best = 0, count = 0;
        for (const auto& [key,graph] : level) {
            auto support = compress(graph);
            int beta = bipartization(support);
            best = max(best,beta);
            if (beta*g*g > n*n) {
                cout << "COUNTEREXAMPLE " << g << " " << n << " " << beta << " " << key << endl;
                return 1;
            }
            if (int(support.graph.size()) == n) {
                ++count;
                int previous = weights.best;
                if (total) weights.scan(decode(key));
                if (weights.best > previous) record = key;
                unique_best = max(unique_best,beta);
                if (argc >= 4) output << n << ' ' << beta << ' ' << key << '\n';
            }
        }
        if (report(weights,record)) {
            cout << "COUNTEREXAMPLE" << endl;
            return 1;
        }
        if (argc >= 4 && !output.flush()) throw runtime_error("write failed");
        if (n >= g) cout << g << " " << n << " " << level.size() << " "
                         << count << " " << best << " " << unique_best << endl;
    }
} catch (const exception& err) {
    cerr << err.what() << endl;
    return 2;
}
