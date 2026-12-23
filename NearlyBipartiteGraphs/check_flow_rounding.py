"""Exact finite tests of the crossing and metric-ball estimates in Theorem 10.

Replace every edge of a clique by a path of odd length s. Each path
has cover length 1/3. Uniform weights give an optimal cover by packing
the expanded triangles. With unequal weights we only need feasibility.
All graph distances, capacities, and radius comparisons use integer units.
"""

from fractions import Fraction
from itertools import combinations


def require(ok, *info):
    if not ok:
        raise ArithmeticError(info)


def distances(adj, start, metric):
    # Zero length edges may require relaxing a vertex more than once.
    dist = {start: 0}
    queue = [start]
    for v in queue:
        for w, length in adj[v].items():
            candidate = dist[v] + (length if metric else 1)
            if w not in dist or candidate < dist[w]:
                dist[w] = candidate
                queue.append(w)
    return dist


def check_clique(order, s, uneven, weighted, a):
    scale = 3*s
    adj = [{} for _ in range(order)]
    paths = {}
    edges = []
    for i, j in combinations(range(order), 2):
        chain = [i] + list(range(len(adj), len(adj)+s-1)) + [j]
        adj.extend({} for _ in range(s-1))
        paths[i, j] = chain
        paths[j, i] = chain[::-1]
        for k, (v, w) in enumerate(zip(chain, chain[1:])):
            length = 1
            if uneven and k < s-1:
                length = 2*((k+i+j) % 2)
            require(a*length < scale, "radius assumption", a, length, scale)
            adj[v][w] = adj[w][v] = length
            edges.append((v, w, length))
        require(sum(adj[v][w] for v, w in zip(chain, chain[1:])) == s, "length")

    x = [1+(i*i+2*i) % 7 if weighted else 1 for i in range(len(adj))]
    cost = sum(x[v]*x[w]*length for v, w, length in edges)
    metric = [distances(adj, v, True) for v in range(len(adj))]
    mass = max(sum(x[w] for w, dist in row.items() if 2*a*dist <= 3*scale)
               for row in metric)

    # Send a unit along the direct path and one unit through each
    # intermediate vertex, splitting the latter among all continuations.
    routes = [([0, 1], order-2)]
    for i in range(2, order):
        for j in range(2, order):
            routes.append(([0, i, 1] if i == j else [0, i, j, 1], 1))
    layer = distances(adj, 0, False)
    d = layer[1]
    current = {}
    out = [0]*len(adj)
    total = transfers = 0
    for route, units in routes:
        flow = Fraction(units, order-2)
        total += flow
        walk = [0]
        for v, w in zip(route, route[1:]):
            walk.extend(paths[v, w][1:])
        elapsed = 0
        selected = []
        groups = {}
        for v, w in zip(walk, walk[1:]):
            edge = min(v, w), max(v, w)
            current[edge] = current.get(edge, 0)+flow
            require(current[edge] <= x[v]*x[w], "overload", edge)
            if layer[w] == len(selected)+1 and len(selected) < d:
                require(layer[v] == len(selected), "skipped layer")
                selected.append(v)
                out[v] += flow
                groups.setdefault(2*a*elapsed//scale, []).append(v)
            elapsed += adj[v][w]
        require(len(selected) == d, "incomplete path")
        require(len(groups)*scale <= scale+2*a*elapsed, "group count")
        for group in groups.values():
            seen = set()
            for v in group:
                for w in adj[v]:
                    if layer[w] != layer[v]+1:
                        continue
                    require(w not in seen, "duplicate neighbor")
                    require(2*a*metric[group[0]][w] <= 3*scale, "outside ball")
                    seen.add(w)
            transfers += flow*sum(x[w] for w in seen)

    require(sum(out) == d*total, "first crossings")
    middle = sum(Fraction(f*f, y) for f, y in zip(out, x))
    require((d*total)**2 <= sum(x)*middle, "Cauchy")
    require(middle <= transfers, "forward mass")
    require(transfers*scale <= mass*(total*scale+2*a*cost), "packing of groups")
    return len(routes)


def main():
    for g in range(9, 10002, 2):
        s = 2*((g+15)//16)
        d = (g+3)//2-2*s
        require(g <= 8*s and 4*s <= g and 37*s*d >= g*g, "radii", g)
    cases = routes = 0
    for order in (3, 4, 5, 7):
        for s in (5, 9, 15, 23):
            for a in (11, 17, 23):
                for uneven in (False, True):
                    if a*(2 if uneven else 1) >= 3*s:
                        continue
                    for weighted in (False, True):
                        routes += check_clique(order, s, uneven, weighted, a)
                        cases += 1
    print(f"Radii through g=10001, {cases} flow tests, {routes} paths")


if __name__ == "__main__":
    main()
