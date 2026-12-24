"""Exact checks and cut construction for attaching vertices to three classes.

Weights in the graph routines may be integers. The checks use the mass
of the core as the unit when evaluating the theorem.
"""
from fractions import Fraction as Q
from itertools import islice, product

from check_circulants import require
from check_three_colors import bernstein, candidates

C = Q(39, 100)
U = Q(1, 50)
H = Q(1, 10)
# r interval, root probability, lambda, switch, upper bound on core cost.
ROWS = (
    (Q(0), Q(1, 5), Q(23, 50), Q(17, 25), Q(566, 1000), Q(1999, 50000)),
    (Q(1, 5), Q(1, 3), Q(4, 9), Q(69, 100), Q(568, 1000), Q(201, 5000)),
)


def core_cost(y, e, a, lam, g):
    """Evaluate the two terms directly, before taking their mixture."""
    d = y*y
    loss = ((1+e)*max(0, C-(1-e)*y) + (1-e)*max(0, C-(1+e)*y))
    moment = (lam*d*y*(1-e**2) - lam**2/2*(Q(1, 3)-d/2)
              + 4*g*(C*d-(lam/2+g)*(Q(2, 3)-d))-2*U*d*loss)
    root = d/6 + d*d/2*(1+3*e**2) - moment
    return (1-a)*d/6 + a*root


def core_check(a, lam, switch, b, h, cuts):
    """Check the core polynomials on a grid containing the switch point."""
    require(switch in cuts and cuts[0] == 0 and cuts[-1]**2 > Q(2, 3), "degree grid")
    minima = []
    for left, right in zip(cuts, cuts[1:]):
        require(left < right, "intervals")
        g = U if left >= switch else Q(0)
        values = []
        for e in (h, Q(1)):
            rows = []
            for j, intercept in enumerate((0, (1+e)*C, 2*C)):
                p = [b-a*(lam**2/6+4*g*(lam/2+g)*Q(2, 3)), Q(0),
                     e-h-Q(1, 6)+a*(lam**2/4-2*U*intercept+4*g*(C+lam/2+g)),
                     a*(lam+2*U*j)*(1-e**2), -a*(1+3*e**2)/2]
                row = bernstein(p, left, right)
                values.extend(row)
                rows.append(p)
            for k in range(6):
                y = left+(right-left)*k/5
                best = min(sum(v*y**i for i, v in enumerate(p)) for p in rows)
                require(best == b+(e-h)*y*y-core_cost(y, e, a, lam, g),
                        "expansion of the core cost")
        require(len(values) == 30 and min(values) > 0, "Bernstein coefficient")
        minima.append(int(10**6*min(values)))
    return minima


def certificate():
    require(Q(817, 1000)**2 > Q(2, 3), "degree coverage")
    for lo, hi, a, lam, switch, b in ROWS:
        require(0 < a < 1, "mixture")
        cuts = [Q(0), Q(35, 100), Q(42, 100), Q(48, 100), switch, Q(817, 1000)]
        minima = core_check(a, lam, switch, b, H, cuts)
        eta = Q(2, 3)-a/6
        gamma = a/2-(1-a)*hi/(2*a)
        require(0 < eta <= Q(3, 5) and gamma >= eta*Q(3, 128), "attachment error")
        quadratic = (1+2*a)**2/(144*a)
        require(quadratic >= Q(1, 25), "convexity")
        margins = [(1+r)**2/25-b-a*r/6-quadratic*r*r for r in (lo, hi)]
        require(min(margins) >= Q(1, 50000), "interval endpoints")
        print(f"A = {a}: 150 coefficients, minima in millionths {minima}, "
              f"endpoint margins {margins[0]} and {margins[1]}")
    for r in (Q(1, 5), Q(6)):
        require(r/3 >= Q(797, 20000)*(1+r)**2, "completion interval")


def choices(colors, x, adj, labels):
    """Return the three class cuts and the better alignment of the two local cuts.

    Vertices 0 through len(colors)-1 form the properly colored core.
    Each subsequent vertex has a preferred core class in labels.
    Colors and labels are in {0,1,2}. A cut is its set of red vertices.
    """
    n = len(colors)
    core = set(range(n))
    outside = set(range(n, len(x)))
    for i in range(3):
        yield ({v for v in core if colors[v] == i}
               | {v for v in outside if labels[v-n] != i})
    inside = [adj[v] & core for v in range(n)]
    rooted = islice(candidates(colors, x[:n], inside), 3, None)
    red = min(rooted, key=lambda item: item[0])[1]
    if not outside:
        yield red
        return
    degrees = {v: sum(x[w] for w in adj[v] & outside) for v in outside}
    # The neighborhood with largest degree sum gives the cheapest cut.
    root = max(outside, key=lambda v: sum(x[w]*degrees[w] for w in adj[v] & outside))
    part = adj[root] & outside
    keep = flip = 0
    for v in outside:
        for w in adj[v] & core:
            if (v in part) == (w in red):
                keep += x[v]*x[w]
            else:
                flip += x[v]*x[w]
    yield red | (part if keep <= flip else outside-part)


def test_graph(colors, x, adj):
    n = len(colors)
    t = sum(x[:n])
    r = Q(sum(x[n:]), t)
    require(len(x) == len(adj) and all(w > 0 for w in x), "positive weights")
    require(all(sum(x[v] for v in range(n) if colors[v] == j)*3 == t
                for j in range(3)) and r <= Q(1, 3), "masses")
    require(all(v not in adj[v] and all(v in adj[u] and not adj[v] & adj[u]
                for u in adj[v]) for v in range(len(x))), "triangle-free input")
    labels = []
    gap = other = excess = 0
    degree_sum = 0
    for v, neighbors in enumerate(adj):
        p = [sum(x[u] for u in neighbors if u < n and colors[u] == j) for j in range(3)]
        if v < n:
            require(p[colors[v]] == 0, "improper coloring")
            degree_sum += x[v]*sum(p)
            excess += x[v]*max(0, 2*max(p)-(1+H)*sum(p))
        else:
            labels.append(p.index(max(p)))
            gap += x[v]*(Q(t, 3)-max(p))
            other += x[v]*(sum(p)-max(p))
    costs = [sum(x[v]*x[w] for v in range(len(x)) for w in adj[v]
                 if v < w and ((v in red) == (w in red)))
             for red in choices(colors, x, adj, labels)]
    # Check the two extension estimates before applying the scalar bounds.
    outside = range(n, len(x))
    edges = [(v, w) for v in outside for w in adj[v] if w > v]
    internal = sum(x[v]*x[w] for v, w in edges)
    same = sum(x[v]*x[w] for v, w in edges if labels[v-n] == labels[w-n])
    require(sum(costs[:3]) == Q(degree_sum, 2)+2*other+internal+2*same,
            "class cuts")
    inside = [{w for w in adj[v] if w < n} for v in range(n)]
    roots = islice(candidates(colors, x[:n], inside), 3, None)
    mean = Q(sum(x[v]*cost for v, (cost, _) in enumerate(roots)), t)
    second = sum(x[v]*sum(x[w] for w in adj[v] if w >= n)**2 for v in outside)
    cross = Q(t*sum(x[n:]), 3)-gap+other
    saving = Q(second, sum(x[n:])) if r else 0
    require(costs[3] <= mean+cross/2+internal-saving, "root cuts")
    for lo, hi, a, _, _, b in ROWS:
        if lo <= r <= hi:
            require((1-a)*Q(degree_sum, 6)+a*mean <= b*t*t+excess, "core cost")
    error = excess + Q(3, 5)*max(0, other-Q(3, 128)*gap)
    require(min(costs) <= Q(sum(x)**2, 25)-Q(t*t, 50000)+error, "attachment bound")
    return costs, error


def extensions():
    # Every extension of a fixed six-cycle by two labeled vertices.
    base = [{(v+1) % 6, (v-1) % 6} for v in range(6)]
    sets = []
    for mask in range(64):
        s = {i for i in range(6) if mask >> i & 1}
        if all(not (s & base[i]) for i in s):
            sets.append(s)
    for u, v, edge in product(sets, sets, (False, True)):
        if edge and u & v:
            continue
        adj = [s.copy() for s in base] + [u.copy(), v.copy()]
        for i in range(6):
            adj[i].update(j for j in (6, 7) if i in adj[j])
        if edge:
            adj[6].add(7)
            adj[7].add(6)
        yield adj


def small():
    base = [{(v+1) % 6, (v-1) % 6} for v in range(6)]
    test_graph([0, 1, 2]*2, [Q(1, 6)]*6, base)
    count = exact = 0
    for adj in extensions():
        for pair in ((1, 5), (4, 6)):
            _, error = test_graph([0, 1, 2]*2, [5]*6+list(pair), adj)
            exact += int(error == 0)
        count += 1
    require((count, exact) == (523, 358), "extension counts")
    print(f"C6: {count} extensions, two weight vectors, {exact} zero-error tests")


def example():
    """Use the second Mycielski extension of C5 on the outside."""
    m = 5
    edges = {(i, (i+1) % m) for i in range(m)}
    for _ in range(2):
        edges = (edges | {(i+m, j) for i, j in edges} | {(i, j+m) for i, j in edges}
                 | {(i+m, 2*m) for i in range(m)})
        m = 2*m+1
    require((m, len(edges)) == (23, 71), "Mycielski graph")
    colors = [i//(5*m) for i in range(15*m)]
    adj = [set() for _ in range(20*m)]

    def join(i, j):
        adj[i].add(j)
        adj[j].add(i)

    for i in range(15*m):
        for j in range(i):
            if colors[i] != colors[j] and (i//m-j//m) % 5 in (1, 4):
                join(i, j)
    for i in range(15*m, 19*m):
        for j in range(5*m):
            join(i, j)
    for i, j in edges:
        join(19*m+i, 19*m+j)
    for i in range(m):
        join(19*m+i, i)
    total = sum(map(len, adj))//2
    require(total == 50*m*m+m+len(edges), "edge count")
    costs, error = test_graph(colors, [1]*(20*m), adj)
    require(error == 0 and costs[:3] == [5361]*3, "example class cuts")
    print(f"Example: {20*m} vertices, {total} edges, costs {costs}, target {16*m*m}")


if __name__ == "__main__":
    certificate()
    small()
    example()
