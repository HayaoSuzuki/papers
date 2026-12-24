"""Exact certificate for the three-color bound.

The theorem uses only the two polynomial checks in certificate().
The small-graph calculation below independently tests the cut and moment
inequalities using integer vertex multiplicities. No optimization library
or floating-point arithmetic is required.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import comb

from check_circulants import require

L = Q(18, 25)
C = Q(17, 40)
U = Q(1, 40)
A = Q(2, 5)
TARGET = Q(199, 5000)
# Lower bound on a color mass, allowed imbalance, coefficient of the total imbalance,
# and the switch point in y = sqrt(degree).
ROWS = ((Q(13, 100), Q(1, 5), Q(1, 30), Q(643, 1000)),
        (Q(1, 3), Q(1, 4), Q(0), Q(563, 1000)))


def coefficients(alpha, h, rho, e, branch, g):
    """Ascending coefficients of 199/5000 + 17/25 d(e-h)_+ - Phi."""
    b = (0, (1+e)*C, 2*C)[branch]
    return [TARGET - A*(L**2/6 + 4*g*(L/2+g)*(1-alpha)),
            Q(0),
            -Q(1, 6) + A*(L**2/4-rho*e-2*U*b+4*g*(C+L/2+g))
            + (1-A)*e/6 + Q(17, 25)*max(0, e-h),
            A*(L+2*U*branch)*(1-e**2),
            -A*(1+3*e**2)/2]


def bernstein(p, a, b):
    """Substitute y = a+(b-a)t and change to the degree-four Bernstein basis."""
    c = [sum(comb(j, i)*p[j]*a**(j-i)*(b-a)**i for j in range(i, 5))
         for i in range(5)]
    return [sum(c[i]*comb(k, i)/comb(4, i) for i in range(k+1)) for k in range(5)]


def direct(y, e, alpha, h, rho, g):
    d = y*y
    r = ((1+e)*max(0, C-(1-e)*y) + (1-e)*max(0, C-(1+e)*y))
    adjustment = 4*g*(C*d-(L/2+g)*(1-alpha-d))
    term = (L*L*(Q(1, 6)-d/4) + d*d/2 - L*d*y
            + d*((3*d/2+L*y)*e**2+rho*e+2*U*r) - adjustment)
    return TARGET + Q(17, 25)*d*max(0, e-h) - (d/6+A*term-(1-A)*d*e/6)


def certificate():
    require((1-Q(61, 100))**2/4 < TARGET and Q(61, 100)*Q(13, 100) < 2*TARGET,
            "degree and class cutoffs")
    require(Q(782, 1000)**2 > Q(61, 100), "coverage")
    require(Q(1, 10)/(6*L**2) <= Q(1, 30), "class error")
    require(Q(17, 25) + A/(12*L**2) <= Q(3, 4), "excess")
    for alpha, h, rho, switch in ROWS:
        cuts = [Q(v, 1000) for v in (0, 300, 360, 400, 430, 480)]
        cuts += [switch, Q(782, 1000)]
        stats = []
        for left, right in zip(cuts, cuts[1:]):
            require(left < right, "empty interval")
            g = U if left >= switch else Q(0)
            values = []
            for e in (Q(0), h, Q(1)):
                rows = [bernstein(coefficients(alpha, h, rho, e, r, g), left, right)
                        for r in range(3)]
                values.extend(v for row in rows for v in row)
                # Compare the Bernstein form against the unexpanded bound.
                for t in (Q(0), Q(1, 5), Q(1, 2), Q(4, 5), Q(1)):
                    basis = [comb(4, i)*t**i*(1-t)**(4-i) for i in range(5)]
                    lower = min(sum(v*w for v, w in zip(row, basis)) for row in rows)
                    require(lower == direct(left+(right-left)*t, e, alpha, h, rho, g),
                            "polynomial expansion")
            require(len(values) == 45 and min(values) > 0, "Bernstein certificate")
            stats.append(int(10**6*min(values)))
        print(f"h = {h}: 315 coefficients, minimum per interval in millionths {stats}")


def candidates(colors, x, adj):
    """Yield (cost, red set) for each of the n+3 cuts, with colors 0, 1, 2.

    Inputs are a proper three-coloring, positive vertex weights, and
    neighbor sets on indices 0,...,n-1. An edge has cost x[i]*x[j].
    For an improper partition first discard edges within its classes.
    """
    vertices = range(len(x))
    for k in range(3+len(x)):
        if k < 3:
            free = k
            red = {i for i in vertices if colors[i] == (k+1) % 3}
        else:
            free = colors[k-3]
            red = set(adj[k-3])
        for i in vertices:
            if colors[i] == free:
                if sum(x[j] if j in red else -x[j] for j in adj[i]) < 0:
                    red.add(i)
        cost = sum(x[i]*x[j] for i in vertices for j in adj[i]
                   if i < j and ((i in red) == (j in red)))
        yield cost, red


def fifteen():
    colors = [i//5 for i in range(15)]
    adj = [{j for j in range(15) if colors[i] != colors[j] and (i-j) % 5 in (1, 4)}
           for i in range(15)]
    require(all(not adj[i] & adj[j] for i in range(15) for j in adj[i]), "triangle")
    costs = [v for v, _ in candidates(colors, [1]*15, adj)]
    require(costs == [10]*3 + [6]*15, "fifteen-vertex cuts")
    print("15 vertices: all three class cuts cost 10, all 15 recolored cuts cost 6")


def test_graph(colors, x, adj):
    """Check the averaged cut before the matrix and scalar estimates."""
    vertices = range(len(x))
    degree = [sum(x[i] for i in neighbors) for neighbors in adj]
    total = sum(x)
    mass = sum(w*d for w, d in zip(x, degree))//2
    costs = [v for v, _ in candidates(colors, x, adj)]
    cost = sum(w*v for w, v in zip(x, costs[3:]))
    gain = correction = 0
    for r in vertices:
        for v in vertices:
            if colors[v] != colors[r]:
                continue
            d = degree[v]
            common = sum(x[j] for j in adj[r] & adj[v])
            gain += x[r]*x[v]*(d-3*common)
            if d:
                correction += Q(2*x[r]*x[v]*common**2, d)
    bound = total*mass-sum(w*d*d for w, d in zip(x, degree))-gain-correction
    require(cost <= bound, "root coloring")
    # Removing a third color and extending costs the smaller neighbor mass.
    discrepancy = excess = equal_excess = 0
    for v in vertices:
        plus = sum(x[j] for j in adj[v] if (colors[j]-colors[v]) % 3 == 1)
        gap = abs(degree[v]-2*plus)
        discrepancy += x[v]*gap
        excess += x[v]*max(0, 5*gap-degree[v])
        equal_excess += x[v]*max(0, 4*gap-degree[v])
    best = min(sum(x[i]*x[j] for i in vertices for j in adj[i]
                   if i < j and not ((mask >> i ^ mask >> j) & 1))
               for mask in range(1 << (len(x)-1)))
    require(2*sum(costs[:3]) == 2*mass-discrepancy, "class cuts")
    require(len(costs) == len(x)+3 and best <= min(costs), "cut cost")
    require(5000*min(costs) <= 199*total**2 + 750*excess, "three-color bound")
    if len({sum(x[i] for i in vertices if colors[i] == k) for k in range(3)}) == 1:
        require(10000*min(costs) <= 398*total**2 + 1875*equal_excess, "equal classes")


def examples():
    colors = (0, 0, 1, 1, 2, 2)
    pairs = [(i, j) for i, j in combinations(range(6), 2) if colors[i] != colors[j]]
    count = 0
    for mask in range(1 << len(pairs)):
        adj = [set() for _ in colors]
        for k, (i, j) in enumerate(pairs):
            if mask >> k & 1:
                adj[i].add(j)
                adj[j].add(i)
        if any(adj[i] & adj[j] for i in range(6) for j in adj[i]):
            continue
        for x in ((1,)*6, (1, 2, 3, 4, 5, 6)):
            test_graph(colors, x, adj)
        count += 1
    require(count == 1699, "subgraph count")
    print(f"{count} triangle-free subgraphs of K(2,2,2), two weight vectors each")


if __name__ == "__main__":
    certificate()
    fifteen()
    examples()
