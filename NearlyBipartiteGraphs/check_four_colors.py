"""Exact checks for the four-color bound. All arithmetic uses rational numbers."""
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial

from check_circulants import require

A = Q(1, 12)
LAMBDA = Q(58, 405)
LIMIT = Q(7999, 200000)
CORNERS = ((0, 0), (Q(1, 5000), 0), (0, Q(1, 500000)))


def bound(p, V, S, sign1=None, sign2=None):
    """Upper bound on the cost. V and S are the class and degree variances."""
    V, S = Q(V), Q(S)
    if p < Q(3, 10):
        return 3*p*(1-p)/16+3*V/8
    a = A
    k = 6*p-1-4*a-2*LAMBDA
    f = 12*p-5
    h = 2+6*a-24*p**2
    b = abs(f) if sign1 is None else f*sign1
    c = abs(h) if sign2 is None else h*sign2
    m = (p*p-V)/(1-p)
    m1 = p+V/p
    gamma = LAMBDA*(2*p*p-m-13*V/4)-(9+110*p-76*p*p/3)/(540**2*p**3)
    basic = (k+2*LAMBDA)*m+2*gamma+(2*a+2*a*a-6*p*p)*m1+2*p**3-a*a
    linear = ((69+261*p*p)/(135*p**3) + b*(2*p+1)/(p*(1-p)) + c*(1+p)/p**2)
    square = f**2/(p**4*k)+5/p**2
    error = linear*(V/72+18*S)+square*S
    gain = 1-2*m1+(basic-error)/(1-a)**2
    return 3*p/8-9*p*p/16-3*p*gain/16


def bernstein(fn, lo, hi, degree=9):
    """Interpolate in Newton form at equally spaced points, then change basis."""
    row = [fn(lo+(hi-lo)*i/degree) for i in range(degree+1)]
    power = [Q(0)]*(degree+1)
    basis = [Q(1)]
    for i in range(degree+1):
        for j, value in enumerate(basis):
            power[j] += value*row[0]/factorial(i)
        row = [b-a for a, b in zip(row, row[1:])]
        basis = [degree*x-i*y for x, y in zip([0]+basis, basis+[0])]
    result = [sum(power[j]*comb(i, j)/comb(degree, j) for j in range(i+1))
              for i in range(degree+1)]
    for i in range(degree+2):
        x = Q(i, degree+1)
        direct = sum(v*comb(degree, j)*x**j*(1-x)**(degree-j)
                     for j, v in enumerate(result))
        require(direct == fn(lo+(hi-lo)*x), "polynomial interpolation")
    return result


def certificate():
    grid = [Q(3, 10), Q(1, 3), Q(17, 50), Q(2, 3)]
    require(6*grid[0]-1-4*A-2*LAMBDA > 0, "positive second moment coefficient")
    require(3*grid[0]*(1-grid[0])/16+Q(3, 40000) < Q(3987, 100000), "sparse range")
    require(Q(3987, 100000)+Q(5, 8)*Q(1, 5000) == LIMIT < Q(1, 25), "final bound")
    total = 0
    for lo, hi in zip(grid, grid[1:]):
        out = []
        for V, S in CORNERS:
            values = []
            for s, t in product((-1, 1), repeat=2):
                def slack(p):
                    k = 6*p-1-4*A-2*LAMBDA
                    target = Q(3987, 100000) + Q(5, 8)*(V+100*S)
                    return (target-bound(p, V, S, s, t))*p**3*(1-p)*k
                values.extend(bernstein(slack, lo, hi))
            require(min(values) > 0, f"Bernstein coefficient {lo}, {hi}, {min(values)}")
            total += len(values)
            out.append(int(min(values)*10**10))
        print(f"[{lo}, {hi}]: minima times 10^10, rounded down {out}")
    require(total == 360, "coefficient count")
    print(f"{total} strictly positive coefficients")


def statistics(colors, x, adj):
    """Inputs are an equal-mass proper four-coloring and rational weights."""
    n = sum(x)
    classes = [[v for v, col in enumerate(colors) if col == j] for j in range(4)]
    require(len(colors) == len(x) == len(adj) and min(x) > 0 and
            all(sum(x[v] for v in group)*4 == n for group in classes), "classes")
    require(all(u in adj[v] and colors[v] != colors[u] and not adj[v] & nb
                for u, nb in enumerate(adj) for v in nb), "triangle-free proper coloring")
    degree = [sum(x[u] for u in nb) for nb in adj]
    p = Q(4*sum(w*d for w, d in zip(x, degree)), 3*n*n)
    V = sum(x[v]*(Q(4*sum(x[u] for u in adj[v] if colors[u] == c), n)-p)**2
            for v in range(len(x)) for c in range(4) if c != colors[v])/(3*n)
    S = sum(w*(Q(4*d, 3*n)-p)**2 for w, d in zip(x, degree))/n
    return classes, degree, p, V, S


def four_cut(colors, x, adj):
    """Return the minimum among the recolored root cuts and a red set."""
    classes, degree, _, _, _ = statistics(colors, x, adj)
    total = Q(sum(w*d for w, d in zip(x, degree)), 2)
    best = None
    for r, nb in enumerate(adj):
        red = nb.copy()
        cost = total-sum(x[u]*degree[u] for u in nb)
        for s in classes[colors[r]]:
            gain = degree[s]-2*sum(x[u] for u in nb & adj[s])
            if gain > 0:
                cost -= x[s]*gain
                red.add(s)
        if best is None or cost < best:
            best, cut = cost, red
    return best, cut


def vega(i):
    """The Vega graph with weights omega_00, as in Luczak, Polcyn and Reiher §4.1."""
    m = 3*i-1
    adj = [set() for _ in range(m+8)]

    def join(u, v):
        adj[u].add(v)
        adj[v].add(u)

    for u in range(m):
        for j in range(i, 2*i):
            join(u, (u+j) % m)
        join(u, m+u//i)
        join(u, m+3+u//i)
    # a,b,c,u,v,w,x,y
    for j in range(3):
        join(m+j, m+6)
        join(m+3+j, m+7)
        for k in range(3):
            if k != j:
                join(m+j, m+3+k)
    join(m+6, m+7)
    weights = [1 if u in (0, 2*i-1) else 3 for u in range(m)]+[3*i-2, 3*i-2, 3*i-3]*2+[1, 1]
    require(sum(weights) == 27*i-19 and
            all(sum(weights[v] for v in nb) == 9*i-6 for nb in adj), "Vega weights")
    return adj, weights


def three_colorable(adj):
    """Exhaustive coloring with the most constrained vertex first."""
    uncolored = set(range(len(adj)))
    color = {}

    def visit():
        if not uncolored:
            return True
        def available(v):
            return {0, 1, 2}-{color[u] for u in adj[v] if u in color}
        v = min(uncolored, key=lambda u: (len(available(u)), -len(adj[u]), u))
        uncolored.remove(v)
        for c in available(v):
            color[v] = c
            if visit():
                return True
            del color[v]
        uncolored.add(v)
        return False

    return visit()


def example():
    base, weights = vega(7)
    m = len(base)
    require(not three_colorable(base), "Vega graph needs four colors")
    require(all(any(v in base[b] for a in base[u] for b in base[a])
                for u in range(m) for v in range(m) if u != v), "length-three walks")
    colors = [i//m for i in range(4*m)]
    x = weights*4
    adj = [{j*m+w for j in range(4) if j != colors[v] for w in base[v % m]}
           for v in range(4*m)]
    _, degree, p, V, S = statistics(colors, x, adj)
    require((sum(x), set(degree), p, V, S) == (680, {171}, Q(57, 170), 0, 0), "product")
    cost, red = four_cut(colors, x, adj)
    direct = sum(x[v]*x[u] for v, nb in enumerate(adj) for u in nb
                 if u < v and ((v in red) == (u in red)))
    require(15042 == cost == direct <= Q(3987, 100000)*680**2, "Vega cut")
    print(f"Vega product: {sum(x)} vertices, degree {degree[0]}, cut cost {cost}")
    # Delete one edge between the first two copies of the two unit-weight apices.
    u, v = m-2, 2*m-1
    adj[u].remove(v)
    adj[v].remove(u)
    _, _, p, V, S = statistics(colors, x, adj)
    require(0 < S and V+100*S == Q(34919, 30067560000) < Q(1, 5000), "perturbation")
    require(four_cut(colors, x, adj)[0] == 15041, "irregular cut")
    print(f"One edge removed: V+100S = {V+100*S}, cost 15041")


def small():
    """Directly average over triples, including repetitions, on K_{2,1,1,1}."""
    colors = [0, 0, 1, 2, 3]
    x = [1, 2, 3, 3, 3]
    n = sum(x)
    edges = [(i, j) for i in range(5) for j in range(i) if colors[i] != colors[j]]
    count = dense = 0
    for mask in range(1 << len(edges)):
        adj = [set() for _ in x]
        for k, (i, j) in enumerate(edges):
            if mask >> k & 1:
                adj[i].add(j)
                adj[j].add(i)
        if any(adj[i] & adj[j] for i in range(5) for j in adj[i]):
            continue
        classes, degree, p, V, S = statistics(colors, x, adj)
        count += 1
        mean = 0
        for r in range(5):
            red = adj[r].copy()
            for v in classes[colors[r]]:
                if 2*sum(x[u] for u in adj[v] & red) < degree[v]:
                    red.add(v)
            mean += x[r]*sum(x[i]*x[j] for i, j in edges
                             if j in adj[i] and (i in red) == (j in red))
        require(Q(mean, n**3) <= bound(p, V, S), "mean cost")
        if p < Q(3, 10):
            continue
        dense += 1
        cube = second = norm = proj = wn = 0
        for group in classes:
            out = [v for v in range(5) if v not in group]
            for r, s in product(group, repeat=2):
                wt = Q(x[r]*x[s], 36)
                common = Q(sum(x[u] for u in adj[r] & adj[s]), 9)
                kernel = common-p*Q(degree[r]+degree[s], 9)+p*p
                cube += wt*kernel**3
                second += wt*(common/p)**2
            for u, v, w in product(out, repeat=3):
                wt = Q(x[u]*x[v]*x[w], 4*9**3)
                e = int(v in adj[u])+int(w in adj[v])+int(u in adj[w])
                test = (3, -8, 10)[e]
                tensor = sum(Q(x[r], 3)*((u in adj[r])-p)*((v in adj[r])-p)
                             *((w in adj[r])-p) for r in group)
                norm += wt*tensor**2
                proj += wt*tensor*test
                wn += wt*test**2
        require(cube == norm, "Gram cube")
        require(second >= (p*p-V)/(1-p), "second moment")
        require(wn <= 9+110*p-76*p*p/3, "test norm")
        require(proj >= Q(116, 3)*p**3*(2*p*p-second-13*V/4)
                -(69+261*p*p)*(V/72+18*S), "path estimate")
    require((count, dense) == (247, 176), "enumeration counts")
    print(f"K(2,1,1,1): {count} triangle-free subgraphs, {dense} triple checks")


if __name__ == "__main__":
    certificate()
    small()
    example()
