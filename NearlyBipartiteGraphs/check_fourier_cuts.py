"""Verify six Fourier refinements of Section 5.5 with integer arithmetic.

A header in fourier_cuts.txt contains n, case, mask count, then the slope
and multipliers in units of 1/(2S). The masks (total multiplicity S) and
upper triangle of 2S Q use exactly the format of rooted_cuts.txt.
"""
from collections import Counter
from pathlib import Path

from check_rooted_cuts import S, charges, edges_of, read_matrix, require

D = 2*S
# Unit roots of orders dividing 40 and 11, respectively. The brackets
# below are only guesses until the sign change is checked.
R = 10**18
BRACKETS = {40: 987688340595137726, 11: 841253532831181168}


def cosine_table(order):
    """Enclose Re(w^j) for one unit root w, scaled by R."""
    def polynomial(x):
        # v_j = R^j T_j(x/R), where T_j(cos u) = cos(j u).
        v = [1, x]
        for j in range(2, 11):
            v.append(2*x*v[-1] - R*R*v[-2])
        if order == 40:
            return v[10]
        return R**5 + 2*sum(R**(5-j)*v[j] for j in range(1, 6))

    lo = BRACKETS[order]
    hi = lo+1
    require(0 < lo < hi < R and polynomial(lo)*polynomial(hi) < 0, "root bracket")
    # T_10 = 0 implies w^20 = -1. For order 11 the equation is
    # sum_{j=-5}^5 w^j = 0. In either case w^order = 1.
    table = [(R, R), (lo, hi)]
    for _ in range(2, order//2+1):
        products = [2*x*y for x in (lo, hi) for y in table[-1]]
        lower = min(products)//R - table[-2][1]
        upper = -((-max(products))//R) - table[-2][0]
        table.append((lower, upper))
    return [table[min(j, order-j)] for j in range(order)]


def branches(n):
    """A large second harmonic or an upper bound on each cubic product."""
    if n == 40:
        order, first, second = 40, (1, 19), 10
        t, u = 28, 40
    else:
        order, first, second = 11, (1,), 3
        t, u = 43, 22
    cos = cosine_table(order)

    def large(k, q):
        # s |Z_2k|² - (q/100)² s³
        return [[cos[2*k*i % order][1] - q*q*(R//10000)]*n for i in range(n)]

    def small(k, q):
        # (q/100) s |Z_k|² - Re(Z_k² conjugate(Z_2k)).
        # Round the positive term up, and the subtracted one down.
        return [[(q*cos[k*i % order][1]+99)//100 - cos[k*(i+j) % order][0]
                 for j in range(n)] for i in range(n)]

    # The first harmonics have the same |Z_2k| since 38 = -2 mod 40.
    require(all((2*k) % order in (2, order-2) for k in first), "case coverage")
    low = [small(k, t) for k in first]
    return {"A": [large(1, t)],
            "B": low + [large(second, u)],
            "C": low + [small(second, u)]}


def verify(lines, n, label, corrections):
    order, tag, count, slope, *rest = next(lines).split()
    require((int(order), tag) == (n, label), "wrong block")
    a, weights = int(slope), list(map(int, rest))
    require(len(weights) == len(corrections) and min(weights) >= 0, "multipliers")
    edges = edges_of(n)
    p = charges(lines, n, edges, int(count))
    q = read_matrix(lines, n)
    # d/10^6 bounds twice the completed mass. Each conditional charge
    # saves at least a*theta/1000 per unit of missing edge mass.
    d, theta = {40: (286912, 426), 55: (284226, 590)}[n]
    require(a > 0 and all(1000*p[e] >= a*theta for e in edges), "discount")
    # D R b with b = 1/25 - (a/D) d/(2*10^6).
    constant = D*R//25 - a*d*(R//2000000)
    row = [[constant - R*q[i][j] -
            sum(w*term[i][j] for w, term in zip(weights, corrections))
            for j in range(n)] for i in range(n)]
    for i, j in edges:
        row[i][j] -= R*(p[i, j]-a)
    slack = Counter()
    for r in range(n):
        shift = [(r+i) % n for i in range(n)]
        for i in range(n):
            for j in range(n):
                slack[tuple(sorted((r, shift[i], shift[j])))] += row[i][j]
    require(len(slack) == n*(n+1)*(n+2)//6, "missing monomial")
    least = min(slack.values())
    require(least >= 0, f"negative coefficient at {min(slack, key=slack.get)}")
    print(f"{n} {label}: {count} masks, {len(slack)} coefficients, min >= {least}/{D*R}")


def check_obstruction():
    """The matrix at the end of Section 5.5 fails both sides of the first split."""
    with Path(__file__).with_name("rooted_cuts.txt").open(encoding="ascii") as data:
        require(any(line.split() == ["40", "barrier"] for line in data), "missing H")
        h = read_matrix(data, 40)
    total = sum(map(sum, h))
    require(total > 0 and min(map(min, h)) >= 0, "invalid moment weights")
    cases = branches(40)
    for term, bound in ((cases["A"][0], 15), (cases["B"][0], 7)):
        value = sum(term[i][j]*h[i][j] for i in range(40) for j in range(40))
        require(1000*value < -bound*R*total, "H passes the Fourier test")
    print("40: H fails both alternatives at frequency 1")


if __name__ == "__main__":
    with Path(__file__).with_name("fourier_cuts.txt").open(encoding="ascii") as data:
        for n in (40, 55):
            for case, terms in branches(n).items():
                verify(data, n, case, terms)
        require(not data.read().strip(), "trailing data")
    check_obstruction()
