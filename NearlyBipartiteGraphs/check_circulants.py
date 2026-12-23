"""Check pentagon packings, colorings, and quadratic forms with integer arithmetic.

Use the companion check_circulant_cuts.cpp for the cut lower bounds.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product


S40 = (1, 3, 8, 12, 18)
S55 = (1, 3, 5, 13, 15, 22, 24)
CUT40 = (0x55554AAAAB, 0xCE338CE315)
CUT55 = (0x55555555555555, 0x55AA552A55AB55)


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def counts(n, steps, mask):
    def color(i):
        return (mask >> (i % n)) & 1
    return tuple(sum(color(i) == color(i+d) for i in range(n)) for d in steps)


def triangle_free(n, steps):
    require(len(set(steps)) == len(steps) and 0 < min(steps) <= max(steps) < n/2,
            "invalid step list")
    moves = set(steps) | {n-d for d in steps}
    require(all((i+j) % n not in moves for i, j in product(moves, repeat=2)),
            "triangle")


def packing(n, steps, stride, rows, capacity):
    """A row adds every translate by a multiple of stride of the given walk."""
    def edge(i, j):
        return tuple(sorted((i % n, j % n)))

    load = Counter()
    for increments, amount in rows:
        require(amount > 0 and len(increments) == 5, "invalid packing row")
        for root in range(0, n, stride):
            path = [root]
            for d in increments:
                load[edge(path[-1], path[-1]+d)] += amount
                path.append((path[-1]+d) % n)
            require(path[-1] == root and len(set(path[:-1])) == 5, "not a pentagon")
    target = Counter({edge(i, i+d): capacity(i, (i+d) % n)
                      for i in range(n) for d in steps})
    require(load == target, "packing does not saturate exactly the given edges")


def alternating():
    # Three columns of capacities, in the order even-even, odd-odd, mixed.
    # For a >= b they occur with coefficients b², (a-b)², b(a-b).
    packing(40, S40, 1, [((1, -3, 8, 12, -18), 1)], lambda i, j: 1)
    packing(40, S40, 2, [
        ((-18, -18, -8, -8, 12), Q(2, 5)),
        ((-12, -12, -12, -12, 8), Q(3, 20)),
        ((-18, -18, -18, -18, -8), Q(1, 20)),
    ], lambda i, j: int(i % 2 == 0 and j % 2 == 0))
    packing(40, S40, 2, [
        ((-12, -12, -12, -1, -3), Q(1, 2)),
        ((-18, -18, -8, 1, 3), 1),
        ((-12, -1, -3, 8, 8), Q(1, 2)),
    ], lambda i, j: 2-i%2-j%2)

    for mask, expected in zip(CUT40, [(22, 8, 22), (12, 30, 12)]):
        cost = [0, 0, 0]
        for i, d in product(range(40), S40):
            j = (i+d) % 40
            if (mask >> i) & 1 == (mask >> j) & 1:
                cost[i%2+j%2] += 1
        require(tuple(cost) == expected, "alternating cost")
    require(12*(11**2+7**2) + 30*11*7 == 4350, "integer example")
    print("40: alternating packings and both cut polynomials verified")


def periodic(n, steps, masks):
    q = n//5
    # Average over these masks and all n translates. For weights of period
    # q an offset d contributes (sum of its counts)/(q*len(masks)) times
    # sum_r w_r*w_{r+d}. Collect both directions in the same coefficient.
    hits = Counter()
    for mask in masks:
        for d, c in zip(steps, counts(n, steps, mask)):
            for r in range(q):
                hits[tuple(sorted((r, (r+d) % q)))] += c
    for r in range(q):
        for s in range(r, q):
            require(hits[r, s] <= q*len(masks)*(1 if r == s else 2), "periodic bound")
    print(f"{n}: periodic bound for all {q} weights")


def check_psd(a):
    """Symmetric elimination without fractions, also allowing a zero pivot."""
    prev = 1
    n = len(a)
    for k in range(n):
        pivot = a[k][k]
        require(pivot >= 0, "negative pivot")
        if not pivot:
            require(not any(a[k][k:]), "nonzero entry at zero diagonal")
            continue
        for i in range(k+1, n):
            for j in range(i, n):
                x, r = divmod(pivot*a[i][j]-a[i][k]*a[k][j], prev)
                require(not r, "inexact division")
                a[i][j] = a[j][i] = x
        prev = pivot


def variance(n, steps, masks, bound, expected):
    # The expected counts are h_d/5. Check sum h_d sum_i z_i z_{i+d}
    # <= bound sum z_i² on sum z_i = 0, in the basis e_i - e_{n-1}.
    x, y = [counts(n, steps, m) for m in masks]
    h = [2*u+3*v for u, v in zip(x, y)]
    a = [[0]*n for _ in range(n)]
    for i in range(n):
        a[i][i] = 2*bound
        for d, v in zip(steps, h):
            j = (i+d) % n
            a[i][j] -= v
            a[j][i] -= v
    check_psd([[a[i][j]-a[i][-1]-a[-1][j]+a[-1][-1] for j in range(n-1)]
               for i in range(n-1)])
    threshold = Q(n*n//5-sum(h), bound)
    require(threshold == expected, "variance threshold")
    print(f"{n}: counts {x}, {y}, variance <= {threshold}")


def main():
    triangle_free(40, S40)
    triangle_free(55, S55)
    alternating()
    packing(55, S55, 1, [
        ((-24, 13, 5, 3, 3), Q(1, 5)),
        ((-22, 13, 3, 3, 3), Q(1, 5)),
        ((-24, -22, -15, 5, 1), Q(4, 5)),
        ((-15, -13, -13, -13, -1), Q(1, 5)),
    ], lambda i, j: 1)
    print("55: pentagon packing verified")
    periodic(40, S40, [0xD6629D6629])
    periodic(55, S55, [CUT55[1], 0x60E87C3E1F0F45])
    variance(40, S40, CUT40, 96, Q(9, 16))
    variance(55, S55, CUT55, 165, Q(20, 33))


if __name__ == "__main__":
    main()
