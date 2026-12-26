"""Exact checks for the independent-set test and stability of the 33-vertex graph."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations

from check_degree_cuts import mycielski

UNIT = 10**9
X, T, P = 432711949, 2882434781, 494291649
OLD = set(range(16))
SHADOWS = set(range(16, 32))
ALL = set(range(33))
GENERATORS = (1, 2, 4, 8, 15)


def petersen():
    pairs = list(map(set, combinations(range(5), 2)))
    stars = [{i for i, e in enumerate(pairs) if k in e} for k in range(5)]
    edges = [(i, j) for i, j in combinations(range(10), 2) if not pairs[i] & pairs[j]]
    assert len(edges) == 15
    for i, j in edges:
        assert all(i not in s or j not in s for s in stars)
        assert sum((i in s) == (j in s) for s in stars) == 1
    records = Counter()
    for mask in range(512):
        red = {i for i in range(10) if mask >> i & 1}
        cost = sum((i in red) == (j in red) for i, j in edges)
        extra = sum(min(len(s & red), len(s - red)) for s in stars)
        records[cost, extra] += 1
        assert (cost == 3) == (red in stars or set(range(10)) - red in stars)
        assert cost >= 3 and (extra >= 4 or (cost, extra) in {(15, 0), (12, 2)})
    assert records[3, 4] == 5 and records[15, 0] == 1
    print("Petersen plus five vertices:", records.total(), "cuts")


def parameters():
    def cubic(t):
        return 686 * t**3 + 147 * t**2 - 4508 * t - 4656

    tl = Q(288243478080, 10**11)
    th = tl + Q(1, 10**11)
    assert cubic(tl) < 0 < cubic(th)
    xl, xh = 7 / (7 * th - 4), 7 / (7 * tl - 4)
    pl = (20 - 16 * xh + tl) / (4 + 112 * xh - 7 * tl)
    ph = (20 - 16 * xl + th) / (4 + 112 * xl - 7 * th)
    for lo, hi, rounded in ((xl, xh, X), (tl, th, T), (pl, ph, P)):
        assert rounded - 1 < lo * UNIT < hi * UNIT < rounded + 1
    assert min(pl / 10, (1 - ph) / 16) > Q(3, 100)
    assert min((15 - 7 * ph) / 40, (5 - ph) / 20, (1 + 7 * pl) / 16) > Q(1, 5)
    nl, nh = 16 + 16 * xl + tl, 16 + 16 * xh + th
    assert nh < 26 and xl / nh > Q(16, 1000)
    low, high = 8 + xl * (16 + 8 * tl), 8 + xh * (16 + 8 * th)
    assert 2 * low / nh > Q(192, 100)
    assert 37392976 < low * UNIT / nh**2 < high * UNIT / nl**2 < 37392977
    # The weighted derivative in the three vertex classes, as rational
    # functions of t. Check the identities after clearing denominators
    # by interpolation (degrees at most 4).
    for t in map(Q, range(1, 6)):
        x = 7 / (7 * t - 4)
        p = (20 - 16 * x + t) / (4 + 112 * x - 7 * t)
        a, b, c = (15 - 7 * p) / 40, (5 - p) / 20, (1 + 7 * p) / 16
        assert 8 + x * (16 + 8 * t) == 15 + x * (20 + t)
        assert 5 * b + t * c == 16 * x * c
        assert 5 * a + 5 * x * b - 16 * x * c == cubic(t) / (
            (7 * t - 32) * (7 * t - 4) * (7 * t + 24)
        )
    return pl, ph, xh, th


def clebsch():
    base = [{i ^ g for g in GENERATORS} for i in range(16)]
    graph = mycielski(base)
    assert len(graph) == 33 and len(set(map(frozenset, graph))) == 33
    for i, row in enumerate(graph):
        assert i not in row
        for j, other in enumerate(graph):
            assert (i in other) == (j in row) == (not row & other)
    first = []
    for a in range(1, 16):
        if sum((a & g).bit_count() % 2 for g in GENERATORS) == 4:
            red = {i for i in OLD if (a & i).bit_count() % 2}
            for s in (red, OLD - red):
                first.append(s | {i + 16 for i in s})
    second = [base[i] | (SHADOWS - {i + 16}) for i in OLD]
    assert len(first) == 10 and len(second) == 16
    assert len(set(map(frozenset, first + second))) == 26
    for i, row in enumerate(graph):
        for j in row:
            edge_type = int(max(i, j) >= 16) + int(max(i, j) == 32)
            for cuts, counts in ((first, (2, 2, 5)), (second, (6, 4, 1))):
                assert sum((i in s) == (j in s) for s in cuts) == counts[edge_type]
    return base, graph, first, second


def optimum(base, first, second):
    """For 1<t<3 each shadow is red exactly when it sees at most 3 red originals."""
    costs = Counter()
    tl, xl = T - 1, X - 1
    high = 8 * UNIT**2 + (X + 1) * (16 * UNIT + 8 * (T + 1))
    for mask in range(1 << 16):
        red = {i for i in range(16) if mask >> i & 1}
        r = [len(red & s) for s in base]
        a = 40 - sum(5 - r[i] for i in red)
        b = sum(k if k <= 3 else 5 - k for k in r)
        c = sum(k >= 4 for k in r)
        if a * UNIT**2 + xl * (b * UNIT + tl * c) <= high:
            cut = red | {i + 16 for i, k in enumerate(r) if k <= 3}
            assert (cut in first) == ((a, b, c) == (8, 16, 8))
            assert (cut in second) == ((a, b, c) == (15, 20, 1))
            assert cut in first or cut in second
            costs[a, b, c] += 1
    assert costs == {(8, 16, 8): 10, (15, 20, 1): 16}
    print("Optimal cuts:", costs)


def maximal(graph, chosen, candidates, rejected):
    """Enumerate cliques of the complement by including or excluding a vertex."""
    if not candidates and not rejected:
        yield frozenset(chosen)
    while candidates:
        v = candidates.pop()
        yield from maximal(
            graph, chosen | {v}, candidates - graph[v], rejected - graph[v]
        )
        rejected.add(v)


def types(s):
    return len(s & OLD), len(s & SHADOWS), int(32 in s)


def value(s):
    a, b, c = types(s)
    return a * UNIT + b * X + c * T


def coefficients(s, cuts):
    # A choice at the rational center gives an upper bound even at a tie.
    rows = [types(min((s & red, s - red), key=value)) for red in cuts]
    return tuple(map(sum, zip(*rows)))


def independent(graph, first, second, bounds):
    sets = list(maximal(graph, set(), ALL.copy(), set()))
    assert len(sets) == len(set(sets)) == 369 and set(map(frozenset, graph)) <= set(
        sets
    )
    expected = {
        (1, 11, 0): (16, (0, 40, 0), (11, 11, 0)),
        (2, 8, 0): (80, (4, 28, 0), (22, 8, 0)),
        (3, 6, 0): (160, (6, 16, 0), (15, 30, 0)),
        (4, 0, 1): (40, (12, 0, 2), (20, 0, 0)),
        (4, 4, 0): (40, (12, 12, 0), (12, 44, 0)),
    }
    counts = Counter()
    pl, ph, xh, th = bounds
    for s in sets:
        assert all(not (s & row) if i in s else s & row for i, row in enumerate(graph))
        if s in graph:
            continue
        counts[types(s)] += 1
        a, b = coefficients(s, first), coefficients(s, second)
        assert (a, b) == expected[types(s)][1:]
        upper = sum(
            factor * (i + j * xh + k * th)
            for factor, (i, j, k) in [(ph / 10, a), ((1 - pl) / 16, b)]
        )
        assert upper < Q(1831, 1000)
    assert counts == {k: v[0] for k, v in expected.items()}
    print(
        "Maximal independent sets:", len(sets), "including", len(graph), "neighborhoods"
    )


def positive(matrix):
    """Fraction-free elimination. Successive pivots are leading principal minors."""
    previous = 1
    n = len(matrix)
    assert matrix == list(map(list, zip(*matrix)))
    for k in range(n):
        pivot = matrix[k][k]
        assert pivot > 0, (k, pivot)
        for i in range(k + 1, n):
            for j in range(i, n):
                q, r = divmod(
                    pivot * matrix[i][j] - matrix[i][k] * matrix[k][j], previous
                )
                assert r == 0
                matrix[i][j] = matrix[j][i] = q
        previous = pivot
    print(n, "positive pivots, determinant digits:", len(str(previous)))


def curvature(graph, first, second):
    weights = [UNIT] * 16 + [X] * 16 + [T]
    rows = []
    probability = [[0] * 33 for _ in ALL]
    for cuts, factor in ((first, 8 * P), (second, 5 * (UNIT - P))):
        for red in cuts:
            scores = []
            for i, row in enumerate(graph):
                s = row & red if i in red else row - red
                scores.append(sum(weights[j] for j in s))
                for j in s:
                    probability[i][j] += factor
            rows.append(scores)
    assert max(map(max, rows)) < 8 * UNIT
    # Multiply (sum_c m_c m_c^T / 10 - W - 0.081 I) by 80 UNIT^2.
    shift, remainder = divmod(80 * UNIT**2 * 81, 1000)
    assert remainder == 0
    positive(
        [
            [
                8 * sum(r[i] * r[j] for r in rows)
                - UNIT * probability[i][j]
                - (i == j) * shift
                for j in range(33)
            ]
            for i in range(33)
        ]
    )
    assert 33 * (Q(26, 10) * 2 * 8 * 16 + 1) / UNIT < Q(1, 1000)


def verify():
    if not __debug__:
        raise RuntimeError("Enable Python assertions to run the checks")
    petersen()
    bounds = parameters()
    base, graph, first, second = clebsch()
    optimum(base, first, second)
    independent(graph, first, second, bounds)
    curvature(graph, first, second)


if __name__ == "__main__":
    verify()
