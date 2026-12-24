"""Check the local cut distributions and sharp examples for two-vertex separators.

Run with Python 3.10 or later. The simplex routine proposes distributions.
All acceptance tests, including the comparison with 3/4, use integers.
"""
from fractions import Fraction
from itertools import combinations, permutations, product
from math import lcm


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def representative(n, edges):
    """Sort by degree, then try all permutations preserving degree classes."""
    groups = {}
    for v in range(n):
        groups.setdefault(sum(v in e for e in edges), []).append(v)
    blocks = [list(permutations(groups[d])) for d in sorted(groups)]
    # The labels assigned to vertices in each group form consecutive intervals.
    def relabel(order):
        pos = {v: i for i, v in enumerate(sum(order, ()))}
        return tuple(sorted((min(pos[i], pos[j]), max(pos[i], pos[j])) for i, j in edges))

    return min(map(relabel, product(*blocks)))


def graphs():
    level = {()}
    for n, expected in enumerate((2, 3, 7, 14, 38, 107), 1):
        new = set()
        for edges in level:
            for s in range(1 << n):
                if any((s >> i) & (s >> j) & 1 for i, j in edges):
                    continue
                extra = tuple((i, n) for i in range(n) if s >> i & 1)
                new.add(representative(n+1, edges+extra))
        require(len(new) == expected, "graph count")
        level = new
    return sorted(level)


PAIRS = list(combinations(range(7), 2))
# Fix color zero on the seventh vertex. Complement at random after sampling.
CUTS = [[((c >> i) ^ (c >> j)) & 1 for c in range(64)] for i, j in PAIRS]


def propose(bounds):
    """Maximize total weight W <= 4, with l W <= 4 cut_weight <= 4 u."""
    rows = [[1.0]*64+[4.0]]
    for col, (l, u) in zip(CUTS, bounds):
        rows.append([float(x) for x in col]+[float(u)])
        rows.append([float(l-4*x) for x in col]+[0.0])
    m = len(rows)
    objective = [-1.0]*64+[0.0]
    rows.append(objective)
    basic, other = list(range(64, 64+m)), list(range(64))
    for _ in range(2000):
        if objective[-1] > 4-1e-7:
            weights = {c: Fraction(rows[r][-1]).limit_denominator(100000)
                       for r, c in enumerate(basic) if c < 64 and rows[r][-1] > 1e-7}
            scale = lcm(*(v.denominator for v in weights.values()))
            return {c: int(v*scale) for c, v in weights.items()}
        k = min(range(64), key=objective.__getitem__)
        require(objective[k] < -1e-7, "no improving column")
        r = min((j for j in range(m) if rows[j][k] > 1e-7),
                key=lambda j: (round(rows[j][-1]/rows[j][k], 7), basic[j]))
        basic[r], other[k] = other[k], basic[r]
        pivot = rows[r][k]
        rows[r][k] = 1.0
        row = rows[r] = [x/pivot for x in rows[r]]
        for j, current in enumerate(rows):
            if j != r and abs(current[k]) > 1e-9:
                factor = current[k]
                current[k] = 0.0
                current[:] = [x-factor*y for x, y in zip(current, row)]
    raise ArithmeticError("iteration limit")


def local_cuts():
    count = largest = 0
    for edges in graphs():
        # An edge has fixed separation 3/4. A nonedge can be prescribed
        # either endpoint of [1/4, 1/2]. Interpolation fills the interval.
        for pair in PAIRS:
            if pair in edges:
                continue
            for target in (1, 2):
                bounds = [(3, 3) if e in edges else
                          (target, target) if e == pair else (1, 2) for e in PAIRS]
                weights = propose(bounds)
                total = sum(weights.values())
                require(total > 0 and all(0 <= c < 64 and w > 0 for c, w in weights.items()),
                        "invalid weights")
                for (i, j), (lo, hi) in zip(PAIRS, bounds):
                    cut = sum(w for c, w in weights.items() if ((c >> i) ^ (c >> j)) & 1)
                    require(lo*total <= 4*cut <= hi*total, "separation probability")
                count += 1
                largest = max(largest, total)
    print(f"107 graphs, {count} distributions, maximum total weight {largest}")


# Representatives in lexicographic pair order from A. Deza's metric
# polytope data (https://www.cas.mcmaster.ca/~deza/ext/metric_7.ext).
# The first digit is the denominator. Only the count of 13 orbits
# (Deza, Fukuda, Pasechnik and Sato, Table 1) is needed externally.
METRICS = (
    "1000000000000000000000",
    "3222200222222222222220",
    "3222202222202222222222",
    "3222220222222222222222",
    "3222222222222222222222",
    "4123121122121123232121",
    "5422224422224222422424",
    "3111111221112111111222",
    "7246424242422422244222",
    "5323311122223333442242",
    "3111111221112111211222",
    "6124222133332224222444",
    "3221112211112111211212",
)


def vertex_invariant(values, d):
    """Check all metric inequalities and full rank of the tight rows."""
    pivots = {}
    counts = [0]*7
    for tri in combinations(range(7), 3):
        ix = [PAIRS.index(e) for e in combinations(tri, 2)]
        for signs in ((1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)):
            rhs = 2*d if sum(signs) == 3 else 0
            lhs = sum(s*values[k] for k, s in zip(ix, signs))
            require(lhs <= rhs, "metric inequality")
            if lhs != rhs:
                continue
            for i in tri:
                counts[i] += 1
            row = [0]*21
            for k, s in zip(ix, signs):
                row[k] = s
            for col in range(21):
                if not row[col]:
                    continue
                if col not in pivots:
                    pivots[col] = row
                    break
                p = pivots[col]
                row = [x*p[col]-y*row[col] for x, y in zip(row, p)]
    require(len(pivots) == 21, "not a metric vertex")
    # Switching permutes the four inequalities on each triple.
    return tuple(sorted(counts))


def signed_blocks():
    invariants = set()
    exceptional = 0
    for encoded in METRICS:
        d, *values = map(int, encoded)
        require(d > 0 and len(values) == 21 and all(0 <= x <= d for x in values),
                "invalid coordinates")
        invariants.add(vertex_invariant(values, d))
        if all(3*x == 2*d for x in values):
            exceptional += 1
            continue
        # Separation p must obey p <= 6x/(5d) and 1-p <= 6(d-x)/(5d).
        bounds = [(max(0, 4-24*(d-x)/(5*d)), min(4, 24*x/(5*d))) for x in values]
        weights = propose(bounds)
        total = sum(weights.values())
        require(total > 0 and all(0 <= c < 64 and w > 0 for c, w in weights.items()),
                "invalid metric certificate")
        for (i, j), x in zip(PAIRS, values):
            cut = sum(w for c, w in weights.items() if ((c >> i) ^ (c >> j)) & 1)
            require(5*d*cut <= 6*x*total, "even edge")
            require(5*d*(total-cut) <= 6*(d-x)*total, "odd edge")
    require(len(METRICS) == len(invariants) == 13 and exceptional == 1, "metric orbits")
    print("13 distinct metric vertex orbits, both parities verified on 12, one anticut")


def marked_triples():
    """Probabilities that an all-odd projected triangle is monochromatic."""
    choices = list(map(set, combinations(range(7), 3)))
    q = Fraction
    for k, expected in enumerate(((q(1, 7),), (q(1, 5), q(1, 15)),
                                  (q(1, 4), q(1, 10), q(1, 10)))):
        marks = set(range(k))
        if k == 0:
            weights = [q(1, 35)]*35
        elif k == 1:
            weights = [q(1, 15) if 0 in side else 0 for side in choices]
        else:
            # Both marked vertices in the small side with probability 1/2.
            weights = [(0, q(1, 40), q(1, 10))[len(marks & side)] for side in choices]
        require(sum(weights) == 1, "marked cut distribution")
        for tri in choices:
            same = sum(w for side, w in zip(choices, weights)
                       if tri <= side or tri.isdisjoint(side))
            require(same == expected[len(tri & marks)], "monochromatic triple")
    gap = q(1, 25) - q(6, 5)*q(3197, 100000)
    require([8*c*gap/3 for c in (35, 20, 10)] ==
            [q(2863, 18750), q(818, 9375), q(409, 9375)], "collision bounds")
    print("All 3-4 cuts and triples checked for zero, one and two marks")


def join(n, edges, copies, terminals=None):
    """Return (mass, min excess at equal ends, min excess at unequal ends).

    Excess is four times uncut cost minus total cost. The input graph of
    direct edges and each attached two-terminal graph have disjoint edges.
    """
    require(all(w > 0 for w in edges.values()), "edge cost")
    require(all(e not in edges for e in copies), "adjacent attachment")
    require(all(0 <= i < j < n for i, j in edges.keys() | copies.keys()), "vertices")
    require(all(sum(e in edges for e in combinations(t, 2)) < 3
                for t in combinations(range(n), 3)), "triangle")
    if terminals is not None:
        require(terminals not in edges, "adjacent terminals")
    mass = sum(edges.values()) + sum(sub[0] for sub in copies.values())
    best = [None, None]
    for mask in range(1 << (n-1)):
        def diff(pair):
            i, j = pair
            return ((mask >> i) ^ (mask >> j)) & 1

        value = sum(w*(3-4*diff(e)) for e, w in edges.items())
        value += sum(sub[1+diff(e)] for e, sub in copies.items())
        state = diff(terminals) if terminals is not None else 0
        if best[state] is None or best[state] > value:
            best[state] = value
    return mass, *best


def sharp_examples():
    p2 = join(3, {(0, 1): 1, (1, 2): 1}, {}, (0, 2))
    p3 = join(4, {(0, 1): 1, (1, 2): 1, (2, 3): 1}, {}, (0, 3))
    require(p2 == (2, -2, 2) and p3 == (3, 1, -3), "short paths")

    # T_{r+1} at terminal weights 2 and all five new weights 1.
    # Scaling every weight down by two divides all costs by four.
    a, b = (1, 2, 3), (4, 5)
    edges = {(i, j): 1 for i, j in product(a, b)}
    edges.update({(0, j): 2 for j in b})
    edges.update({(i, 6): 2 for i in a})
    inside = list(combinations(a, 2)) + list(combinations(b, 2))
    step = join(7, edges, dict.fromkeys(inside, p3), (0, 6))
    require(step == (28, 4, -12), "seven-vertex recurrence")
    print("Seven vertices: mass increases by 4, conditional excess stays (1, -3)")

    # In the first eight-vertex part use K_{4,4} minus two independent edges.
    a, b = (0, 1, 4, 5), (2, 3, 6, 7)
    edges = {(i, j): 2 if (i == 0 and j >= 6) or (j == 2 and i >= 4) else 1
             for i, j in product(a, b) if (i, j) not in ((0, 2), (1, 3))}
    edges = {tuple(sorted(e)): w for e, w in edges.items()}
    first = join(8, edges, {(1, 3): p2, (4, 5): p3, (6, 7): p3}, (0, 2))
    require(first == (26, 6, -14), "first part")
    a, b = (1, 2, 3), (4, 5, 6)
    edges = {(i, j): 5 for i, j in product((0,)+a, b+(7,)) if (i, j) != (0, 7)}
    inside = list(combinations(a, 2)) + list(combinations(b, 2))
    second = join(8, edges, dict.fromkeys(inside, first), (0, 7))
    require(second == (231, 21, -39), "second part")
    a, b = range(4), range(4, 8)
    edges = {(i, j): 15 for i, j in product(a, b)}
    inside = list(combinations(a, 2)) + list(combinations(b, 2))
    root = join(8, edges, dict.fromkeys(inside, second))
    require(root == (3012, 12, None), "root")
    print("Eight vertices per part: minimum uncut weight 756 of 3012")


if __name__ == "__main__":
    signed_blocks()
    marked_triples()
    sharp_examples()
    local_cuts()
