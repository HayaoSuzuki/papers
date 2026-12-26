"""Marked samples with a symmetric two-step relation on the retained vertices."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, permutations
from math import factorial
from pathlib import Path

from check_degree_cuts import UNIT, bits, edge, listed_cut, orbits, relabel
from check_pentagon_deletion import (
    DEN,
    certificate,
    deletion_witness,
    fill_marks,
    orbit_bound,
    prefix,
)


def code(g, t, marks, n):
    return (
        ((g & prefix(n)) << (bits(n) + n))
        + ((t & prefix(n)) << n)
        + (marks & ((1 << n) - 1))
    )


def restrict(g, order):
    return sum(
        edge(i, j)
        for i, j in combinations(range(len(order)), 2)
        if g & edge(order[i], order[j])
    )


def flag(g, t, marks, r, start):
    k = (5 - r) // 2

    def label(p):
        seq = (*range(r), *p)
        m = sum(((marks >> v) & 1) << i for i, v in enumerate(seq))
        return code(restrict(g, seq), restrict(t, seq), m, r + k)

    return min(label(p) for p in permutations(range(start, start + k)))


def relabel_marks(m, p):
    return sum(1 << j for i, j in enumerate(p) if m >> i & 1)


def extensions(g, marks):
    """Allow two-step links only on unmarked nonedges."""
    s = [i for i in range(5) if not marks >> i & 1]
    pairs = list(combinations(s, 2))
    must = sum(
        edge(i, j)
        for i, j in pairs
        if any(g & edge(i, k) and g & edge(j, k) for k in s if k not in (i, j))
    )
    candidates = sum(edge(i, j) for i, j in pairs) & ~(must | g)
    incompatible = [
        edge(i, k) | edge(j, k)
        for i, j in pairs
        if g & edge(i, j)
        for k in s
        if k not in (i, j)
    ]
    t = candidates
    while True:
        rel = t | must
        if all(rel & q != q for q in incompatible):
            yield rel
        if not t:
            break
        t = (t - 1) & candidates


def distance_rules(rows, mass, threshold):
    cuts = defaultdict(list)
    equal = Counter()
    squares = defaultdict(Counter)
    counts = Counter()
    unit = UNIT // mass.denominator
    assert unit * mass.denominator == UNIT
    for line in rows:
        layer, name, *fields = line.split()
        assert layer == "2"
        counts["2" + name] += 1
        args = list(map(int, fields))
        if name == "E":
            t, w = args
            assert 0 <= t < (1 << 16)
            equal[t] += w
            continue
        r, t, *values = args
        assert 1 <= r <= 3 and 0 <= t < 1 << (2 * bits(r) + r)
        if name == "C":
            mask, w = values
            assert 0 <= mask < (1 << (1 << (2 * r + 1))) and w > 0
            cuts[r, t].append((mask, w))
        else:
            assert name == "Q" and r in (1, 3) and values and not len(values) % 2
            m = (5 + r) // 2
            f = dict(zip(values[::2], values[1::2]))
            assert len(f) * 2 == len(values)
            for key in f:
                assert 0 <= key < (1 << (2 * bits(m) + m))
                assert code(key >> (m + bits(m)), key >> m, key, r) == t
            for a, x in f.items():
                for b, y in f.items():
                    squares[r, t][a, b] += x * y

    def score(g, t, marks):
        result = equal[code(g, t, marks, 4)] * (
            UNIT * (marks >> 4 & 1) - unit * mass.numerator
        )
        for r in (1, 2, 3):
            h = code(g, t, marks, r)

            def label(j, r=r):
                a = (g >> bits(j)) & ((1 << r) - 1)
                b = (t >> bits(j)) & ((1 << r) - 1)
                return ((marks >> j) & 1) + 2 * a + (b << (r + 1))

            a, b = label(r), label(r + 1)
            for mask, w in cuts[r, h]:
                mono = (mask >> a & 1) == (mask >> b & 1)
                result += w * (
                    (UNIT // 2 if mono and g & edge(r, r + 1) else 0) - threshold
                )
            if r in (1, 3):
                u = flag(g, t, marks, r, r)
                v = flag(g, t, marks, r, (5 + r) // 2)
                result += UNIT * squares[r, h][u, v]
        return result

    return counts, score


def distance_maxima(score):
    orders = list(permutations(range(5)))
    maxima = {}
    classes = total = 0
    for orbit in orbits(5, 0):
        costs = {
            (g, t, m): score(g, t, m)
            for g in orbit
            for m in range(32)
            for t in extensions(g, m)
        }
        total += len(costs)
        remaining = set(costs)
        while remaining:
            g, t, m = next(iter(remaining))
            images = [
                (relabel(g, p), relabel(t, p), relabel_marks(m, p)) for p in orders
            ]
            value = sum(costs[key] for key in images)
            classes += 1
            remaining.difference_update(images)
            for u, _, z in images:
                maxima[u, z] = max(value, maxima.get((u, z), value))
    assert (classes, total) == (664, 45817)
    assert len(maxima) == 388 * 32 - 12

    def bonus(g, marks):
        if (g, marks) not in maxima:
            assert marks == 0 and all(
                sum(bool(g & edge(i, j)) for i in range(5) if i != j) == 2
                for j in range(5)
            )
            return -50 * DEN * factorial(5)
        return maxima[g, marks]

    return bonus


def check(rows, mass, threshold):
    lo, hi = 0, 3197
    counts, (ordinary, marked) = certificate(
        [r for r in rows if not r.startswith("2 ")], lo, hi, mass, threshold
    )
    extra, score = distance_rules(
        [r for r in rows if r.startswith("2 ")], mass, threshold
    )
    bonus = distance_maxima(score)
    upper = orbit_bound(ordinary, marked, bonus, factorial(5))
    print(
        mass,
        threshold // (UNIT // 100000),
        lo,
        hi,
        counts + extra,
        "upper",
        upper,
        "margin",
        -upper * 10**9 // 1,
        flush=True,
    )
    assert upper < 0


# Pairs of deleted mass and strict cut threshold, in increasing mass.
BOUNDS = (
    (Fraction(1, 5), 3950),
    (Fraction(21, 100), 3985),
    (Fraction(27, 125), 3999),
)
TABLE = Path(__file__).with_name("distance_cuts.txt")


def blocks(path):
    parts = path.read_text().strip().split("\n\n")
    assert len(parts) == len(BOUNDS)
    for block, (mass, target) in zip(parts, BOUNDS):
        header, *rows = block.splitlines()
        ratio, cut, root, lo, hi = header.split()
        assert Fraction(ratio) == mass
        assert tuple(map(int, (cut, root, lo, hi))) == (target, 10**9, 0, 3197)
        yield rows, mass, target * (UNIT // 100000)


def verify(path):
    if not __debug__:
        raise RuntimeError("The checker needs Python assertions")
    for rows, mass, threshold in blocks(path):
        check(rows, mass, threshold)


def linked_sides(adj, rows, marked, partial):
    """Read the layer-2 cuts. An extra unmarked position shares its
    original vertex's neighborhood, even if a root is drawn repeatedly."""
    n = len(adj)
    vertices = list(range(n))
    if partial is not None:
        vertices.append(partial)
    unmarked = {v for i, v in enumerate(vertices) if i not in marked}
    near = [
        (adj[u] & unmarked if i not in marked else set())
        for i, u in enumerate(vertices)
    ]
    links = [{j for j, T in enumerate(near) if not S.isdisjoint(T)} for S in near]

    def extend(roots, r, t):
        j = len(roots)
        if j == r:
            yield roots
            return
        for i, v in enumerate(vertices):
            if (i in marked) != bool(t >> j & 1):
                continue
            if all(
                ((vertices[u] in adj[v]) == bool(t & (edge(k, j) << (r + bits(r)))))
                and ((u in links[i]) == bool(t & (edge(k, j) << r)))
                for k, u in enumerate(roots)
            ):
                yield from extend((*roots, i), r, t)

    for line in rows:
        if not line.startswith("2 C "):
            continue
        r, t, mask, _ = map(int, line.split()[2:])
        for roots in extend((), r, t):

            def red(i, roots=roots, r=r, mask=mask):
                a = sum(
                    1 << k
                    for k, u in enumerate(roots)
                    if vertices[u] in adj[vertices[i]]
                )
                b = sum(1 << k for k, u in enumerate(roots) if u in links[i])
                label = int(i in marked) + 2 * a + (b << (r + 1))
                return (mask >> label) & 1

            side = {i for i in range(n) if red(i)}
            yield side
            if partial is not None:
                yield side ^ {partial}


def candidates(weights, graph, rows, marked, partial, threshold):
    yield from linked_sides(graph, rows, marked, partial)
    for layer in ("1", "0"):
        base = [line[2:] for line in rows if line.startswith(layer + " C ")]
        extra = (marked, partial) if layer == "1" else ()
        found = listed_cut(
            weights, graph, base, *extra, threshold=threshold, required=False
        )
        if found is not None:
            yield found[1]
            return


def distance_cut(weights, adj, deleted, removed=()):
    """Find a cut given a transversal of the five-cycles.

    Supply positive rational weights, neighbor sets, deleted vertices and
    extra deleted edges. The density after just the edge deletions must be
    at most 0.3197. Return the unnormalized cost and one side in the original.
    """
    marked, removed, cost, total, size = deletion_witness(
        weights, adj, deleted, removed
    )
    graph = [set(row) for row in adj]
    for u, v in removed:
        graph[u].remove(v)
        graph[v].remove(u)
    edges = [
        (u, v, weights[u] * weights[v])
        for u, row in enumerate(graph)
        for v in row
        if u < v
    ]
    if 20000 * sum(w for _, _, w in edges) > 3197 * total**2:
        raise ValueError("Density after the edge deletions exceeds 0.3197")
    for rows, mass, threshold in blocks(TABLE):
        if size > total * mass or UNIT * cost > (UNIT // 25 - threshold) * total**2:
            continue
        marked, partial = fill_marks(weights, marked, total * mass)

        for side in candidates(weights, graph, rows, marked, partial, threshold):
            price = sum(w for u, v, w in edges if (u in side) == (v in side))
            if UNIT * price < threshold * total**2:
                price += sum(
                    weights[u] * weights[v]
                    for u, v in removed
                    if (u in side) == (v in side)
                )
                assert 25 * price < total**2
                return price, side
        raise AssertionError("No certified cut found")
    raise ValueError("No row allows both deletion amounts")


def examples():
    # A pentagonal prism has two vertex-disjoint five-cycles. The two
    # endpoints of a spoke hit every pentagon. Its density is 0.30.
    prism = [
        {5 * (v // 5) + (v + i) % 5 for i in (-1, 1)} | {(v + 5) % 10}
        for v in range(10)
    ]
    cost, side = distance_cut([1] * 10, prism, {0, 5})
    assert cost == sum(
        (u in side) == (v in side) for u in range(10) for v in prism[u] if u < v
    )
    assert 2 <= cost < 4
    # A partial mark leaves an unmarked twin that can serve as a root.
    split = prism + [set()]
    price, chosen = distance_cut([1] * 11, split, {0, 5})
    assert price == sum(
        (i in chosen) == (j in chosen) for i in range(11) for j in split[i] if i < j
    )
    assert 25 * price < 121
    print("Prism, cut cost", cost)
    # A second, disjoint cycle spends exactly the additional edge allowance.
    cycle = [{(v - 1) % 5, (v + 1) % 5} for v in range(5)]
    graph = cycle + [{u + 5 for u in row} for row in cycle]
    for mass, b in BOUNDS:
        budget = Fraction(4000 - b, 100000)
        w = (
            [mass]
            + [(Fraction(3, 5) - mass) / 4] * 4
            + [Fraction(1, 10), 10 * budget]
            + [(Fraction(3, 10) - 10 * budget) / 3] * 3
        )
        assert sum(w) == 1 and w[5] * w[6] == budget
        price, red = distance_cut(w, graph, {0}, [(5, 6)])
        assert price == sum(
            w[u] * w[v]
            for u in range(10)
            for v in graph[u]
            if u < v and (u in red) == (v in red)
        )
        assert 25 * price < 1
        for removed in ([], [(5, 9)]):
            try:
                distance_cut(w, graph, {0}, removed)
            except ValueError as err:
                assert ("No row" if removed else "survives") in str(err)
            else:
                raise AssertionError("Invalid witness accepted")


if __name__ == "__main__":
    verify(TABLE)
    examples()
