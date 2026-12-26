"""Exact marked and ordinary sample sums for the surviving five-cycles."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import permutations
from math import factorial
from pathlib import Path

from check_degree_cuts import (
    UNIT,
    B,
    bits,
    cut,
    edge,
    listed_cut,
    mycielski,
    orbits,
    relabel,
    square,
)

SCALE = 10**18
DEN = UNIT * SCALE
# Fraction of vertices deleted, ordered five-cycle threshold, edge budget.
BUDGETS = (
    (Fraction(4, 25), Fraction(1, 54000), Fraction(1, 12000)),
    (Fraction(1, 6), Fraction(43, 4000000), Fraction(1, 20000)),
    (Fraction(17, 100), Fraction(1, 150000), Fraction(1, 32000)),
    (Fraction(7, 40), Fraction(3, 2000000), Fraction(1, 140000)),
    (Fraction(9, 50), Fraction(1, 3000000), Fraction(1, 625000)),
)


def prefix(n):
    return (1 << bits(n)) - 1


def blocks(path):
    # Every triangle-free graph has 0 <= 2m/n² <= 1/2. Check the
    # interval endpoints and the row order before using the coefficients.
    i, start = 0, 0
    for block in path.read_text().strip().split("\n\n"):
        header, *rows = block.splitlines()
        ratio, root, lower, upper = header.split()
        lo, hi = int(lower), int(upper)
        assert i < len(BUDGETS) and Fraction(ratio) == BUDGETS[i][0]
        assert int(root) == 10**9 and start == lo < hi <= 5000
        yield rows, lo, hi, BUDGETS[i]
        start = hi
        if hi == 5000:
            i, start = i + 1, 0
    assert i == len(BUDGETS) and start == 0


def certificate(rows, lo, hi, mass, cut_threshold=B):
    assert B == 3999 * (UNIT // 100000)
    tables = [defaultdict(Counter), defaultdict(Counter)]
    counts = Counter()
    for row in rows:
        layer, tag, *fields = row.split()
        args = list(map(int, fields))
        assert layer in ("0", "1")
        marked = int(layer)
        n = 8 - marked
        data = tables[marked]
        counts[layer + tag] += 1
        if tag == "E":
            t, w = args
            assert marked and 0 <= t <= prefix(6)
            bit = edge(0, 6)
            table = data[prefix(6) | bit]
            unit = UNIT // mass.denominator
            assert unit * mass.denominator == UNIT
            table[t] -= w * mass.numerator * unit
            table[t | bit] += w * (UNIT - mass.numerator * unit)
        elif tag in ("L", "H"):
            t, w = args
            assert marked and 0 <= t <= prefix(5) and w > 0
            bit = edge(5, 6)
            table = data[prefix(5) | bit]
            for i in (0, 1):
                value = i * 10000 - lo if tag == "L" else hi - i * 10000
                table[t | (bit * i)] += w * value * (UNIT // 10000)
        elif tag == "M":
            (w,) = args
            assert not marked and w > 0 and (w * UNIT) % 10**8 == 0
            u, v = edge(0, 1), edge(2, 3)
            table = data[u | v]
            for i in (0, 1):
                for j in (0, 1):
                    table[i * u + j * v] += (
                        (w * UNIT // 10**8) * (10000 * i - lo) * (hi - 10000 * j)
                    )
        else:
            r, t, *entries = args
            assert marked <= r <= n - 2 and 0 <= t <= prefix(r)
            if tag == "C":
                cut(data[prefix(r + 2)], r, t, *entries, threshold=cut_threshold)
            else:
                assert tag == "Q"
                m = (n + r) // 2
                cross = sum(edge(i, j) for i in range(r, m) for j in range(m, n))
                square(data[prefix(n) ^ cross], n, r, t, entries)
    return counts, [[(mask, dict(v)) for mask, v in tab.items()] for tab in tables]


def marked_maxima(data, bonus, factor):
    """Maximize over the 64 possible markings after averaging all 6! orders."""
    orders = list(permutations(range(6)))
    marks = range(64)
    # Bit i specifies whether draw i lies in the deleted set. In the
    # table this is represented by an extra position, at index zero.
    labels = [sum(edge(0, i + 1) for i in range(6) if m >> i & 1) for m in marks]
    shifted = tuple(range(1, 7))
    images = [
        [sum(1 << p[i] for i in range(6) if m >> i & 1) for m in marks] for p in orders
    ]
    out = {}
    classes = 0
    for orbit in orbits(6, 0):
        classes += 1
        cost = {}
        for g in orbit:
            t = relabel(g, shifted)
            cost[g] = [
                factor * sum(scores.get((t | label) & mask, 0) for mask, scores in data)
                + bonus(g & prefix(5), m & 31)
                for m, label in enumerate(labels)
            ]
        base = min(orbit)
        ordered = [cost[relabel(base, p)] for p in orders]
        value = max(
            sum(row[where[m]] for row, where in zip(ordered, images)) for m in marks
        )
        out.update(dict.fromkeys(orbit, value))
    assert classes == 38 and len(out) == 5789
    return out


def orbit_bound(ordinary, marked, bonus, factor=1):
    maxima = marked_maxima(marked, bonus, factor)
    return ordinary_bound(ordinary, maxima, factor)


def ordinary_bound(ordinary, maxima, factor):
    """The six-position scores are scaled by factor * 6! * DEN."""
    total = classes = 0
    upper = None
    for orbit in orbits(8, 0):
        total += len(orbit)
        classes += 1
        value = sum(maxima[g & prefix(6)] for g in orbit)
        value += (
            factor
            * factorial(6)
            * sum(scores.get(g & mask, 0) for g in orbit for mask, scores in ordinary)
        )
        avg = Fraction(value, len(orbit) * factor * factorial(6) * DEN)
        upper = avg if upper is None else max(upper, avg)
    assert (total, classes) == (4682270, 410)
    return upper


def check(rows, lo, hi, mass, threshold, edges):
    counts, (ordinary, marked) = certificate(rows, lo, hi, mass)
    cycle = sum(edge(i, (i + 1) % 5) for i in range(5))

    def bonus(graph, marks):
        return -DEN if graph & cycle == cycle and marks == 0 else 0

    upper = orbit_bound(ordinary, marked, bonus)
    assert upper < -threshold
    assert edges * 10 * (1 - mass) ** 3 / 27 < threshold
    print(mass, lo, hi, counts, "upper", upper, "margin", -upper * 10**9 // 1)


def verify(path):
    if not __debug__:
        raise RuntimeError("The checker needs Python assertions")
    for rows, lo, hi, row in blocks(path):
        check(rows, lo, hi, *row)


def restore_cut(weights, adj, marked, removed, extra):
    """Pay the excess first. Split at most one endpoint to pay it exactly."""
    n = len(weights)
    new = list(weights)
    graph = [set(row) for row in adj]
    pending = list(removed)
    split = None
    left = extra
    while left:
        u, v = pending.pop()
        price = weights[u] * weights[v]
        if price <= left:
            graph[u].remove(v)
            graph[v].remove(u)
            left -= price
            continue
        split = u
        new.append(Fraction(left, weights[v]))
        new[u] -= new[n]
        graph.append(graph[u] - {v})
        for w in graph[n]:
            graph[w].add(n)
        others = [(n, b if a == u else a) for a, b in pending if u in (a, b)]
        pending.extend(others)
        pending.append((u, v))
        break

    _, side = deletion_cut(new, graph, marked, pending)
    side.discard(n)
    choices = [side] if split is None else [side, side ^ {split}]

    def original_cost(part):
        return sum(
            weights[u] * weights[v]
            for u, row in enumerate(adj)
            for v in row
            if u < v and (u in part) == (v in part)
        )

    best = min(choices, key=original_cost)
    cost = original_cost(best)
    assert cost < Fraction(3999, 100000) * sum(weights) ** 2 + extra
    return cost, best


def deletion_witness(weights, adj, deleted, removed):
    """Check the graph and the supplied transversal, including edge costs."""
    n = len(weights)
    vertices = set(range(n))
    marked = set(deleted)
    removed = list(removed)
    if not n or len(adj) != n or min(weights) <= 0 or not marked <= vertices:
        raise ValueError("Invalid weights or vertices")
    if any(
        u in adj[u]
        or not adj[u] <= vertices
        or any(u not in adj[v] or not adj[u].isdisjoint(adj[v]) for v in adj[u])
        for u in vertices
    ):
        raise ValueError("A simple triangle-free graph is required")
    remainder = [
        row - marked if v not in marked else set() for v, row in enumerate(adj)
    ]
    cost = 0
    for u, v in removed:
        if u not in vertices or v not in remainder[u]:
            raise ValueError("Expected a new edge of the remaining graph")
        remainder[u].remove(v)
        remainder[v].remove(u)
        cost += weights[u] * weights[v]
    # A common endpoint of two two-step walks from adjacent vertices
    # gives a closed walk of length five, hence a cycle in this graph.
    second = [set().union(*(remainder[v] for v in row)) for row in remainder]
    if any(not second[u].isdisjoint(second[v]) for u in vertices for v in remainder[u]):
        raise ValueError("A five-cycle survives the supplied deletions")
    total = sum(weights)
    size = sum(weights[u] for u in marked)
    return marked, removed, cost, total, size


def fill_marks(weights, marked, target):
    """Mark up to the target, recording the vertex to split, if any."""
    marked = set(marked)
    size = sum(weights[v] for v in marked)
    assert size <= target <= sum(weights)
    partial = None
    for v in sorted(set(range(len(weights))) - marked):
        if size == target:
            break
        marked.add(v)
        size += weights[v]
        if size > target:
            partial = v
            break
    return marked, partial


def deletion_cut(weights, adj, deleted, removed=(), *, conjecture=False):
    """Find a cut from a mixed deletion witness, using exact vertex weights.

    Vertices are numbered from zero. Pass positive rational weights, neighbor
    sets, deleted vertices and any additional edges removed from the remainder.
    The default bound is 0.03999 times the squared total weight. Set
    conjecture=True to use the larger edge budgets for the bound 1/25.
    Return the unnormalized cost and one side of the cut of the original graph.
    """
    marked, removed, cost, total, size = deletion_witness(
        weights, adj, deleted, removed
    )
    n = len(weights)
    if conjecture:
        for mass, _, edges in BUDGETS:
            if size <= total * mass:
                extra = cost - total**2 * edges
                if 0 < extra <= total**2 * Fraction(1, 100000):
                    return restore_cut(weights, adj, marked, removed, extra)
                break
    table = Path(__file__).with_name("pentagon_deletion.txt")
    ordered = sum(weights[u] * weights[v] for u in range(n) for v in adj[u])
    for rows, lo, hi, (mass, _, edges) in blocks(table):
        if not lo * total**2 <= 10000 * ordered <= hi * total**2:
            continue
        if size > total * mass or cost > total**2 * edges:
            continue
        marked, partial = fill_marks(weights, marked, total * mass)
        # Try the marked cuts first. Either side may be cheaper for the
        # final split vertex, so listed_cut tries both when necessary.
        for layer in ("1", "0"):
            cuts = [line[2:] for line in rows if line.startswith(layer + " C ")]
            if layer == "1":
                result = listed_cut(weights, adj, cuts, marked, partial, required=False)
                if result is not None:
                    return result
            else:
                return listed_cut(weights, adj, cuts)
    raise ValueError("No row allows both deletion amounts")


def examples():
    # Split one part of a five-cycle. The small twin survives the vertex
    # deletion and exactly one of its incident edges spends the edge budget.
    cycle = [{2, 5}, {2, 5}, {0, 1, 3}, {2, 4}, {3, 5}, {0, 1, 4}]
    fifth = Fraction(1, 5)
    for mass, _, edges in BUDGETS:
        weights = [mass, 5 * edges, fifth, fifth, fifth, 2 * fifth - mass - 5 * edges]
        assert sum(weights) == 1 and weights[1] * weights[2] == edges
        cost, side = deletion_cut(weights, cycle, {0}, [(1, 2)])
        assert cost == sum(
            weights[u] * weights[v]
            for u, row in enumerate(cycle)
            for v in row
            if u < v and (u in side) == (v in side)
        )
        assert 100000 * cost < 3999
        for leftover in ([], [(1, 5)]):
            try:
                deletion_cut(weights, cycle, {0}, leftover)
            except ValueError as failure:
                assert ("No row" if leftover else "survives") in str(failure)
            else:
                raise AssertionError("Invalid deletion accepted")

        # Spend the entire extra allowance on part of a single edge.
        budget = edges + Fraction(1, 100000)
        expanded = [
            mass,
            5 * budget,
            fifth,
            fifth,
            fifth,
            2 * fifth - mass - 5 * budget,
        ]
        cost, side = deletion_cut(expanded, cycle, {0}, [(1, 2)], conjecture=True)
        assert side <= set(range(6)) and 25 * cost < 1
        assert cost == sum(
            expanded[u] * expanded[v]
            for u, row in enumerate(cycle)
            for v in row
            if u < v and (u in side) == (v in side)
        )

    adj = [{(i - 1) % 7, (i + 1) % 7} for i in range(7)]
    marked = set()
    for _ in range(3):
        n = len(adj)
        marked = marked | {i + n for i in marked} | {2 * n}
        adj = mycielski(adj)
        weights = [1] * len(adj)
        cost, side = deletion_cut(weights, adj, marked)
        assert cost == sum(
            (u in side) == (v in side)
            for u, row in enumerate(adj)
            for v in row
            if u < v
        )
        assert 100000 * cost < 3999 * len(adj) ** 2
        print(len(adj), "vertices, removed", len(marked), "cut cost", cost)


if __name__ == "__main__":
    verify(Path(__file__).with_name("pentagon_deletion.txt"))
    examples()
