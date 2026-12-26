"""Verify the three-color bound and the reductions for the auxiliary graph on edges."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product
from pathlib import Path

from check_degree_cuts import SCALE, UNIT, bits, edge, orbits, square

LIMIT = 11 * UNIT // 500


def cut_colors(r, first, second):
    """The two masks specify the labels assigned colors 1 and 2."""
    assert not first & second and 0 <= first < 1 << (1 << r)
    assert 0 <= second < 1 << (1 << r)
    return [((first >> j) & 1) + 2 * ((second >> j) & 1) for j in range(1 << r)]


def read_rows(path):
    header, *lines = path.read_text().splitlines()
    assert header == "Three 7 2200"
    for line in lines:
        kind, *fields = line.split()
        r, t, *data = map(int, fields)
        assert 1 <= r <= 5 and 0 <= t < 1 << bits(r)
        if kind == "C":
            first, second, weight = data
            assert weight > 0
            yield kind, r, t, (cut_colors(r, first, second), weight)
        else:
            assert kind == "Q" and r % 2 == 1
            yield kind, r, t, data


def verify(path):
    score = defaultdict(Counter)
    counts = Counter()
    for kind, r, t, data in read_rows(path):
        counts[kind] += 1
        if kind == "C":
            colors, weight = data
            table = score[(1 << bits(r + 2)) - 1]
            for i, j in product(range(1 << r), repeat=2):
                g = t | (i << bits(r)) | (j << bits(r + 1))
                table[g] -= weight * LIMIT
                table[g | edge(r, r + 1)] += weight * (
                    (colors[i] == colors[j]) * (UNIT // 2) - LIMIT
                )
        else:
            m = (7 + r) // 2
            cross = sum(edge(i, j) for i in range(r, m) for j in range(m, 7))
            square(score[((1 << bits(7)) - 1) ^ cross], 7, r, t, data)
    tables = [(mask, dict(rows)) for mask, rows in score.items()]
    total = classes = 0
    largest = None
    for orbit in orbits(7, 0):
        total += len(orbit)
        classes += 1
        value = sum(rows.get(g & mask, 0) for g in orbit for mask, rows in tables)
        bound = Fraction(value, len(orbit) * UNIT * SCALE)
        largest = bound if largest is None else max(largest, bound)
    assert (total, classes) == (133501, 107)
    assert largest < 0
    print(path.name, counts, total, classes, "upper", largest)


def recolor(desired, color, choice):
    """Reverse sign 0 on the first chosen color and sign 1 on the second."""
    return desired ^ (choice[desired] == color)


def check_rounding():
    choices = list(permutations(range(3), 2))
    for i, u in product(range(3), range(2)):
        assert sum(recolor(u, i, pair) != u for pair in choices) == 2
        for j, v in product(range(3), range(2)):
            cost = sum(recolor(u, i, pair) == recolor(v, j, pair) for pair in choices)
            assert cost == (2 if i != j else 6 if u == v else 4)


def check_records(g):
    """Count the four- and five-vertex configurations with nonuniform multiplicities."""
    weights = (1, 3, 2, 2, 1, 2, 4)
    vertices = range(len(weights))
    adj = [{j for j in vertices if i != j and edge(i, j) & g} for i in vertices]
    edges = [(i, j) for i in vertices for j in adj[i]]
    d = sum(weights[i] * weights[j] for i, j in edges)
    paths = squares = copies = bridges = 0
    for i, j in edges:
        left, right = adj[i], adj[j]
        union = left | right
        for k, l in edges:
            mass = weights[i] * weights[j] * weights[k] * weights[l]
            paths += mass * (k in union and l not in union)
            squares += mass * (k in left and l in right)
            if k not in union and l not in union:
                copies += mass
                bridges += mass * sum(weights[v] for v in union & (adj[k] | adj[l]))
    # A crossing contributes once here, and both relative orientations occur in d squared.
    assert copies + 2 * paths + 2 * squares == d * d

    def grow(path, mass):
        if len(path) == 5:
            yield path, mass
            return
        for w in adj[path[-1]]:
            if w not in path and adj[w].isdisjoint(path[:-1]):
                yield from grow((*path, w), mass * weights[w])

    counts = [Counter() for _ in range(3)]
    total = 0
    for root in vertices:
        for path, mass in grow((root,), weights[root]):
            total += mass
            if path[0] > path[4]:
                continue
            for a, b in combinations(range(5), 2):
                u, v = sorted((path[a], path[b]))
                for which, use in enumerate(
                    ((a, b) in ((0, 1), (3, 4)), b - a in (1, 4), True)
                ):
                    if use:
                        counts[which][u, v] += mass
    assert bridges == 4 * total
    for n, table in zip((2, 5, 10), counts):
        assert 2 * sum(table.values()) == n * total
    for i, j in edges:
        if i > j:
            continue
        # Sum over the possible other outer edges before choosing the center.
        via_matching = 0
        for k, l in edges:
            if {k, l}.isdisjoint(adj[i] | adj[j]):
                centers = (adj[i] | adj[j]) & (adj[k] | adj[l])
                via_matching += (
                    weights[k] * weights[l] * sum(weights[v] for v in centers)
                )
        assert 2 * counts[0][i, j] == weights[i] * weights[j] * via_matching


def check_orders():
    """Test adjacency and separator inequalities for all nonempty types on seven positions."""
    types = checks = 0
    for orbit in orbits(7, 0):
        g = min(orbit)
        check_records(g)
        edges = [(i, j) for i, j in combinations(range(7), 2) if g & edge(i, j)]
        m = len(edges)
        if not m:
            continue
        nb = [
            sum(1 << j for j in range(7) if i != j and edge(i, j) & g) for i in range(7)
        ]
        sides = [(nb[i], nb[j]) for i, j in edges]
        out = []
        for p, (a, b) in enumerate(sides):
            row = 0
            for q, (i, j) in enumerate(edges):
                covered = (a | b) & (1 << i) and (a | b) & (1 << j)
                vertices = set(edges[p]) | {i, j}
                pairs = sum(bool(g & edge(u, v)) for u, v in combinations(vertices, 2))
                assert (not covered) == (len(vertices) == 4 and pairs < 4)
                row |= (not covered) << q
            out.append(row)
        # Largest number of edges in an induced bipartite subgraph.
        independent = [
            a for a in range(1 << 7) if not any(a >> i & a >> j & 1 for i, j in edges)
        ]
        covered = max(
            sum((a >> i & b >> j & 1) + (a >> j & b >> i & 1) for i, j in edges)
            for a in independent
            for b in independent
            if not a & b
        )
        types += 1
        assert min(row.bit_count() for row in out) >= m - covered
        for deleted in range(1 << m):
            if deleted.bit_count() >= m - covered:
                continue
            checks += 1
            left = ((1 << m) - 1) ^ deleted
            seen = left & -left
            while True:
                add = 0
                for i, row in enumerate(out):
                    if (seen >> i) & 1:
                        add |= row
                more = (add & left) & ~seen
                if not more:
                    break
                seen |= more
            assert seen == left
    assert types == 106 and checks > 0
    print("nonempty types", types, "sets of removed edges", checks)


if __name__ == "__main__":
    verify(Path(__file__).with_name("three_color_deletion.txt"))
    check_rounding()
    check_orders()
