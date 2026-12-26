"""Check the color and adjacency scores using six and eight independent draws."""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations, permutations
from math import factorial
from pathlib import Path

from check_degree_cuts import (
    UNIT,
    B,
    bits,
    edge,
    listed_cut,
    mycielski,
    orbits,
    relabel,
)
from check_pentagon_deletion import DEN, certificate, ordinary_bound, prefix


def partitions(n, size):
    """Color the next vertex with an old color or the first unused color."""
    if n == 0:
        yield ()
        return
    for p in partitions(n - 1, size):
        for i in range(min(max(p, default=-1) + 2, size)):
            yield (*p, i)


def equal_mask(colors):
    return sum(
        edge(i, j)
        for i, j in combinations(range(len(colors)), 2)
        if colors[i] == colors[j]
    )


@cache
def normalize(seq):
    names = {}
    return tuple(names.setdefault(v, len(names)) for v in seq)


@cache
def color_orders(p, r, size):
    """Keep the root colors in order of first occurrence. Permute all the others."""
    k = max(p[:r], default=-1) + 1
    return [
        tuple(a[v] for v in p)
        for rest in permutations(range(k, size))
        for a in [(*range(k), *rest)]
    ]


def colrules(rows, lo, hi, size):
    scale = factorial(size)
    cuts = defaultdict(list)
    density = defaultdict(Counter)
    gram = defaultdict(Counter)
    counts = Counter()
    for row in rows:
        layer, name, *entries = row.split()
        args = list(map(int, entries))
        assert layer == "1"
        counts[layer + name] += 1
        if name in ("L", "H"):
            t, w = args
            assert 0 <= t < 1 << (2 * bits(4)) and w > 0
            for e in (0, 1):
                value = 10000 * e - lo if name == "L" else hi - 10000 * e
                density[t][e] += w * value * (UNIT // 10000)
            continue
        r, t, *v = args
        assert 0 <= r <= 4 and 0 <= t < 1 << (2 * bits(r))
        if name == "C":
            mask, w = v
            assert 0 <= mask < (1 << (size << r)) and w > 0
            cuts[r, t].append((mask, w))
            continue
        assert name == "Q" and r in (0, 2, 4) and v and not len(v) % 2
        f = dict(zip(v[::2], v[1::2]))
        assert len(f) * 2 == len(v)
        h = (6 - r) // 2
        for key in f:
            assert 0 <= key < size**h * (1 << bits(h + r))
            assert (key // size**h) & prefix(r) == t >> bits(r)
        for a, x in f.items():
            for b, y in f.items():
                gram[r, t][a, b] += x * y

    @cache
    def flag(r, g, p):
        # Move vertices and their color names together. The root order is fixed.
        h = len(p)
        return min(
            (
                relabel(g, (*range(r), *(i + r for i in order))) * size**h
                + sum(p[i] * size**j for i, j in enumerate(order))
            )
            for order in permutations(range(h))
        )

    @cache
    def mean_square(r, t, g1, g2, p):
        choices = color_orders(p, r, size)
        h = (6 - r) // 2
        return (
            (scale // len(choices))
            * UNIT
            * sum(
                gram[r, t][flag(r, g1, c[r : r + h]), flag(r, g2, c[r + h :])]
                for c in choices
            )
        )

    def score(g, p, same):
        value = 0
        for r in range(5):
            t = ((g & prefix(r)) << bits(r)) + (same & prefix(r))
            if r == 4:
                value += scale * density[t][int(bool(g & edge(4, 5)))]
            if (r, t) in cuts:
                options = color_orders(p, r, size)
                x = size * ((g >> bits(r)) % (1 << r))
                y = size * ((g >> bits(r + 1)) % (1 << r))
                e = bool(g & edge(r, r + 1))
                for mask, w in cuts[r, t]:
                    value -= scale * B * w
                    if e:
                        count = sum(
                            ((mask >> (x + c[r])) & 1) == ((mask >> (y + c[r + 1])) & 1)
                            for c in options
                        )
                        value += count * (scale // len(options)) * (UNIT // 2) * w
            if (r, t) in gram:
                h = (6 - r) // 2
                left = g & prefix(r + h)
                order = (*range(r), *range(r + h, 6))
                right = sum(
                    edge(i, j)
                    for i, j in combinations(range(r + h), 2)
                    if g & edge(order[i], order[j])
                )
                value += mean_square(r, t, left, right, p)
        return value

    return counts, score


def color_maxima(score, f, gamma, slope, size):
    scale = factorial(size)
    orders = list(permutations(range(6)))
    parts = {p: equal_mask(p) for p in partitions(6, size)}
    maxima = {}
    classes = total = 0
    assert DEN * f % (size - 1) == 0 and (gamma * DEN).denominator == 1
    assert (DEN * slope / 500).denominator == 1
    per_unit = int(DEN * slope / 500)
    for orbit in orbits(6, 0):
        base = min(orbit)
        # The score is the sum over 6! orders, each scaled by size! for color names.
        images = {order: relabel(base, order) for order in orders}
        inverse = {order: tuple(order.index(i) for i in range(6)) for order in orders}
        stabilizer = [inverse[o] for o in orders if images[o] == base]
        todo = {p for p, m in parts.items() if not m & base}
        total += len(todo) * len(orbit)
        costs = {}
        best = None
        while todo:
            p = todo.pop()
            classes += 1
            todo.difference_update(
                normalize(tuple(p[i] for i in perm)) for perm in stabilizer
            )
            value = 0
            for o in orders:
                graph = images[o]
                col = normalize(tuple(p[i] for i in inverse[o]))
                key = graph, col
                if key not in costs:
                    v = score(graph, col, parts[col])
                    v += scale * per_unit * (500 * int(bool(graph & edge(0, 1))) - 131)
                    if graph & edge(0, 1) and graph & edge(0, 2):
                        v -= scale * (
                            DEN * f * int(col[1] == col[2])
                            - DEN * f // (size - 1)
                            + int(DEN * gamma)
                        )
                    costs[key] = v
                value += costs[key]
            best = value if best is None else max(best, value)
        assert len(costs) == sum(not m & base for m in parts.values()) * len(orbit)
        maxima.update(dict.fromkeys(orbit, best))
    assert (classes, total, len(maxima)) == {
        4: (645, 248518, 5789),
        5: (797, 305548, 5789),
    }[size]
    return maxima


# Add -f*J - gamma*W + slope*(D-131/500) to the six-position score.
# Check a strictly negative bound, including the requested margin.
TESTS = (
    (4, 3, Fraction(0), Fraction(0), 5000, Fraction(3, 1000)),
    (4, 3, Fraction(-1, 20), Fraction(0), 5000, Fraction(0)),
    (4, -3, Fraction(43, 50), Fraction(0), 3197, Fraction(0)),
    (5, 4, Fraction(0), Fraction(2, 25), 5000, Fraction(1, 25000)),
)
TABLE = Path(__file__).with_name("color_walks.txt")


def blocks(path):
    data = path.read_text().strip().split("\n\n")
    assert len(data) == len(TESTS)
    for part, test in zip(data, TESTS):
        head, *rows = part.splitlines()
        size, f, gamma, slope, root, l, h = head.split()
        assert (int(size), int(f), Fraction(gamma), Fraction(slope), int(h)) == test[:5]
        assert int(root) == 10**9 and int(l) == 0
        yield rows, test


def check(rows, test):
    size, f, gamma, slope, hi, margin = test
    counts, (ordinary, other) = certificate(
        [r for r in rows if r.startswith("0 ")], 0, hi, Fraction(0)
    )
    assert not other
    num, score = colrules([r for r in rows if not r.startswith("0 ")], 0, hi, size)
    maxima = color_maxima(score, f, gamma, slope, size)
    upper = ordinary_bound(ordinary, maxima, factorial(size))
    print(
        size,
        f,
        gamma,
        slope,
        hi,
        counts + num,
        "upper",
        upper,
        "margin",
        -upper * 10**9 // 1,
        flush=True,
    )
    assert upper < -margin


def verify(path):
    if not __debug__:
        raise RuntimeError("The checker needs Python assertions")
    for rows, test in blocks(path):
        check(rows, test)


def colored_sides(adj, colors, rows, size):
    """Try every matching tuple of roots, including repeated vertices."""

    def extend(roots, r, t):
        pos = len(roots)
        if pos == r:
            yield roots
            return
        for v, row in enumerate(adj):
            if all(
                (u in row) == bool(t & (edge(i, pos) << bits(r)))
                and (colors[u] == colors[v]) == bool(t & edge(i, pos))
                for i, u in enumerate(roots)
            ):
                yield from extend((*roots, v), r, t)

    for row in rows:
        if not row.startswith("1 C "):
            continue
        r, t, mask, _ = map(int, row.split()[2:])
        for roots in extend((), r, t):
            named = list(dict.fromkeys(colors[u] for u in roots))
            for extra in permutations(sorted(set(range(size)) - set(named))):
                names = {v: i for i, v in enumerate([*named, *extra])}
                red = set()
                for v, neighbors in enumerate(adj):
                    label = names[colors[v]] + size * sum(
                        1 << j for j, u in enumerate(roots) if u in neighbors
                    )
                    if mask >> label & 1:
                        red.add(v)
                yield red


def walk_counts(weights, adj, colors):
    """Unnormalized ordered walk counts, weighted by all three positions."""
    walks = agree = 0
    size = 1 + max(colors)
    for v, row in enumerate(adj):
        d = [0] * size
        for u in row:
            d[colors[u]] += weights[u]
        walks += weights[v] * sum(d) ** 2
        agree += weights[v] * sum(a * a for a in d)
    return walks, agree


def check_graph(adj):
    labels = set(range(len(adj)))
    if any(
        not row <= labels
        or v in row
        or any(v not in adj[u] or not row.isdisjoint(adj[u]) for u in row)
        for v, row in enumerate(adj)
    ):
        raise ValueError("Expected a simple undirected triangle-free graph")


def split_cut(parts, adj):
    """Allow each vertex to split its mass among four or five colors.

    Discard edges between copies of equal color, find a cut on the copies,
    then restore those edges and round one vertex at a time.
    """
    check_graph(adj)
    size = len(parts[0]) if parts else 0
    if (
        size not in (4, 5)
        or len(parts) != len(adj)
        or any(
            len(row) != size
            or any(not isinstance(w, (int, Fraction)) or w < 0 for w in row)
            or not any(row)
            for row in parts
        )
    ):
        raise ValueError("Expected four or five nonnegative rational masses per vertex")
    weights = list(map(sum, parts))
    edges = [(v, u) for v, row in enumerate(adj) for u in row if v < u]
    lost = sum(parts[v][i] * parts[u][i] for v, u in edges for i in range(size))
    if 100000 * lost > sum(weights) ** 2:
        raise ValueError("Too much weight on edges of equal color")
    copies = [(v, i) for v, row in enumerate(parts) for i, w in enumerate(row) if w]
    ids = {p: a for a, p in enumerate(copies)}
    lifted = [
        {ids[u, j] for u in adj[v] for j, w in enumerate(parts[u]) if w and i != j}
        for v, i in copies
    ]
    cost, red = walk_cut(
        [parts[v][i] for v, i in copies], lifted, [i for v, i in copies], size
    )
    mass = [0] * len(parts)
    for a in red:
        v, i = copies[a]
        mass[v] += parts[v][i]
    for v, row in enumerate(adj):
        blue_cost = sum(weights[u] - mass[u] for u in row)
        mass[v] = weights[v] if sum(mass[u] for u in row) <= blue_cost else 0
    side = {v for v, w in enumerate(mass) if w}
    final = sum(weights[v] * weights[u] for v, u in edges if (v in side) == (u in side))
    assert final <= cost + lost and 25 * final < sum(weights) ** 2
    return final, side


def walk_cut(weights, adj, colors, size=4):
    """Use a proper coloring into size colors numbered from zero (size=4 or 5).

    Use exact positive weights. Return the unnormalized cost and one side
    of the cut. Check hypotheses even if the coloring gives an easy cut.
    """
    n = len(weights)
    if (
        n == 0
        or len(colors) != n
        or len(adj) != n
        or any(not isinstance(w, (int, Fraction)) or w <= 0 for w in weights)
        or size not in (4, 5)
        or not set(colors) <= set(range(size))
    ):
        raise ValueError("Invalid weights or colors")
    check_graph(adj)
    if any(colors[v] == colors[u] for v, row in enumerate(adj) for u in row):
        raise ValueError("Expected a properly colored graph")
    total = sum(weights)
    W, C = walk_counts(weights, adj, colors)
    edges = [
        (u, v, weights[u] * weights[v])
        for u, row in enumerate(adj)
        for v in row
        if u < v
    ]
    oriented = 2 * sum(w for _, _, w in edges)
    density_ok = 10000 * oriented <= 3197 * total**2
    tests = (
        1000 * (3 * C - W) <= 3 * total**3,
        20 * C <= 7 * W,
        density_ok and 50 * C >= 31 * W,
        2000 * total * oriented >= 523 * total**3 + 25000 * (4 * C - W),
    )
    for (rows, test), enabled in zip(blocks(TABLE), tests, strict=True):
        if test[0] != size or not enabled:
            continue
        for side in colored_sides(adj, colors, rows, size):
            cost = sum(w for u, v, w in edges if (u in side) == (v in side))
            if UNIT * cost < B * total**2:
                return cost, side
        ordinary = [row[2:] for row in rows if row.startswith("0 C ")]
        return listed_cut(weights, adj, ordinary)
    raise ValueError("No walk inequality applies")


def examples():
    cycle = [{(v - 1) % 5, (v + 1) % 5} for v in range(5)]
    base = mycielski(mycielski(cycle))
    # Each root sees its base neighbors once in each of the other colors.
    colors = list(range(4)) * len(base)
    graph = [
        {4 * u + j for u in row for j in range(4) if j != i}
        for row in base
        for i in range(4)
    ]
    for a, palette in [(1, [1] * 4), (8, [6, 5, 5, 4]), (12, [13, 10, 10, 7])]:
        weights = [(a if v < 5 else 1) * w for v in range(len(base)) for w in palette]
        W, C = walk_counts(weights, graph, colors)
        assert (3 * C == W) == (palette == [1] * 4)
        assert (1000 * (3 * C - W) <= 3 * sum(weights) ** 3) == (a != 12)
        assert 20 * C <= 7 * W
        if a != 1:
            D = sum(weights[v] * weights[u] for v, row in enumerate(graph) for u in row)
            assert 2486 * sum(weights) ** 2 < 10000 * D < 3197 * sum(weights) ** 2
        cost, side = walk_cut(weights, graph, colors)
        assert cost == sum(
            weights[u] * weights[v]
            for u, row in enumerate(graph)
            for v in row
            if u < v and (u in side) == (v in side)
        )
        assert 100000 * cost < 3999 * sum(weights) ** 2
        print(
            sum(weights),
            "vertices, palette",
            palette,
            "walks",
            W,
            "same",
            C,
            "cost",
            cost,
        )
    colors = list(range(5)) * len(base)
    graph = [
        {5 * u + j for u in row for j in range(5) if j != i}
        for row in base
        for i in range(5)
    ]
    for a, palette in [(8, [1] * 5), (8, [6, 5, 5, 5, 4]), (4, [1] * 5)]:
        weights = [(a if v < 5 else 1) * w for v in range(len(base)) for w in palette]
        W, C = walk_counts(weights, graph, colors)
        assert (4 * C == W) == (palette == [1] * 5)
        oriented = sum(
            weights[v] * weights[u] for v, row in enumerate(graph) for u in row
        )
        if a == 4:
            # Here D=9440/190², just below the threshold at J=0.
            assert (oriented, sum(weights)) == (9440, 190)
            try:
                walk_cut(weights, graph, colors, 5)
            except ValueError as exc:
                assert "No walk" in str(exc)
            else:
                raise AssertionError("Unsatisfied density threshold accepted")
            continue
        assert 2486 * sum(weights) ** 2 < 10000 * oriented < 3197 * sum(weights) ** 2
        cost, side = walk_cut(weights, graph, colors, 5)
        assert cost == sum(
            weights[v] * weights[u]
            for v, row in enumerate(graph)
            for u in row
            if u < v and (u in side) == (v in side)
        )
        assert 100000 * cost < 3999 * sum(weights) ** 2
        print(
            sum(weights),
            "vertices, palette",
            palette,
            "walks",
            W,
            "same",
            C,
            "cost",
            cost,
        )

    # Only the upper endpoint test applies to the cycle plus an isolate.
    high = cycle + [set()]
    colors = [0, 1, 0, 1, 2, 3]
    assert walk_counts([1] * 6, high, colors) == (20, 14)
    price, red = walk_cut([1] * 6, high, colors)
    assert price == sum((i in red) == ((i + 1) % 5 in red) for i in range(5)) == 1

    # Exactly 10 of 1000² pairs have the same color across the sole edge.
    adj = [{1}, {0}, set()]
    parts = [[10, 0, 0, 0], [1, 9, 0, 0], [980, 0, 0, 0]]
    for scale in (1, Fraction(1, 1000)):
        price, red = split_cut([[w * scale for w in p] for p in parts], adj)
        assert price == 0 and (0 in red) != (1 in red)
    parts[1] = [2, 8, 0, 0]
    try:
        split_cut(parts, adj)
    except ValueError as exc:
        assert "Too much" in str(exc)
    else:
        raise AssertionError("Accepted an excessive deletion cost")

    # A regular pentagon attains equality in the conjecture, at D=0.4.
    for sample in ([0, 1, 2, 1, 2], [0] * 5):
        try:
            walk_cut([1] * 5, cycle, sample)
        except ValueError as exc:
            assert ("properly" if sample == [0] * 5 else "No walk") in str(exc)
        else:
            raise AssertionError("Invalid witness accepted")


if __name__ == "__main__":
    verify(TABLE)
    examples()
