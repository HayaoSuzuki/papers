"""Integer verification and cut construction for the 73-part extension.

Run with Python 3.10 or later and assertions enabled. No optimizer is needed.
"""

from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement
from pathlib import Path

from check_mycielski_cuts import edge_set, generators, orbit_map

V = range(73)
ORIGINALS = range(16)
APEX = 32
DEN = 100000
BOUND = 3960
DENSITY = 15945


def neighbors(edges, v):
    return {j if i == v else i for i, j in edges if i == v or j == v}


def independent_sets(base):
    """All independent sets are subsets of the original sixteen vertices."""
    candidates = [()]
    for v in ORIGINALS:
        candidates += [s + (v,) for s in candidates if base[v].isdisjoint(s)]
    for s in candidates:
        if all(v in s or not base[v].isdisjoint(s) for v in ORIGINALS):
            yield s


def check_pairs(edges, vertices):
    """Test triangle-freeness, maximality and separation by a three-edge walk."""
    n = {i: neighbors(edges, i) for i in vertices}
    assert len(set(map(frozenset, n.values()))) == len(vertices)
    for i, j in combinations(vertices, 2):
        assert n[i].isdisjoint(n[j]) == ((i, j) in edges)
        assert (i, j) in edges or any(n[k] & n[j] for k in n[i])


def target():
    edges = edge_set()
    base = [neighbors(edges, i).intersection(ORIGINALS) for i in ORIGINALS]
    sets = sorted(independent_sets(base))
    assert len(sets) == 56
    assert {s for s in sets if len(s) == 5} == {tuple(sorted(t)) for t in base}
    extra = [s for s in sets if len(s) == 4]
    assert len(extra) == 40
    perms = [
        p + [33 + extra.index(tuple(sorted(p[i] for i in s))) for s in extra]
        for p in generators(edges)
    ]
    check_pairs(edges, range(33))
    for j, s in enumerate(extra, 33):
        incident = {(i, j) for i in (*s, APEX)}
        check_pairs(edge_set() | incident, [*range(33), j])
        edges.update(incident)
    for p in perms:
        assert sorted(p) == list(V)
        assert {tuple(sorted((p[i], p[j]))) for i, j in edges} == edges
    assert len(edges) == 336
    check_pairs(edges, V)
    return edges, perms


def square(coefficients):
    assert len(coefficients) == len(V)
    for i, j in combinations_with_replacement(V, 2):
        c = coefficients[i] * coefficients[j]
        if c:
            yield (i, j), c if i == j else 2 * c


def pair_indices(perms):
    """Index pair orbits by their least elements. The apex is fixed."""
    q = orbit_map(
        (p + (APEX, APEX) for p in combinations_with_replacement(V, 2)), perms, True
    )
    order = {t: i for i, t in enumerate(sorted(set(q.values())))}
    assert len(order) == 25
    return {p[:2]: order[t] for p, t in q.items()}


def quadratic_square(coefficients, indices, sizes):
    """A quadratic with one coefficient per orbit needs no averaging.

    Split the four indices into two ordered factors. Repeated indices
    can give the same pair of factors in more than one way.
    """
    assert len(coefficients) == 25
    for t, size in sizes.items():
        factors = set()
        for i, j in combinations(range(4), 2):
            other = tuple(t[k] for k in range(4) if k != i and k != j)
            factors.add(((t[i], t[j]), other))
        yield (
            t,
            size
            * sum(
                coefficients[indices[p]] * coefficients[indices[q]] for p, q in factors
            ),
        )


def expand(lines, edges, ordinary, marked, indices, sizes):
    """Accumulate orbit sums, grouping rows with the same cut or density."""
    sums, mixed, total, density, counts = (
        Counter(),
        Counter(),
        Counter(),
        Counter(),
        Counter(),
    )
    cuts = defaultdict(Counter)

    def add(p, q, c):
        sums[ordinary[tuple(sorted(p + q))]] += c

    for line in lines:
        kind, *fields = line.split()
        counts[kind] += 1
        args = list(map(int, fields))
        if kind == "P":
            for t, c in quadratic_square(args, indices, sizes):
                sums[t] += DEN * c
            continue
        if kind == "H":
            for p, c in square(args):
                density[p] += c
            continue
        if kind == "A":
            mask, *vec = args
            assert 0 <= mask < 1 << len(V)
            for p, c in square(vec):
                cuts[mask][p] += c
            continue
        i, j, *rest = args
        assert 0 <= i <= j < len(V)
        if kind == "C":
            mask, w = rest
            assert 0 <= mask < 1 << len(V) and w > 0
            cuts[mask][i, j] += w
        elif kind == "D":
            (w,) = rest
            assert w > 0
            density[i, j] += w
        elif kind == "Q":
            for p, c in square(rest):
                add((i, j), p, DEN * c)
        else:
            assert kind in ("L", "U") and (i, j) in edges
            for p, c in square(rest):
                if kind == "U":
                    add((i, j), p, DEN * c)
                    c = -c
                mixed[marked[p + (i, j)]] += DEN * c
    for mask, multiplier in cuts.items():
        mono = [(i, j) for i, j in edges if ((mask >> i) ^ (mask >> j)) & 1 == 0]
        for p, c in multiplier.items():
            total[p] -= BOUND * c
            for e in mono:
                mixed[marked[p + e]] += DEN * c
    for p, c in density.items():
        total[p] += DENSITY * c
        for e in edges:
            mixed[marked[p + e]] -= DEN * c
    unit = list(square([1] * len(V)))
    for p, c in total.items():
        for q, w in unit:
            add(p, q, w * c)
    # Project positive mixed orbit sums only after averaging over the group.
    for t, c in mixed.items():
        if c > 0:
            add(t[:2], t[2:], c)
    return sums, counts


def verify(lines):
    edges, perms = target()
    indices = pair_indices(perms)
    ordinary = orbit_map(combinations_with_replacement(V, 4), perms, False)
    sizes = Counter(ordinary.values())
    assert len(ordinary) == 1282975 and len(sizes) == 1627
    marked = orbit_map((p + e for p in indices for e in sorted(edges)), perms, True)
    assert len(marked) == 907536 and len(set(marked.values())) == 1191
    sums, counts = expand(lines, edges, ordinary, marked, indices, sizes)
    assert sums.keys() == sizes.keys() and max(sums.values()) < 0
    print(dict(counts))
    print("1191 mixed orbits, 1627 ordinary orbits")
    print("Largest adjusted coefficient sum", max(sums.values()))


def model_cut(sizes, capacities):
    """Minimize the covered cost over cuts constant on each part.

    Fix the apex blue. Given the original colors, the shadows have
    independent choices. A set bit in the returned mask means red.
    """
    edges, _ = target()
    assert len(sizes) == len(V) and min(sizes) >= 0
    assert capacities.keys() <= edges
    assert all(0 <= w <= sizes[i] * sizes[j] for (i, j), w in capacities.items())
    old = []
    shadow = defaultdict(list)
    for (i, j), w in capacities.items():
        if j < 16:
            old.append((i, j, w))
        elif j == APEX:
            shadow[i].append((j, w))
        else:
            shadow[j].append((i, w))
    rows = [(i, r, sum(w for _, w in r)) for i, r in shadow.items()]
    best = sum(capacities.values()) + 1
    for red in range(1 << 16):
        cost = sum(w for i, j, w in old if ((red >> i) ^ (red >> j)) & 1 == 0)
        mask = red
        for i, row, total in rows:
            a = sum(w for v, w in row if red >> v & 1)
            if a < total - a:
                mask |= 1 << i
                cost += a
            else:
                cost += total - a
            if cost >= best:
                break
        else:
            if cost < best:
                best, chosen = cost, mask
    assert best == sum(
        w
        for (i, j), w in capacities.items()
        if ((chosen >> i) ^ (chosen >> j)) & 1 == 0
    )
    return best, chosen


def check_obstruction():
    """Two deletions still leave enough paths to distinguish all originals."""
    base = [neighbors(edge_set(), i).intersection(ORIGINALS) for i in ORIGINALS]
    assert all(len(t) == 5 for t in base)
    for i, j in combinations(ORIGINALS, 2):
        assert len(base[i] | base[j]) >= 8
        if j in base[i]:
            continue
        paths = [(k, l) for k in base[i] for l in base[j] if l in base[k]]
        assert any(
            len({v for p in triple for v in p}) == 6
            for triple in combinations(paths, 3)
        )
    n = 810
    assert 3 * n * n < 2000 * 3 * (20 - 2) * 25
    assert 3 * n // 50 == 48 < min(3 * (20 - 3), 50 - 1)
    assert n * n < 100000 * 2 * 4


def example():
    sizes = [25] * 16 + [20] * 16 + [50] + [1] * 40
    edges, _ = target()
    capacities = {(i, j): sizes[i] * sizes[j] for i, j in edges}
    n, m = sum(sizes), sum(capacities.values())
    assert (n, m) == (810, 87000)
    assert 2486 * n * n < 20000 * m < 3197 * n * n
    assert 3 * n * n < 4000 * min(capacities[e] for e in edge_set())
    assert 3 * n * n < 4000 * sum(
        min(capacities[i, j] for i in neighbors(edges, j)) for j in range(33, 73)
    )
    cost, mask = model_cut(sizes, capacities)
    print(n, "vertices,", m, "edges,", cost, "monochromatic, mask", mask)
    assert cost == 21625 and 25 * cost < n * n


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    verify(
        Path(__file__).with_name("independent_extensions.txt").read_text().splitlines()
    )
    check_obstruction()
    example()
