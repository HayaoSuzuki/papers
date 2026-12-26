"""Verify the weighted Mycielskian bound with integer polynomial arithmetic.

Use Python 3.10 or later, with assertions enabled. No optimizer is needed.
"""
from collections import Counter
from itertools import combinations_with_replacement, product
from pathlib import Path

V = range(33)
STEPS = (1, 2, 4, 8, 15)
DEN = 100000
BOUND = 3925
DENSITY = 15910


def edge_set():
    edges = {(16 + i, 32) for i in range(16)}
    for i, s in product(range(16), STEPS):
        edges.add(tuple(sorted((i, i ^ s))))
        edges.add((i ^ s, 16 + i))
    assert len(edges) == 136
    return edges


def generators(edges):
    """A translation and adjacent transpositions of the five steps."""
    maps = [[i ^ 1 for i in range(16)]]
    for j in range(4):
        a = list(STEPS)
        a[j], a[j + 1] = a[j + 1], a[j]
        p = []
        for i in range(16):
            y = 0
            for b in range(4):
                if i >> b & 1:
                    y ^= a[b]
            p.append(y)
        maps.append(p)
    for p in maps:
        perm = p + [i + 16 for i in p] + [32]
        assert sorted(perm) == list(V)
        assert {tuple(sorted((perm[i], perm[j]))) for i, j in edges} == edges
        yield perm


def square(coefficients):
    """Coefficients of (sum_i a_i x_i)^2."""
    assert len(coefficients) == len(V)
    for i, j in combinations_with_replacement(V, 2):
        c = coefficients[i] * coefficients[j]
        if c:
            yield (i, j), c if i == j else 2*c


def expand(edges, lines):
    # Ordinary monomials use four sorted vertices. Mixed monomials
    # use a sorted vertex pair followed by the marked edge.
    ordinary, mixed = Counter(), Counter()
    density, total = Counter(), Counter()
    counts = Counter()
    for line in lines:
        kind, *fields = line.split()
        counts[kind] += 1
        a = list(map(int, fields))
        if kind == 'H':
            for pair, c in square(a):
                density[pair] += c
            continue
        if kind in ('C', 'A'):
            if kind == 'C':
                i, j, mask, weight = a
                assert 0 <= i <= j < 33 and weight > 0
                terms = [((i, j), weight)]
            else:
                mask, *coefficients = a
                terms = square(coefficients)
            assert 0 <= mask < 1 << 33
            mono = [(u, v) for u, v in edges if ((mask >> u) ^ (mask >> v)) & 1 == 0]
            for pair, c in terms:
                total[pair] -= BOUND * c
                for e in mono:
                    mixed[pair + e] += DEN * c
            continue
        i, j, *rest = a
        assert 0 <= i <= j < 33
        if kind == 'D':
            weight, = rest
            assert weight > 0
            density[i, j] += weight
        elif kind == 'Q':
            for pair, c in square(rest):
                ordinary[tuple(sorted((i, j) + pair))] += DEN*c
        else:
            assert kind in ('L', 'U') and (i, j) in edges
            for pair, c in square(rest):
                if kind == 'U':
                    ordinary[tuple(sorted((i, j) + pair))] += DEN*c
                    c = -c
                mixed[pair + (i, j)] += DEN*c
    for pair, c in density.items():
        total[pair] += DENSITY * c
        for edge in edges:
            mixed[pair + edge] -= DEN*c
    for pair, c in total.items():
        for other, w in square([1] * len(V)):
            ordinary[tuple(sorted(pair + other))] += w*c
    return ordinary, mixed, counts


def orbit_map(keys, perms, marked):
    index = {}
    for key in keys:
        if key in index:
            continue
        index[key] = key
        pending = [key]
        while pending:
            a, b, c, d = pending.pop()
            for p in perms:
                if marked:
                    image = tuple(sorted((p[a], p[b])) + sorted((p[c], p[d])))
                else:
                    image = tuple(sorted((p[a], p[b], p[c], p[d])))
                if image not in index:
                    index[image] = key
                    pending.append(image)
                else:
                    assert index[image] == key
    return index


def verify(lines):
    edges = edge_set()
    perms = list(generators(edges))
    ordinary, mixed, counts = expand(edges, lines)
    q = orbit_map(combinations_with_replacement(V, 4), perms, False)
    m = orbit_map((p + e for p in combinations_with_replacement(V, 2)
                   for e in sorted(edges)), perms, True)
    assert len(q) == 58905 and len(m) == 76296
    assert len(set(q.values())) == 189 and len(set(m.values())) == 185
    sums = Counter()
    for key, orbit in q.items():
        sums[orbit] += ordinary[key]
    coefficients = Counter()
    for key, orbit in m.items():
        coefficients[orbit] += mixed[key]
    # Average first. Only a positive orbit sum needs the upper capacity.
    for orbit, c in coefficients.items():
        sums[q[tuple(sorted(orbit))]] += max(0, c)
    assert max(sums.values()) < 0
    print(dict(counts))
    print(len(coefficients), 'mixed orbits,', len(sums), 'ordinary orbits')
    print('Largest adjusted coefficient sum', max(sums.values()))


def cut_masks(lines, edges):
    """Close the proposed colorings under the same five permutations."""
    masks = set()
    for line in lines:
        fields = line.split()
        if fields[0] in ('C', 'A'):
            masks.add(int(fields[3 if fields[0] == 'C' else 1]))
    perms = list(generators(edges))
    pending = list(masks)
    while pending:
        old = pending.pop()
        for p in perms:
            new = sum(((old >> i) & 1) << p[i] for i in V)
            if new not in masks:
                masks.add(new)
                pending.append(new)
    return masks


def model_cut(sizes, capacities):
    """Find a cut of the covered edges, given 33 sizes and integer counts.

    Keys are pairs (i, j) with i < j. Omitted edges have capacity zero.
    The caller restores the cost of edges outside the model.
    """
    edges = edge_set()
    assert len(sizes) == 33 and min(sizes) >= 0
    assert capacities.keys() <= edges
    assert all(0 <= c <= sizes[i]*sizes[j] for (i, j), c in capacities.items())
    n = sum(sizes)
    assert n > 0 and DEN * sum(capacities.values()) <= DENSITY * n*n
    lines = Path(__file__).with_name('mycielski_cuts.txt').read_text().splitlines()
    def score(mask):
        return sum(c for (i, j), c in capacities.items()
                   if ((mask >> i) ^ (mask >> j)) & 1 == 0)
    cost, mask = min((score(m), m) for m in cut_masks(lines, edges))
    assert DEN * cost < BOUND * n*n
    return cost, mask


def original_sets():
    """One representative per orbit of subsets of the sixteen originals."""
    perms = list(generators(edge_set()))
    seen = set()
    for first in range(1 << 16):
        if first in seen:
            continue
        seen.add(first)
        pending = [first]
        while pending:
            old = pending.pop()
            for p in perms:
                new = sum(((old >> i) & 1) << p[i] for i in range(16))
                if new not in seen:
                    seen.add(new)
                    pending.append(new)
        yield first


def second_lift_minimum():
    """The first apex is blue. A first shadow can affect six new shadows."""
    neighborhoods = [sum(1 << (i ^ s) for s in STEPS) for i in range(16)]
    tests, roots = 0, 0
    best = None
    for old in original_sets():
        roots += 1
        r = [(old & m).bit_count() for m in neighborhoods]
        mono = 40 - sum(5 - v for i, v in enumerate(r) if old >> i & 1)
        # Cost(red) - cost(blue) at a first shadow is 3*(14*r_i - 55).
        # Each of six affected new shadows can change its cost by at most 3.
        red = sum(1 << i for i, v in enumerate(r) if v <= 3)
        free = sum(1 << i for i, v in enumerate(r) if v == 4)
        sub = free
        while True:
            shadow = red | sub
            first = 49*mono + 3*sum(7*v if shadow >> i & 1 else 55 - 7*v
                                   for i, v in enumerate(r))
            t = [(shadow & m).bit_count() for m in neighborhoods]
            for apex in (0, 1):
                tests += 1
                def cost(d, total):
                    return min(d + apex, total + 1 - d - apex)
                a = sum(cost(7*v + 3*w, 50) for v, w in zip(r, t))
                b = sum(cost(7*v, 55) for v in r)
                c = cost(3*shadow.bit_count(), 48)
                result = first + a + b + c, old, shadow, apex, first, a, b, c
                if best is None or result < best:
                    best = result
            if not sub:
                break
            sub = (sub - 1) & free
    assert (roots, tests) == (151, 26820)
    assert best == (1661, 5761, 65279, 0, 1215, 281, 161, 4)
    print(roots, 'subset orbits,', tests, 'extensions, minimum', best[0])
    return best[0]


def example():
    """Second lift. Each new shadow goes in its original's part."""
    old = [7]*16 + [3]*16 + [20]
    sizes = [d + 1 for d in old]
    sizes[32] += 1  # place the new apex arbitrarily, charging its 33 edges
    counts = {(i, j): old[i]*old[j] + old[i] + old[j] for i, j in edge_set()}
    n, m = sum(sizes), sum(counts.values()) + 33
    assert (n, m) == (214, 6361)
    assert 4000*33 <= 3*n*n and 20000*m <= 3197*n*n
    cost, mask = model_cut(sizes, counts)
    assert (cost, mask) == (1648, 2147444865)
    extra = min(mask.bit_count(), 33 - mask.bit_count())
    assert extra == 13 and 25*(cost + extra) < n*n
    print(n, 'vertices,', m, 'edges,', cost + extra, 'monochromatic')
    assert second_lift_minimum() == cost + extra


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions must be enabled.')
    verify(Path(__file__).with_name('mycielski_cuts.txt').read_text().splitlines())
    example()
