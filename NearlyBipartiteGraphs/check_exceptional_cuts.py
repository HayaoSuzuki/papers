"""Exact verification for a four-cut core of mass 47/50.

Types 0..15 consist of neighbors of the sampled vertex, 16..31 of
nonneighbors. In mixed monomials index 32 distinguishes the 32 external
incidences and the edge mass inside the exceptional set.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path

from check_mycielski_cuts import STEPS, edge_set, generators, orbit_map

V = range(32)
P = range(16)
EDGES = [
    (i, j) for i, j in combinations(V, 2) if j >= 16 and ((i % 16) ^ (j % 16)) in STEPS
]
K = (32, 32)
ALL = EDGES + [(i, 32) for i in V] + [K]
PAIRS = list(combinations_with_replacement(V, 2))
UNIT = 153415050000000
T = F(3, 50)
G = 1 - T
A = T / G
B = F(3999, 100000) / G**2
D = F(463, 1000) / G
BETA = F(3, 4)
SIGNS = [1 if (i & 14).bit_count() % 2 else -1 for i in P]


def integer(q):
    w = UNIT * q
    assert isinstance(w, (int, F)) and w.denominator == 1
    return int(w)


def variance():
    """Expand the difference of the upper and lower degree moment bounds."""
    lo, hi = F(2486, 10000), F(3197, 10000)
    u, v, w = F(39, 100), -F(17, 100), F(455, 1000)
    slope = F(55, 300) + F(2, 3) * (lo + hi)
    const = F(3, 500) - F(11, 40) ** 2 / 3 - F(2, 3) * lo * hi
    return {
        "ss": const + G * u * u + T * w * w,
        "ps": 2 * G**2 * A * (slope - u) + 2 * G * u * v - 2 * T * G * w,
        "y": 2 * G**2 * (slope - 2 * u),
        "k": 2 * G**2 * slope - 4 * T * G * w / A,
        "h": G * v * v - 2 * G**2 * v * A,
        "j": -2 * G**2 * v,
    }


def expand(lines):
    ordinary, mixed = Counter(), Counter()
    bulk, marked = Counter(), Counter()

    def put(p, q, w):
        ordinary[tuple(sorted(p + q))] += w

    def add(p, w, *, ss=0, ps=0, y=0, k=0, l=0, h=0, j=0, mask=None, red=False):
        # Leave S^2 and PS unexpanded until all multipliers have been added.
        bulk[p] += w * integer(ss)
        marked[p] += w * integer(ps)
        mixed[p + K] += w * integer(k)
        for i in V:
            t = l + (h if i < 16 else 0)
            if red and mask >> i & 1:
                t += A
            mixed[p + (i, 32)] += w * integer(t)
        for e in EDGES:
            u, v = e
            t = y + (j if u < 16 else 0)
            if mask is not None and ((mask >> u) ^ (mask >> v)) & 1 == 0:
                t += 1
            mixed[p + e] += w * integer(t)

    cnt = Counter()
    for line in lines:
        tag, *z = line.split()
        z = list(map(int, z))
        cnt[tag] += 1
        if tag in ("Q", "L", "U"):
            key = z[:-32]
            r = z[-32:]
            assert len(r) == 32
            if tag == "Q":
                i, j = key
                assert i in V and j in V
            else:
                (i,) = key
                assert i in V
            for u, v in PAIRS:
                a = UNIT * r[u] * r[v] * (1 if u == v else 2)
                if not a:
                    continue
                if tag == "Q":
                    put((u, v), (i, j), a)
                else:
                    mixed[u, v, i, 32] += a if tag == "L" else -a
                    if tag == "U":
                        for j in V:
                            put((u, v), (i, j), a)
            continue
        w = z.pop()
        assert w > 0
        if tag == "T":
            assert not z
            params = variance()
            for i, j in PAIRS:
                add((i, j), w * (1 if i == j else 2), **params)
            continue
        i, j, *z = z
        assert i in V and j in V
        p = tuple(sorted((i, j)))
        if tag in ("A", "C"):
            (m,) = z
            assert 0 <= m < 2**32
            if tag == "A":
                add(p, w, ss=-B, k=1, mask=m, red=True)
            else:
                add(p, w, ss=-B, k=F(1, 2), mask=m, l=A / 2)
        elif tag == "F":
            assert i in P and j in P and not z
            m = sum(1 << u for u in V if SIGNS[u % 16] > 0)
            for u, v in product((i, i + 16), (j, j + 16)):
                p = tuple(sorted((u, v)))
                add(p, w, ss=-B, ps=A / 2, k=(1 + BETA**2) / 2, mask=m)
                for r, s in product(P, repeat=2):
                    put(
                        p,
                        (r, s),
                        -w * integer(A * BETA / (2 * D)) * SIGNS[r] * SIGNS[s],
                    )
        elif tag == "D":
            assert not z
            add(p, w, ss=F(3197, 20000) / G**2, y=-1, k=-1, l=-A)
        elif tag == "E":
            assert not z
            add(p, w, ss=A * D, l=-A, k=-2 - F(985, 10000) / T)
        else:
            raise ValueError(tag)
    for p in PAIRS:
        for i, j in PAIRS:
            d = bulk[p] * (1 if i == j else 2)
            d += marked[p] * ((i < 16) + (i != j and j < 16))
            if d:
                put(p, (i, j), d)
    return ordinary, mixed, cnt


def verify(lines):
    perms = list(generators(edge_set()))
    assert len(EDGES) == 120
    for perm in perms:
        assert {tuple(sorted((perm[i], perm[j]))) for i, j in ALL} == set(ALL)
    plain = orbit_map(combinations_with_replacement(V, 4), perms, False)
    other = orbit_map((p + e for p in PAIRS for e in ALL), perms, True)
    orig, mixed, cnt = expand(lines)
    assert orig.keys() <= plain.keys() and mixed.keys() <= other.keys()
    sums = Counter()
    coeff = Counter()
    for key, q in plain.items():
        sums[q] += orig[key]
    for key, q in other.items():
        coeff[q] += mixed[key]
    kinds = Counter("K" if k[2] == 32 else "h" if k[3] == 32 else "y" for k in coeff)
    assert len(sums) == 145 and kinds == {"K": 9, "h": 68, "y": 126}
    # The upper capacities are x_u x_v, x_u S and S^2 respectively.
    for (i, j, u, v), c in coeff.items():
        if c <= 0:
            continue
        if v < 32:
            terms = [(u, v)]
        elif u < 32:
            terms = product([u], V)
        else:
            terms = product(V, repeat=2)
        for r, s in terms:
            sums[plain[tuple(sorted((i, j, r, s)))]] += c
    print(dict(cnt))
    print(len(sums), "ordinary orbits, mixed orbits", dict(kinds))
    print("largest adjusted sum", max(sums.values()))
    assert max(sums.values()) < 0


def example():
    """Check the structural facts and minimize over the 19-part example."""
    neighbors = [{i ^ step for step in STEPS} for i in P]
    for i, j in combinations(P, 2):
        assert any(neighbors[k] & neighbors[j] for k in neighbors[i])
        assert len(neighbors[i] & neighbors[j]) == (0 if j in neighbors[i] else 2)
    independent_fives = {
        frozenset(s)
        for s in combinations(P, 5)
        if all(j not in neighbors[i] for i, j in combinations(s, 2))
    }
    assert independent_fives == set(map(frozenset, neighbors))
    sets = ({0, 3, 5, 6}, {1, 2, 8, 11}, {4, 7, 9, 10})
    assert len(set.union(*sets)) == 12
    for s in sets:
        assert all(neighbors[i].isdisjoint(s) for i in s)
        assert not any(s <= n for n in neighbors)
    sizes = [3] * 15 + [2]
    links = [
        (i, j, sizes[i] * sizes[j]) for i, j in combinations(P, 2) if j in neighbors[i]
    ]
    assert sum(w for _, _, w in links) + 3 * 12 + 2 == 383
    best = None
    # Complementation allows fixing the color of part 15.
    for mask in range(1 << 15):
        color = [(mask >> i) & 1 for i in P]
        base = sum(w for i, j, w in links if color[i] == color[j])
        if best is not None and base >= best[0]:
            continue
        red = [sum(sizes[i] * color[i] for i in s) for s in sets]
        for bits in product((0, 1), repeat=3):
            cost = base + sum(
                d if c else 12 - d for d, c in zip(red, bits, strict=True)
            )
            cost += (bits[0] == bits[1]) + (bits[1] == bits[2])
            if best is None or cost < best[0]:
                best = cost, mask, bits
    assert best == (75, 26265, (0, 1, 0))
    print("minimum for the 19 parts", best)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    verify(Path(__file__).with_name("exceptional_cuts.txt").read_text().splitlines())
    example()
