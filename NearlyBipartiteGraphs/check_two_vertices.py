"""Check both four-cut models after removing two vertices.

The proof uses integer coefficients and the full group of 3840 specified
permutations. The two examples use the neighborhood flow on the original
graphs. Run with Python 3.10 or later, with assertions enabled.
"""

from array import array
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations, product
from pathlib import Path

from check_common_cuts import extend_cut
from check_mycielski_cuts import STEPS, original_sets

DEN = 100000
PARAMETERS = {"E": (3850, 15835), "I": (3925, 15910)}
LIMIT = DEN // 25


def graph(mode):
    """The low four bits give the Clebsch vertex. High bits mark adjacency."""
    assert mode in ("E", "I")
    a = 48 if mode == "E" else 64
    n = a + 2
    links = {
        (i, j)
        for i, j in combinations(range(a), 2)
        if (i & j) >> 4 == 0 and ((i % 16) ^ (j % 16)) in STEPS
    }
    for i, j in product(range(a), range(2)):
        if i & (16 << j):
            links.add((i, a + j))
    if mode == "E":
        links.add((a, a + 1))
    assert len(links) == (313 if mode == "E" else 424)
    neighbors = [set() for _ in range(n)]
    for i, j in links:
        neighbors[i].add(j)
        neighbors[j].add(i)
    assert all(neighbors[i].isdisjoint(neighbors[j]) for i, j in links)
    return n, sorted(links)


def symmetries(n):
    for steps in permutations(STEPS):
        lut = [0]
        for d in steps[:4]:
            lut += [i ^ d for i in lut]
        assert sorted(lut) == list(range(16))
        for swap, b in product([False, True], range(16)):
            layer = [0, 32, 16, 48] if swap else [0, 16, 32, 48]
            q = [layer[i // 16] + (lut[i % 16] ^ b) for i in range(n - 2)]
            q += [n - 1, n - 2] if swap else [n - 2, n - 1]
            yield q


def orbits(n, pairs, edges, index):
    # The action on unordered pairs determines both kinds of orbits.
    group = list(symmetries(n))
    assert len(group) == len(set(map(tuple, group))) == 3840
    # Every permutation preserves adjacency. An image missing from
    # edge_pos would fail the lookup below.
    assert all(sorted(q) == list(range(n)) for q in group)
    edge_pos = {index[i][j]: k for k, (i, j) in enumerate(edges)}
    action = [array("H", (index[q[i]][q[j]] for q in group)) for i, j in pairs]
    link = [array("H", (edge_pos[p] for p in action[index[i][j]])) for i, j in edges]
    nil = 65535
    ordinary = [array("H", [nil]) * len(pairs) for p in pairs]
    count = 0
    # An ordinary monomial may have three different factorizations
    # as the product of two pairs. Include every pairing and its reverse.
    for i, j, k, l in combinations_with_replacement(range(n), 4):
        if ordinary[index[i][j]][index[k][l]] != nil:
            continue
        for x, y, z in ((j, k, l), (k, j, l), (l, j, k)):
            for p, q in zip(action[index[i][x]], action[index[y][z]]):
                ordinary[p][q] = ordinary[q][p] = count
        count += 1
    assert all(nil not in row for row in ordinary)
    # Place the image of each mixed orbit in the ordinary table.
    mixed = [array("H", [nil]) * len(edges) for p in pairs]
    target = []
    for p in range(len(pairs)):
        for e, (i, j) in enumerate(edges):
            if mixed[p][e] != nil:
                continue
            num = len(target)
            target.append(ordinary[p][index[i][j]])
            for u, v in zip(action[p], link[e]):
                mixed[u][v] = num
    assert (count, len(target)) == ((447, 496) if n == 50 else (1174, 1168))
    return ordinary, mixed, target, count


def verify(header, rows):
    mode, lower, upper = header.split()
    lower, upper = int(lower), int(upper)
    assert (lower, upper) == PARAMETERS[mode] and upper - lower == 11985
    n, edges = graph(mode)
    pairs = list(combinations_with_replacement(range(n), 2))
    pos = [[0] * n for _ in range(n)]
    for k, (i, j) in enumerate(pairs):
        pos[i][j] = pos[j][i] = k

    def pair(i, j):
        assert 0 <= i < n and 0 <= j < n
        return pos[i][j]

    edge = {e: k for k, e in enumerate(edges)}
    ordinary, mixed, target, count = orbits(n, pairs, edges, pos)
    print(
        mode,
        n,
        "vertices",
        len(edges),
        "edges",
        count,
        "ordinary and",
        len(target),
        "mixed orbits",
    )
    pure = [0] * count
    other = [0] * len(target)
    # Accumulate the coefficient of each pair multiplying s^2.
    bulk = [0] * len(pairs)

    def square(v):
        assert len(v) == n
        return [
            (k, v[i] * v[j] * (1 if i == j else 2))
            for k, (i, j) in enumerate(pairs)
            if v[i] and v[j]
        ]

    def use(mask, vl):
        density = mask is None
        if not density:
            assert 0 <= mask < 1 << n
        ids = [
            e
            for e, (i, j) in enumerate(edges)
            if density or ((mask >> i) ^ (mask >> j)) & 1 == 0
        ]
        for p, w in vl:
            bulk[p] += (upper if density else -lower) * w
            coef = (-DEN if density else DEN) * w
            mp = mixed[p]
            for e in ids:
                other[mp[e]] += coef

    def weighted(tag, i, j, vl):
        if tag in ("Q", "U", "K", "T"):
            r = ordinary[pair(i, j)]
            for p, w in vl:
                pure[r[p]] += w
        if tag in ("L", "U", "J", "K"):
            e = edge[i, j]
            sign = 1 if tag in ("L", "J") else -1
            for p, w in vl:
                other[mixed[p][e]] += sign * w

    cnt = Counter()
    for row in rows:
        tag, *z = row.split()
        z = list(map(int, z))
        cnt[tag] += 1
        if tag in ("C", "D"):
            i, j, *m, w = z
            assert w > 0 and len(m) == int(tag == "C")
            use(m[0] if m else None, [(pair(i, j), w)])
        elif tag == "A":
            use(z[0], square(z[1:]))
        elif tag == "H":
            use(None, square(z))
        elif tag in ("Q", "L", "U"):
            weighted(tag, z[0], z[1], [(p, DEN * w) for p, w in square(z[2:])])
        elif tag in ("T", "J", "K"):
            # The group interchanges the two exceptional vertices.
            # z_k (s/25 - z_last) is nonnegative on each input.
            i, j, k, w = z
            assert w > 0
            vl = [(pair(k, t), w * (LIMIT - DEN * int(t == n - 1))) for t in range(n)]
            weighted(tag, i, j, vl)
        else:
            raise ValueError(tag)
    factors = [1 if i == j else 2 for i, j in pairs]
    for v, ids in zip(bulk, ordinary):
        if v:
            for mult, o in zip(factors, ids):
                pure[o] += mult * v
    for v, o in zip(other, target):
        pure[o] += max(0, v)
    print("adjusted max", max(pure), dict(sorted(cnt.items())))
    assert max(pure) < 0


def adjacency(n, edges):
    neighbors = [set() for _ in range(n)]
    for i, j in edges:
        neighbors[i].add(j)
        neighbors[j].add(i)
    return neighbors


def template_minimum(mode, weights):
    """Return the exact minimum and a set of red parts for a full blow-up.

    The given weights are for individual parts. The original sixteen parts
    use masks 0 through 65535. For equal weights within each of the layers,
    representatives of the 151 mask orbits suffice.
    """
    n, edges = graph(mode)
    assert len(weights) == n and min(weights) >= 0
    adj = adjacency(n, edges)
    u, v = n - 2, n - 1
    assert set(range(n)) - (adj[u] | adj[v]) == set(range(16)) | (
        {u, v} if mode == "I" else set()
    )
    symmetric = all(len(set(weights[j : j + 16])) == 1 for j in range(0, u, 16))
    masks = original_sets() if symmetric else range(1 << 16)
    best = None
    for mask in masks:
        red = {i for i in range(16) if mask >> i & 1}
        for apex in (set(), {u}, {v}, {u, v}) if mode == "I" else (set(),):
            value, side = extend_cut(adj, u, v, weights, red | apex)
            assert value == sum(
                weights[i] * weights[j] for i, j in edges if (i in side) == (j in side)
            )
            if best is None or value < best[0]:
                best = value, side
    return best


def separation():
    """No homomorphism into a 33-vertex triangle-free graph after one deletion."""
    n, edges = graph("E")
    counts = Counter()
    for deleted in edges:
        adj = adjacency(n, [e for e in edges if e != deleted])
        # Endpoints of a walk of length three cannot be identified.
        missing = 0
        for i in range(n):
            second = set().union(*(adj[j] for j in adj[i]))
            third = set().union(*(adj[j] for j in second))
            missing += sum(j not in third for j in range(i + 1, n))
        counts[missing] += 1
    assert counts == {0: 281, 1: 32}
    print("pairs without a walk of length three after one deletion", dict(counts))


def main():
    lines = Path(__file__).with_name("two_vertices.txt").read_text().splitlines()
    pivot = next(i for i, s in enumerate(lines) if s.startswith("I "))
    assert lines[0].startswith("E ")
    verify(lines[0], lines[1:pivot])
    verify(lines[pivot], lines[pivot + 1 :])
    separation()
    for mode, n, expected in [("E", 50, 72), ("I", 66, 104)]:
        value, red = template_minimum(mode, [1] * n)
        assert value == expected
        print(mode, "minimum", value, "mask", sum(1 << i for i in red))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run this checker with assertions enabled")
    main()
