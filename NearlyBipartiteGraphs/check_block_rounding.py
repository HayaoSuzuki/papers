"""Exact checks for the local rounding bounds in Section 5.

Run with Python 3.10 or later. No external packages are needed.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations

from check_circulants import S40, S55, counts, require, triangle_free


# Each positive coefficient is the multiplicity of a coloring before
# taking all cyclic shifts. The masks are in the order of the paper.
CUTS40 = (
    (490, 0x2AAAA55555), (441, 0x2AAD52AD55), (775, 0x15CE338CE3),
    (245, 0x4AD52ACAB5), (364, 0xCCB32CD532),
)
CUTS55 = (
    (23075, 0x15555555555555), (20275, 0x152A952AD56AD5),
    (32656, 0x3A2E0F87C3E1F), (6294, 0x2555556AAD5555),
    (3459, 0x68BA345D1726C5), (21506, 0x1AAB55A552A955),
)


def translates(n, steps, cuts, expected):
    triangle_free(n, steps)
    same = [0]*len(steps)
    weight = 0
    for copies, mask in cuts:
        require(copies > 0 and 0 <= mask < 1 << n, "invalid cut")
        weight += copies
        for i, count in enumerate(counts(n, steps, mask)):
            same[i] += copies * count
    rate = max(Q(c, n*weight) for c in same)
    require(rate == expected, "worst edge")
    require(Q(len(steps), n)*rate < Q(1, 25), "uniform cost")
    print(f"F{n}: {same} / {n*weight}, maximum {rate}, density limit {2/(25*rate)}")


def two_pivots():
    """The two triples of leaves use the same two centers, 0 and 1."""
    lengths = {}
    load = Counter()
    for start in (2, 5):
        leaves = range(start, start+3)
        for i, j in combinations(leaves, 2):
            lengths[i, j] = 3
            for root in (0, 1):
                for v in (i, j):
                    lengths[root, v] = 2 if root == 1 and start == 5 else 1
                cycle = [(root, i), (root, j), (i, j)]
                require(sum(lengths[e] for e in cycle) in (5, 7), "lift parity")
                load.update(cycle)
    # Internal path vertices have degree two. A shorter odd cycle
    # would be a triangle on original vertices using unit paths only.
    for triple in combinations(range(8), 3):
        require(not all(lengths.get(e) == 1 for e in combinations(triple, 2)),
                "triangle")
    require(len(lengths) == 18 and load == Counter(dict.fromkeys(lengths, 2)),
            "pack half a unit on each circuit")
    require(8 + sum(d-1 for d in lengths.values()) == 23, "subdivision order")
    # Each path costs exactly one edge if its endpoint parity fails.
    best = {}
    for mask in range(1 << 7):
        def color(i):
            return (mask >> i) & 1

        cost = sum((color(i) ^ color(j)) != d % 2 for (i, j), d in lengths.items())
        key = color(0) ^ color(1)
        best[key] = min(cost, best.get(key, cost))
    require(best == {0: 7, 1: 7}, "minimum at fixed relative parity")
    print("Two centers: 23 vertices, 12 cycles, packing 6, minimum 7 at either parity")


if __name__ == "__main__":
    two_pivots()
    translates(40, S40, CUTS40, Q(659, 2315))
    translates(55, S55, CUTS55, Q(30683, 107265))
