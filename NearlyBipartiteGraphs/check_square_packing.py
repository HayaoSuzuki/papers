"""Five-vertex tests for the power bounds in ErdosConjecture.tex and SquarePacking.tex.

For each of the ten vertex pairs choose absence, equality, or inequality.
Switching the names of the colors at a vertex preserves all quantities.
No external LP solver or floating-point arithmetic is used.
"""

from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations

N = 5
PAIRS = list(combinations(range(N), 2))
BITS = [1 << i for i in range(len(PAIRS))]
MASK = sum(BITS)
CUTS = [
    sum(bit for bit, (u, v) in zip(BITS, PAIRS)
        if ((colors >> u) ^ (colors >> v)) & 1)
    for colors in range(1 << (N - 1))
]
# On at most five vertices a nonempty even subgraph of maximum
# degree two consists of exactly one simple cycle.
CYCLES = [
    edges for edges in range(1, MASK + 1)
    if all(sum(1 for bit, pair in zip(BITS, PAIRS)
               if edges & bit and u in pair) in (0, 2) for u in range(N))
]


def packing(cycles, capacities):
    """Maximize the sum of cycle weights by rational simplex with slacks."""
    m = len(cycles)
    if not m:
        return Q(0)
    incidence = [[int(bool(c & b)) for c in cycles] for b in BITS]
    rows = [
        list(map(Q, row + [int(i == j) for j in range(len(BITS))] + [capacities[i]]))
        for i, row in enumerate(incidence)
    ]
    obj = [Q(-1)] * m + [Q(0)] * (len(BITS) + 1)
    basic = list(range(m, m + len(BITS)))
    while any(x < 0 for x in obj[:-1]):
        col = next(j for j, x in enumerate(obj) if x < 0)
        _, _, k = min((row[-1] / row[col], basic[i], i)
                      for i, row in enumerate(rows) if row[col] > 0)
        pivot = [x / rows[k][col] for x in rows[k]]
        for row in [*rows, obj]:
            q = row[col]
            if q:
                row[:] = [x - q * y for x, y in zip(row, pivot)]
        rows[k] = pivot
        basic[k] = col
    # Verify both certificates independently of the pivot choices.
    primal = [Q(0)] * m
    for idx, row in zip(basic, rows):
        if idx < m:
            primal[idx] = row[-1]
    dual = obj[m:-1]
    assert min(primal + dual) >= 0
    for i, bit in enumerate(BITS):
        assert sum(x for c, x in zip(cycles, primal) if c & bit) <= capacities[i]
    for c in cycles:
        assert sum(y for b, y in zip(BITS, dual) if c & b) >= 1
    assert sum(primal) == sum(y * p for y, p in zip(dual, capacities)) == obj[-1]
    return obj[-1]


@lru_cache(maxsize=None)
def rounded_cost(p, value, num, den):
    """Round (p/value)**(num/den) up on a rational grid, using only integers."""
    scale = 2**24
    if p > value:
        return scale + 1  # sufficient to disqualify this coloring
    lo, hi = 0, scale
    target = (p * value.denominator)**num * scale**den
    factor = value.numerator**num
    while lo < hi:
        mid = (lo + hi) // 2
        if mid**den * factor >= target:
            hi = mid
        else:
            lo = mid + 1
    ratio = (Q(p) / value)**num
    assert Q(lo - 1, scale)**den < ratio <= Q(lo, scale)**den
    return lo


def costs(edges, different, capacities):
    cycles = [c for c in CYCLES if c & edges == c and (c & different).bit_count() % 2]
    beta = min(sum(p*p for b, p in zip(BITS, capacities) if b & (cut ^ different) & edges)
               for cut in CUTS)
    value = packing(cycles, capacities)
    if not value:
        assert beta == 0
        return beta, value
    for num, den in ((41, 21), (13, 7)):
        upper = min(sum(rounded_cost(p, value, num, den)
                        for b, p in zip(BITS, capacities) if b & (cut ^ different) & edges)
                    for cut in CUTS)
        assert upper <= 2**24, (edges, different, capacities, value, num, den, upper)
    return beta, value


def four_point_equality():
    """Realize the exceptional four crossings in the signed metric of Section 4."""
    o, a, b, d, e = range(5)

    def edge(i, j):
        return BITS[PAIRS.index(tuple(sorted((i, j))))]

    def walk(*vertices):
        return sum(edge(i, j) for i, j in zip(vertices, vertices[1:]))

    oa, ob, oe, ab, ad, bd, de = (edge(o, a), edge(o, b), edge(o, e),
                                 edge(a, b), edge(a, d), edge(b, d), edge(d, e))
    length = {oa: 3, ob: 3, oe: 3, ab: 14, ad: 3, bd: 3, de: 11}
    cap = {oa: 2, ob: 1, oe: 1, ab: 2, ad: 2, bd: 1, de: 1}
    flow = (walk(o, a, b, o), walk(o, a, d, e, o), walk(a, b, d, a))
    odd = [c for c in CYCLES if not c & ~sum(length) and (c & (ab | de)).bit_count() == 1]
    assert all(c in odd for c in flow)
    for c in odd:
        size = sum(w for bit, w in length.items() if c & bit)
        assert size >= 20 and (c not in flow or size == 20)
    for bit in length:
        assert cap[bit] == sum(bool(c & bit) for c in flow)
    assert cap[oa] == max(cap.values())
    dist = [0, 100, 100, 100, 100]
    for _ in range(N - 1):
        for (i, j), bit in zip(PAIRS, BITS):
            if bit in length:
                dist[i] = min(dist[i], dist[j] + length[bit])
                dist[j] = min(dist[j], dist[i] + length[bit])
    cuts = []
    for (i, j), bit in zip(PAIRS, BITS):
        if bit in length:
            assert 4 not in (dist[i], dist[j])
            peak = dist[i] + dist[j] + length[bit]
            assert peak != 8
            if peak > 8:
                cuts.extend([bit] * ((dist[i] < 4) + (dist[j] < 4)))
    marked = [bit for bit in cuts if bit & flow[-1]]
    assert sorted(marked) == sorted([ab, ab, ad, bd])
    v = Q(sum(cap[bit] for bit in cuts), 6)
    assert Q(sum(cap[bit] for bit in marked), 3) == v + 1 == Q(7, 3)
    print("Four cut points: capacity 7/3 = v+1, with an exceptional cycle.")


def main():
    assert __debug__, "Run without -O"
    assert len(CYCLES) == 37
    four_point_equality()
    unit = [1] * len(BITS)
    other = [1 + (3 * i) % 7 for i in range(len(BITS))]
    total = reps = nonzero = gap = 0
    for edges in range(MASK + 1):
        seen = set()
        for signs in range(edges + 1):
            if signs & ~edges or signs in seen:
                continue
            orbit = {(signs ^ cut) & edges for cut in CUTS}
            assert not (seen & orbit)
            seen.update(orbit)
            total += len(orbit)
            reps += 1
            for p in (unit, other):
                beta, value = costs(edges, signs, p)
                assert beta <= value**2, (edges, signs, p, beta, value)
                if p is unit:
                    nonzero += int(beta > 0)
                    gap += int(beta > value)
    assert total == 3**10
    print(f"{total} signed graphs, {reps} switching representatives, two capacity vectors")
    print("Verified exponents 2, 41/21 and 13/7")
    print(f"Unit capacities: {nonzero} inconsistent representatives, {gap} strict LP gaps")
    pentagon = sum(b for b, (u, v) in zip(BITS, PAIRS) if v-u in (1, 4))
    assert costs(pentagon, pentagon, unit) == (1, 1)
    assert costs(MASK, MASK, unit) == (4, Q(10, 3))
    print("C5: B = P = 1. K5: B = 4, P = 10/3.")
    # Test the loss at the uncompressed blow-up, using all two-colorings.
    edges = [(2*i+a, 2*((i+1) % 5)+b) for i in range(5) for a in range(2) for b in range(2)]
    beta = min(sum((((c >> i) ^ (c >> j)) & 1) == 0 for i, j in edges) for c in range(512))
    assert beta == 4
    print("C5[2]: B = 4. The uncompressed squared LP bound is 16, the compressed one is 4.")


if __name__ == "__main__":
    main()
