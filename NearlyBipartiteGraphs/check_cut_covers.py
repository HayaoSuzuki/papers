"""Verify fractional cut covers for all triangle-free supports up to order 17.

Run search_bipartization.cpp with arguments 5 17 supports.txt, then pipe
supports.txt through find_cut_covers.cpp to bases.txt. Run this script
with arguments supports.txt bases.txt. No floating-point LP result is trusted.
"""
from collections import Counter
from itertools import zip_longest
import sys


COUNTS = {5: 1, 8: 1, 9: 1, 10: 2, 11: 4, 12: 8, 13: 24, 14: 91,
          15: 441, 16: 2728, 17: 22078}
# Upper triangle in column order. The costs correspond to the 1 bits.
EXCEPTION = ("00000101000000000000100000100000001010000000010000001100001100111001"
             "10000111000010101001100010101000110001010110010000001101001100000000")
COSTS = (5, 6, 4, 4, 4, 4, 4, 2, 2, 5, 6, 2, 2, 3, 5, 4, 4, 4, 1, 5,
         4, 4, 1, 4, 5, 4, 4, 1, 4, 4, 4, 4, 4, 0, 4, 4, 4, 4, 0)
# Each comparison is encoded as (i,j,left,right),
# meaning left*x_i <= right*x_j.
REGIONS = ((), ((10, 9, 1, 1),), ((10, 9, 1, 2), (9, 10, 1, 1)),
           ((9, 10, 2, 1),))


def require(test, reason):
    if not test:
        raise ArithmeticError(reason)


def check_graph(n, edges):
    """In a maximal triangle-free graph, precisely the nonedges have a common neighbor."""
    neighbors = [0]*n
    for i, j in edges:
        neighbors[i] |= 1 << j
        neighbors[j] |= 1 << i
    require(len(set(neighbors)) == n, "twin vertices")
    for j in range(n):
        for i in range(j):
            adjacent = bool(neighbors[j] & (1 << i))
            common = bool(neighbors[i] & neighbors[j])
            require(adjacent != common, "triangle or addable edge")


def check_obstruction(edges):
    """Exclude a single weight-independent distribution on the exceptional graph."""
    require(len(edges) == len(COSTS) and sum(COSTS) == 139, "invalid edge costs")
    # Fix the color of vertex 16 by complementing the coloring if needed.
    best = min(sum(w for w, (i, j) in zip(COSTS, edges)
                   if ((c >> i) ^ (c >> j)) & 1 == 0)
               for c in range(1 << 16))
    require(best == 35 and 4*best > sum(COSTS), "missing obstruction")


def coefficients(matrix):
    """Reconstruct nonnegative integer multipliers by fraction-free elimination.

    The result need only be proportional to the solution with unit RHS.
    The caller checks every original inequality with these integers.
    """
    n = len(matrix)
    previous = 1
    for i in range(n):
        r = next(j for j in range(i, n) if matrix[j][i])
        matrix[i], matrix[r] = matrix[r], matrix[i]
        pivot = matrix[i]
        q = pivot[i]
        tail = pivot[i+1:]
        for j in range(i+1, n):
            row = matrix[j]
            b = row[i]
            if b or q != previous:
                row[i+1:] = [(x*q-b*y)//previous for x, y in zip(row[i+1:], tail)]
        previous = q
    scale = abs(previous)
    result = [0]*n
    for i in reversed(range(n)):
        row = matrix[i]
        numerator = row[n]*scale - sum(row[j]*result[j] for j in range(i+1, n))
        result[i], rem = divmod(numerator, row[i])
        require(not rem and result[i] >= 0, "invalid multiplier")
    return result


def verify(n, edges, fields, region):
    tight, *codes = map(int, fields.split())
    m = len(edges)
    require(0 < tight < 1 << m and tight.bit_count() == len(codes), "basis size")
    columns = []
    for code in codes:
        if code >= 0:
            require(code < 1 << n, "invalid coloring")
            columns.append([int(((code >> i) ^ (code >> j)) & 1 == 0) for i, j in edges])
        else:
            # This column has nonnegative inner product with the edge
            # capacities on this region, so adding it can only raise cost.
            index, k = divmod(-1-code, n)
            i, j, left, right = REGIONS[region][index]
            col = [0]*m
            col[edges.index(tuple(sorted((i, k))))] = -left
            col[edges.index(tuple(sorted((j, k))))] = right
            columns.append(col)
    rows = list(zip(*columns))
    weights = coefficients([list(row)+[1] for i, row in enumerate(rows) if tight >> i & 1])
    total = sum(w for w, c in zip(weights, codes) if c >= 0)
    require(total > 0, "empty cut distribution")
    for row in rows:
        load = sum(a*w for a, w in zip(row, weights))
        require(4*load <= total, "edge load exceeds one quarter")


def check(supports, bases):
    seen = set()
    counts = Counter()
    regional = 0
    require(next(supports).split() == ["2", "0", "1"], "missing bipartite support")
    for line, cert in zip_longest(supports, bases):
        require(line and cert, "support/certificate count mismatch")
        order, _, key = line.split()
        n = int(order)
        require(n in COUNTS and len(key) == n*(n-1)//2 and set(key) == {"0", "1"},
                "invalid support")
        require(key not in seen, "duplicate support")
        seen.add(key)
        counts[n] += 1
        edges = [(i, j) for j in range(n) for i in range(j) if key[j*(j-1)//2+i] == "1"]
        check_graph(n, edges)
        graph, fields = cert.split(maxsplit=1)
        require(graph == key, "wrong support")
        if fields.startswith("|"):
            parts = fields.split("|")[1:]
            require(key == EXCEPTION and len(parts) == 3, "unexpected regional cover")
            check_obstruction(edges)
            for r, part in enumerate(parts, 1):
                verify(n, edges, part, r)
            regional += 1
        else:
            verify(n, edges, fields, 0)
    require(counts == COUNTS, "incorrect enumeration counts")
    require(regional == 1, "missing exceptional graph")
    print(f"{len(seen)} supports, {regional} with three regions, all B_x <= M/4")
    print("Exceptional graph with independent edge costs: minimum 35 of 139")


if __name__ == "__main__":
    with open(sys.argv[1]) as supports, open(sys.argv[2]) as bases:
        check(supports, bases)
