"""Exact odd-cycle packing and cut checks for small weighted graphs."""
from fractions import Fraction as Q
from itertools import combinations
from math import comb
import argparse
import subprocess


def induced_cycles(n, edges):
    """Every odd cycle with a chord contains a shorter odd cycle."""
    adj = [set() for _ in range(n)]
    index = {}
    for i, (a, b) in enumerate(edges):
        index[a, b] = index[b, a] = i
        adj[a].add(b)
        adj[b].add(a)

    def visit(path):
        root, last = path[0], path[-1]
        if len(path) > 2 and root in adj[last]:
            if len(path) % 2 and path[1] < last:
                yield tuple(index[path[i-1], v] for i, v in enumerate(path))
            return
        for v in sorted(adj[last]):
            if v > root and v not in path and adj[v].isdisjoint(path[1:-1]):
                yield from visit(path+[v])

    for root in range(n):
        yield from visit([root])


def shortest_odd_walk(edges, lengths):
    """A path from (v,0) to (v,1) is an odd closed walk, including any odd cycle."""
    n = max(max(e) for e in edges) + 1
    inf = sum(lengths)+1
    d = [[inf]*(2*n) for _ in range(2*n)]
    for v in range(2*n):
        d[v][v] = 0
    for (i, j), length in zip(edges, lengths):
        d[i][n+j] = d[n+j][i] = d[j][n+i] = d[n+i][j] = length
    for row in d:
        for i, other in enumerate(d):
            cost = row[i]
            if cost < inf:
                for j, x in enumerate(row):
                    if cost+x < other[j]:
                        other[j] = cost+x
    return min(d[i][i+n] for i in range(n))


def packing(edges, cycles, capacities):
    """Integer pivots on a common denominator. Check primal and dual exactly."""
    m, n = len(cycles), len(capacities)
    rows = [[int(i in c) for c in cycles] + [int(i == j) for j in range(n)] + [cost]
            for i, cost in enumerate(capacities)]
    rows.append([-1]*m+[0]*(n+1))
    basic = list(range(m, m+n))
    den = 1
    while True:
        j = next((i for i, x in enumerate(rows[-1][:-1]) if x < 0), None)
        if j is None:
            break
        _, _, k = min((Q(row[-1], row[j]), basic[i], i)
                      for i, row in enumerate(rows[:-1]) if row[j] > 0)
        pivot = rows[k]
        value = pivot[j]
        for i, row in enumerate(rows):
            if i != k and (row[j] or value != den):
                rows[i] = [(value*x - row[j]*y)//den for x, y in zip(row, pivot)]
        basic[k], den = j, value
    primal = [0]*m
    for j, row in zip(basic, rows):
        if j < m:
            primal[j] = row[-1]
    dual = rows[-1][m:-1]
    if min(primal+dual) < 0 or sum(primal) != sum(a*b for a, b in zip(capacities, dual)):
        raise ArithmeticError("duality")
    load = [0]*n
    for c, flow in zip(cycles, primal):
        if sum(dual[i] for i in c) < den:
            raise ArithmeticError("cover")
        for i in c:
            load[i] += flow
    if any(x > den*y for x, y in zip(load,capacities)):
        raise ArithmeticError("capacity")
    # A chord can be expensive. The induced cycles alone do not certify a cover.
    if shortest_odd_walk(edges, dual) < den:
        raise ArithmeticError("dual fails on an odd closed walk")
    return Q(sum(primal), den)


def cut(weights, edges):
    """Count every coloring once up to complementation, in Gray code order."""
    n = len(weights)
    adj = [[] for _ in weights]
    cost = 0
    for i, j in edges:
        w = weights[i]*weights[j]
        adj[i].append((j, w))
        adj[j].append((i, w))
        cost += w
    best = cost
    color = [False]*n
    for t in range(1, 1 << (n-1)):
        v = (t & -t).bit_length()-1
        color[v] = not color[v]
        for u, w in adj[v]:
            cost += w if color[v] == color[u] else -w
        if cost < best:
            best = cost
    return best


def groetzsch(m):
    """Five original vertices, their shadows, and the root."""
    edges = []
    for i in range(5):
        j = (i+1) % 5
        edges.extend([(i, j), (i, 5+j), (j, 5+i), (5+i, 10)])
    return [m-1]*5 + [1]*5 + [2], edges


def seventeen(which):
    forward = [
        [(9, 11, 14, 15, 16), (8, 11, 12, 13, 16), (6, 10, 14, 15, 16),
         (7, 10, 12, 13, 16), (7, 9, 13, 15, 16), (6, 8, 12, 14, 16),
         (9, 11, 13), (8, 11, 14), (10, 15), (10, 12), (11,), (), (15,), (14,)],
        [(13, 14, 15, 16), (10, 11, 12, 13), (9, 11, 12, 15, 16),
         (6, 8, 13, 14, 16), (5, 7, 13, 14, 15), (8, 9, 12, 16),
         (7, 9, 11, 15), (8, 12, 16), (11, 15), (10, 13), (14, 15, 16),
         (14,), (14,)],
    ]
    return [(u, v) for u, row in enumerate(forward[which]) for v in row]


def squares():
    ports = [(i, j) for i in range(5) for j in range(5) if i != j]
    edges = []
    for u, (i, j) in enumerate(ports):
        for v, (a, b) in enumerate(ports[:u]):
            # The two offsets are in different classes iff they are not opposites.
            if (i, j) == (b, a) or (i == a and (j+b-2*i) % 5 != 0):
                edges.append((v, u))
    return edges


def subdivision(r, g):
    n = r
    edges = []
    for i, j in combinations(range(r), 2):
        length = (g-3)//2 if i < r//2 <= j else 3
        path = [i, *range(n, n+length-1), j]
        edges.extend(zip(path, path[1:]))
        n += length-1
    return [1]*n, edges


def verify(name, weights, edges, expected):
    n = len(weights)
    if len(set(tuple(sorted(e)) for e in edges)) != len(edges) or any(i == j for i, j in edges):
        raise ValueError("not a simple graph")
    capacities = [weights[i]*weights[j] for i, j in edges]
    cycles = list(induced_cycles(n, edges))
    g = shortest_odd_walk(edges, [1]*len(edges))
    beta = cut(weights, edges)
    p = packing(edges, cycles, capacities)
    result = (g, sum(weights), sum(capacities), beta, p)
    if result != expected or beta*g*g > sum(weights)**2:
        raise ArithmeticError((name, result, expected))
    print(f"{name:14s}", *result, Q(g*g*beta, sum(weights)**2))


def reweight(program, g, n, edges, total, expected):
    pairs = {tuple(sorted(edge)) for edge in edges}
    key = "".join("1" if (i, j) in pairs else "0" for j in range(n) for i in range(j))
    args = [program, "--support", str(g), str(total), key]
    fields = subprocess.check_output(args, text=True).split()
    weights = list(map(int, fields[7:]))
    if (fields[:4] != ["weights", str(g), str(n), str(total)] or
            int(fields[4]) != comb(total-1, n-1) or int(fields[5]) != expected or
            fields[6] != key or len(weights) != n or min(weights) < 1 or
            sum(weights) != total or cut(weights, edges) != expected):
        raise ArithmeticError(fields)
    print(f"g={g} k={n} n={total} vectors={fields[4]} best={expected}", weights)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--search", help="path to the compiled C++ search program")
    args = parser.parse_args()
    print("graph          g n edges X_e P g^2*X_e/n^2")
    for m in (2, 3, 4, 10):
        cost = m*m + 1
        verify(f"Grötzsch m={m}", *groetzsch(m), (5, 5*m+2, 5*cost, cost, cost))
    for which in (0, 1):
        verify(f"17-vertex {which+1}", [1]*17, seventeen(which), (5, 17, 43, 10, Q(43, 5)))
    verify("five squares", [1]*20, squares(), (7, 20, 30, 4, Q(10, 3)))
    verify("K5, g=5", *subdivision(5, 5), (5, 13, 18, 4, Q(10, 3)))
    verify("K5, g=7", *subdivision(5, 7), (7, 19, 24, 4, Q(10, 3)))
    verify("K7, g=5", *subdivision(7, 5), (5, 25, 39, 9, 7))
    if args.search:
        reweight(args.search, 5, 17, seventeen(0), 25, 20)
        reweight(args.search, 5, 17, seventeen(1), 25, 21)
        reweight(args.search, 7, 20, squares(), 28, 7)


if __name__ == "__main__":
    main()
