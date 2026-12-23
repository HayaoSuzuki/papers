"""Exact finite tests of the metric averages in Theorem 10.

Lengths are integers in units of 1/scale. At parameter t/scale the
radius is t/(2*scale). Use doubled coordinates to avoid half-integers.
The two ways to integrate over centers are implemented independently.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations, pairwise


def require(ok, *info):
    if not ok:
        raise ArithmeticError(info)


def distances(adj, start):
    dist = {start: 0}
    queue = [start]
    for v in queue:
        for w, length in adj[v].items():
            candidate = dist[v] + length
            if w not in dist or candidate < dist[w]:
                dist[w] = candidate
                queue.append(w)
    return dist


def arcs(positions, dist, t, period):
    """Measure the union of all arcs reaching a vertex via a cycle vertex."""
    intervals = []
    for v, pos in positions:
        radius = t - 2*dist[v]
        if radius > 0:
            left = (2*pos-radius) % period
            right = left + 2*radius
            intervals.append((left, min(right, period)))
            if right > period:
                intervals.append((0, right-period))
    end = size = 0
    for left, right in sorted(intervals):
        size += max(0, right-max(left, end))
        end = max(end, right)
    return size


def check(g, x, edges, packing, scale):
    adj = [{} for _ in x]
    active = []
    for v, w, length in edges:
        adj[v][w] = adj[w][v] = length
        if length:
            active.append((v, w, length))
    dist = [distances(adj, v) for v in range(len(x))]
    total = sum(x)
    amount = sum(flow for _, flow in packing)
    p = g*g*amount / total**2
    load = Counter()
    cycles = []
    marks = Counter()
    for cycle, flow in packing:
        # In these examples constant weights suffice, even on the longer cycle.
        y = Fraction(g, len(cycle))
        require(0 < y <= 1 and len(cycle) % 2, "cycle", cycle)
        pos = 0
        positions = []
        for v, w in pairwise(cycle + cycle[:1]):
            positions.append((v, pos))
            pos += adj[v][w]
            load[min(v, w), max(v, w)] += flow
        require(pos == scale, "cycle length", cycle)
        cycles.append((positions, flow))
        for u in range(len(x)):
            neighbors = adj[u].keys() & set(cycle)
            require(y*y*len(neighbors) <= 2, "marks", u, cycle)
            for v in neighbors:
                marks[adj[u][v]] += x[u]*flow*y*y

    for v, w, length in edges:
        used = load[min(v, w), max(v, w)]
        require(used <= x[v]*x[w], "capacity", v, w)
        require(not length or used == x[v]*x[w], "saturation", v, w)

    # The local estimate uses the largest doubled mean length in place of 1/a.
    delay = max(Fraction(2*sum(x[w]*length for w, length in row.items()),
                         sum(x[w] for w in row)) for row in adj)
    pairs = Counter()
    for u, row in enumerate(dist):
        for v, length in row.items():
            pairs[2*length] += x[u]*x[v]
    shift = min(delay, Fraction(4*scale, g))
    # All breakpoints are integers. Arc endpoints move at speed one in
    # doubled coordinates and have even intercepts. Each lower bound is
    # affine or convex between consecutive integers, so endpoints suffice.
    for t in range(scale+1):
        by_cycle = sum(flow * sum(x[u]*arcs(positions, dist[u], t, 2*scale)
                                  for u in range(len(x)))
                       for positions, flow in cycles)
        by_vertex = sum(x[u] * sum(x[v]*x[w] * min(2*length,
                              max(0, t-2*row[v]) + max(0, t-2*row[w]))
                              for v, w, length in active)
                        for u, row in enumerate(dist))
        require(by_cycle == by_vertex, "average", t)
        # by_cycle = 2 * scale * amount * total * f(t/scale).
        marked = sum(value*max(0, t-2*length) for length, value in marks.items())
        require(marked <= by_cycle, "arc lower bound", t)
        require(by_cycle >= 2*amount*total*p*(t-shift), "initial mass", t)
        # Integrate vertex-pair membership directly. Unlike f this
        # distribution has atoms, including at distance zero.
        pair_integral = sum(weight*max(0, t-d) for d, weight in pairs.items())
        require(2*scale*pair_integral >= g*g*amount*max(0, t-shift)**2,
                "integrated pair mass", t)
    return scale+1


def clique(order, s, uneven):
    # Each subdivided triangle has length one, and the triangles saturate
    # every edge. All odd cycles use at least three complete paths.
    paths = {}
    edges = []
    n = order
    for i, j in combinations(range(order), 2):
        chain = [i] + list(range(n, n+s-1)) + [j]
        n += s-1
        paths[i, j] = chain[:-1]
        paths[j, i] = chain[:0:-1]
        for k, (v, w) in enumerate(pairwise(chain)):
            length = 2*((k+i+j) % 2) if uneven and k < s-1 else 1
            edges.append((v, w, length))
    packing = [(paths[i, j]+paths[j, k]+paths[k, i], Fraction(1, order-2))
               for i, j, k in combinations(range(order), 3)]
    return check(3*s, [1]*n, edges, packing, 3*s)


def shared_cycles(cut):
    # A five-cycle and a seven-cycle share a path. Vertex 7 has three
    # neighbors on the longer cycle. Every odd cycle goes through vertex 5.
    edges = [(i, (i+1) % 7, {4: cut, 5: 12-cut}.get(i, 0)) for i in range(7)]
    edges.extend([(0, 3, 0), (7, 0, 0), (7, 2, 0), (7, 4, 0)])
    packing = [([0, 3, 4, 5, 6], Fraction(1)), (list(range(7)), Fraction(1))]
    return check(5, [1, 1, 1, 1, 2, 1, 2, 1], edges, packing, 12)


def main():
    cases = [clique(order, s, uneven) for order in (3, 4, 5, 7)
             for s in (3, 5, 9) for uneven in (False, True)]
    cases.extend(shared_cycles(cut) for cut in range(13))
    print(f"{len(cases)} metric averages, {sum(cases)} radius checks")


if __name__ == "__main__":
    main()
