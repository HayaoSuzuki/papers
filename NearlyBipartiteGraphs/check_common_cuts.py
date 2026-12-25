"""Integer verification of the two common-neighborhood tests.

Run with Python 3.10 or later, with assertions enabled. The S rows use the
first seven draws. Draw 7 measures the overlap at the distinguished pair.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, permutations
from pathlib import Path

from check_degree_cuts import (SCALE, UNIT, bits, cut, edge, mycielski, orbits,
                               relabel, square, swap_table)
from check_fractional_cuts import ETA, P, dual_weights, fractional_cut, independent_masks

HIGH = Fraction(3197, 10000)
BOUND = Fraction(3999, 100000)
MARGINS = {'relative': Fraction(1, 800000), 'absolute': Fraction(1, 1000000)}


def read_rows():
    rows = {}
    for line in Path(__file__).with_name('common_cuts.txt').read_text().splitlines():
        if line in MARGINS:
            assert line not in rows
            current = rows[line] = []
        else:
            kind, *fields = line.split()
            current.append((kind, *map(int, fields)))
    assert rows.keys() == MARGINS.keys()
    return rows


def expand(rows):
    """Expand squares on eight positions (Q) or on the prefix of seven (S)."""
    probes, local = defaultdict(Counter), defaultdict(Counter)
    direct = {}
    for kind, *fields in rows:
        if kind == 'P':
            t, w = fields
            assert 0 <= t < 1 << bits(7) and not t & 1 and w > 0
            orbit = {relabel(t, roots+p) for roots in [(0, 1), (1, 0)]
                     for p in permutations(range(2, 7))}
            assert min(orbit) == t and orbit.isdisjoint(direct)
            direct.update(dict.fromkeys(orbit, w))
        elif kind == 'H':
            t, w = fields
            assert 0 <= t < 1 << bits(6) and w > 0
            table = probes[((1 << bits(6))-1) | edge(6, 7)]
            table[t] += w*3197*(UNIT//10000)
            table[t | edge(6, 7)] -= w*6803*(UNIT//10000)
        else:
            r, t, *vals = fields
            assert 2 <= r <= 6 and 0 <= t < 1 << bits(r)
            if kind == 'C':
                cut(probes[(1 << bits(r+2))-1], r, t, *vals)
                continue
            assert kind in ('Q', 'S')
            n, tables = (8, probes) if kind == 'Q' else (7, local)
            if n == 7:
                assert not t & 1
            m = (r+n)//2
            cross = sum(edge(i, j) for i in range(r, m) for j in range(m, n))
            square(tables[((1 << bits(n))-1) ^ cross], n, r, t, vals)

    # For a fixed unordered nonedge, average over the two orders and the
    # five remaining positions. Individual signed products can be negative.
    low, high = swap_table(7, 0)
    scores = {}
    groups = 0
    for orbit in orbits(7, 2):
        g = min(orbit)
        if g & 1 or g in scores:
            continue
        orbit = orbit | {low[z & 16383] | high[z >> 14] for z in orbit}
        groups += 1
        for z in orbit:
            raw = sum(tab.get(z & mask, 0) for mask, tab in local.items())
            assert raw % UNIT == 0
            scores[z] = direct.get(z, 0) + raw//UNIT
        assert sum(scores[z] for z in orbit) <= SCALE*len(orbit)
    assert groups == 700 and direct.keys() <= scores.keys()
    return scores, [(mask, dict(tab)) for mask, tab in probes.items()]


def check():
    rows = read_rows()
    tests = []
    for name, rules in rows.items():
        scores, tables = expand(rules)
        # Index the probe by e07 + 2*e17.
        if name == 'relative':
            probe = (0, -UNIT//6, -UNIT//6, 2*UNIT//3)
        else:
            c = 21*(UNIT//200)
            probe = (-c, -c, -c, UNIT-c)
        tests.append((name, scores, tables, probe))
    upper = {name: None for name in rows}
    total = classes = 0
    prefix = (1 << bits(7))-1
    for orbit in orbits(8, 0):
        total += len(orbit)
        classes += 1
        for name, scores, tables, probe in tests:
            value = sum(scores[g & prefix]*probe[(g >> 21) & 3] for g in orbit if not g & 1)
            for mask, table in tables:
                value += sum(table.get(g & mask, 0) for g in orbit)
            avg = Fraction(value, len(orbit)*UNIT*SCALE)
            if upper[name] is None or avg > upper[name]:
                upper[name] = avg
    assert (total, classes) == (4682270, 410)
    print(total, 'diagrams,', classes, 'orbits')
    for name, bound in upper.items():
        counts = Counter(row[0] for row in rows[name])
        expected = ((76, 118, 17, 181, 2) if name == 'relative' else (56, 118, 22, 174, 13))
        assert tuple(counts[k] for k in 'PSCQH') == expected
        assert -bound*10**9 // 1 == (1265 if name == 'relative' else 1039)
        print(name, counts, 'upper', bound, 'margin', -bound*10**9 // 1)
        assert bound < -MARGINS[name]


def parameters(weights, adj):
    n = len(weights)
    assert n and min(weights) > 0 and len(adj) == n
    assert all(i not in adj[i] and all(i in adj[j] and adj[i].isdisjoint(adj[j])
               for j in adj[i]) for i in range(n))
    total = sum(weights)
    d = [sum(weights[v] for v in row) for row in adj]
    density = Fraction(sum(w*k for w, k in zip(weights, d)), total**2)
    relative = absolute = 0
    for i, j in combinations(range(n), 2):
        if j in adj[i]:
            continue
        c = sum(weights[v] for v in adj[i] & adj[j])
        relative += weights[i]*weights[j]*max(0, d[i]+d[j]-6*c)
        absolute += weights[i]*weights[j]*max(0, 21*total-200*c)
    # Each unordered pair represents both orders. Repeated draws contribute
    # to the absolute deficit if a vertex has degree below 21/200.
    absolute = 2*absolute + sum(w*w*max(0, 21*total-200*k) for w, k in zip(weights, d))
    return density, {'relative': Fraction(relative, 3*total**3),
                     'absolute': Fraction(absolute, 200*total**3)}


def common_cut(weights, adj, name=None):
    """Return an unnormalized cost and the set of red vertices."""
    density, deficits = parameters(weights, adj)
    if density > HIGH:
        raise ValueError('Above the constructive density range')
    if name is None:
        name = next((key for key in MARGINS if deficits[key] <= MARGINS[key]), None)
    if name not in MARGINS or deficits[name] > MARGINS[name]:
        raise ValueError('Common-neighborhood condition fails')
    n = len(weights)
    edges = [(i, j, weights[i]*weights[j]) for i in range(n) for j in adj[i] if i < j]

    def extend(roots, r, t, pool):
        j = len(roots)
        if j == r:
            yield roots
            return
        for v in pool:
            if all((v in adj[u]) == bool(t & edge(k, j)) for k, u in enumerate(roots)):
                yield from extend((*roots, v), r, t, pool)

    # Try roots in the large parts first. Every cost uses the entire graph.
    heavy = [i for i in range(n) if n*weights[i] >= sum(weights)]
    pools = [heavy, range(n)] if len(heavy) < n else [range(n)]
    rules = [fields for kind, *fields in read_rows()[name] if kind == 'C']
    for pool in pools:
        for r, t, mask, _ in rules:
            for roots in extend((), r, t, pool):
                red = set()
                for i in range(n):
                    label = sum(1 << j for j, v in enumerate(roots) if v in adj[i])
                    if mask >> label & 1:
                        red.add(i)
                cost = sum(w for u, v, w in edges if (u in red) == (v in red))
                if cost < BOUND*sum(weights)**2:
                    return cost, red
    raise AssertionError('No certified cut found')


def pair_flow(adj, u, v, prices, weights=None):
    """Minimize the cost of excluding vertices plus penalties for retained edges.

    Return the minimum and retained set. Omitting weights forbids retained
    edges. Otherwise each retained edge ij costs twice weights[i]*weights[j].
    """
    left, right = adj[u], adj[v]-adj[u]
    source, sink = len(adj), len(adj)+1
    residual = [defaultdict(int) for _ in range(len(adj)+2)]
    large = 1+sum(prices)
    for i in sorted(left):
        residual[source][i] = prices[i]
        for j in sorted(adj[i] & right):
            residual[i][j] = large if weights is None else 2*weights[i]*weights[j]
    for j in sorted(right):
        residual[j][sink] = prices[j]
    flow = 0
    while True:
        parent = {source: None}
        queue = [source]
        for i in queue:
            for j, cap in residual[i].items():
                if cap > 0 and j not in parent:
                    parent[j] = i
                    queue.append(j)
            if sink in parent:
                break
        if sink not in parent:
            seen = set(parent)
            return flow, (left & seen) | (right - seen)
        path = []
        j = sink
        while j != source:
            i = parent[j]
            path.append((i, j))
            j = i
        delta = min(residual[i][j] for i, j in path)
        for i, j in path:
            residual[i][j] -= delta
            residual[j][i] += delta
        flow += delta


def examples():
    # Repeated draws at a lone vertex contribute the full absolute deficit.
    assert parameters([1], [set()])[1] == {'absolute': Fraction(21, 200), 'relative': 0}
    base = [{v ^ i for i in (1, 2, 4, 8, 15)} for v in range(16)]
    for doubles, name in [({1, 3, 5}, 'absolute'), ({3, 4, 8, 14}, 'relative')]:
        w = [1+int(i in doubles) for i in range(16)]
        density, deficits = parameters(w, base)
        assert deficits[name] == 0
        assert sum(deficits.values()) == (Fraction(1, 6859) if name == 'absolute'
                                          else Fraction(23, 10000))
        assert all(deficits[k] > MARGINS[k] for k in MARGINS if k != name)
        cost, red = common_cut(w, base)
        assert cost == (12 if name == 'absolute' else 15)
        assert cost == sum(w[i]*w[j] for i, j in combinations(range(16), 2)
                           if j in base[i] and (i in red) == (j in red))
        print(sum(w), name, density, deficits, 'cost', cost, sorted(red))

    # A maximal triangle-free base with more than 17 distinct neighborhoods.
    lifted = mycielski(base)
    assert len(set(map(frozenset, lifted))) == len(lifted) == 33
    assert all(j in lifted[i] or lifted[i] & lifted[j] for i, j in combinations(range(33), 2))
    w = [16000]*16 + [1]*17
    density, deficits = parameters(w, lifted)
    assert Fraction(308, 1000) < density <= HIGH
    assert 0 < deficits['relative'] < Fraction(5, 10**7)
    assert 0 < deficits['absolute'] < Fraction(9, 10**7)
    eps = Fraction(17, sum(w))
    assert (1-eps)**6*(Fraction(5, 16)-P)*Fraction(62, 1000)+6*eps < Fraction(-3, 1000)
    value, side = common_cut(w, lifted)
    assert value == sum(w[i]*w[j] for i, j in combinations(range(33), 2)
                        if j in lifted[i] and (i in side) == (j in side))
    print('33 parts', deficits, 'cost', value)

    # Truncate the same graph to 13 vertices. Test both networks against
    # every subset of each neighborhood union, including non-independent sides.
    adj = [row & set(range(13)) for row in base[:13]]
    w = [1]*13
    w[6], w[9], w[10] = 3, 2, 2
    density, deficits = parameters(w, adj)
    assert density == Fraction(90, 289)
    assert all(deficits[k] > MARGINS[k] for k in MARGINS)
    y = dual_weights(w, adj)
    target = P*sum(y)-ETA
    assert max(sum(y[i] for i in row) for row in adj) < target
    prices = [w[i]*sum(w[j] for j in row) for i, row in enumerate(adj)]
    independent = independent_masks([sum(1 << v for v in row) for row in adj])
    assert min(45-sum(p for i, p in enumerate(prices) if mask >> i & 1)
               for mask in independent) == 12
    for u, v in combinations(range(13), 2):
        group = adj[u] | adj[v]
        edges = [(i, j) for i, j in combinations(group, 2) if j in adj[i]]
        for labels, weights in [(prices, w), (y, None)]:
            def score(side):
                value = sum(labels[i] for i in group-side)
                for i, j in edges:
                    if i in side and j in side:
                        if weights is None:
                            return 1+sum(labels)
                        value += 2*w[i]*w[j]
                return value

            opt, chosen = pair_flow(adj, u, v, labels, weights)
            assert opt == score(chosen) == min(score(set(s)) for k in range(len(group)+1)
                                               for s in combinations(group, k))
    _, marker = pair_flow(adj, 4, 7, y)
    assert marker == {5, 6, 8, 11} and sum(y[i] for i in marker) >= target
    assert fractional_cut(w, adj) is None
    cost, red = fractional_cut(w, adj, marker=marker)
    assert cost == 11 and red == {1, 2, 4, 5, 6, 8, 11}
    print('17 vertices, marker', sorted(marker), 'cost', cost, sorted(red))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Checks require assertions enabled')
    check()
    examples()
