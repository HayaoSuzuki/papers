"""Integer verification of the common-neighborhood and path tests.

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
PATH_MARGINS = {'fifth': Fraction(96, 10**9), 'quarter': Fraction(95, 10**6)}


def read_rows(paths=False):
    filename = 'path_cuts.txt' if paths else 'common_cuts.txt'
    margins = PATH_MARGINS if paths else MARGINS
    rows = {}
    for line in Path(__file__).with_name(filename).read_text().splitlines():
        if line in margins:
            assert line not in rows
            current = rows[line] = []
        else:
            kind, *fields = line.split()
            current.append((kind, *map(int, fields)))
    assert rows.keys() == margins.keys()
    return rows


def path_count(g):
    """Choices of two distinct internal positions on a path from 0 to 1."""
    return sum(bool(g & edge(0, i) and g & edge(i, j) and g & edge(j, 1))
               for i, j in permutations(range(2, 7), 2))


def expand(rows, paths=False):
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
        # The 20 ordered choices have the same conditional expectation.
        # The count is invariant under swapping endpoints and reversing paths.
        cap = path_count(g) if paths else 20
        assert 20*sum(scores[z] for z in orbit) <= cap*SCALE*len(orbit)
    assert groups == 700 and direct.keys() <= scores.keys()
    return scores, [(mask, dict(tab)) for mask, tab in probes.items()]


def path_packings(g):
    """Check all maximum families on one eight-vertex triangle-free diagram."""
    adj = [{j for j in range(8) if i != j and g & edge(i, j)} for i in range(8)]
    vertices = {}
    families = [[], [], []]
    for u, v in combinations(range(8), 2):
        if v in adj[u]:
            continue
        common = len(adj[u] & adj[v])
        union = len(adj[u] | adj[v])
        for i in adj[u]:
            for j in adj[v] & adj[i]:
                pairs = edge(u, i) | edge(i, j) | edge(j, v) | edge(u, v)
                assert pairs.bit_count() == 4 and pairs not in vertices
                vertices[pairs] = frozenset((u, i, j, v))
                families[0].append(pairs)
                for k in (4, 5):
                    if k*common < union:
                        families[k-3].append(pairs)
    assert len(set(vertices.values())) == len(vertices)

    def packings(rest, occupied=0, chosen=()):
        for i, p in enumerate(rest):
            if not p & occupied:
                yield from packings(rest[i+1:], occupied | p, chosen+(p,))
        yield occupied, chosen

    counts = []
    for paths in families:
        size = max(len(f) for _, f in packings(paths))
        count = 0
        for occupied, chosen in packings(paths):
            if len(chosen) != size:
                continue
            count += 1
            assert all(p & occupied for p in paths)
            hits = sum((p & occupied).bit_count() for p in paths)
            singles = 0
            for q in chosen:
                private = [p for p in paths if p & q and (p & occupied).bit_count() == 1]
                singles += len(private)
                if len({p & q for p in private}) <= 1:
                    continue
                for p, r in combinations(private, 2):
                    if p & q == r & q:
                        continue
                    assert p & r and (vertices[p] & vertices[r]) - vertices[q]
                    if not (vertices[p] & vertices[r] & vertices[q]):
                        assert vertices[p] - vertices[q] == vertices[r] - vertices[q]
                assert len(private) <= 5*(8-3)
            assert 2*len(paths) <= hits+singles
        counts.append(count)
    return counts


def check():
    rows = read_rows() | read_rows(paths=True)
    margins = MARGINS | PATH_MARGINS
    tests = []
    for name, rules in rows.items():
        scores, tables = expand(rules, name in PATH_MARGINS)
        # Index the probe by e07 + 2*e17.
        if name == 'absolute':
            c = 21*(UNIT//200)
            probe = (-c, -c, -c, UNIT-c)
        else:
            step = UNIT//(5 if name == 'quarter' else 6)
            probe = (0, -step, -step, UNIT-2*step)
        tests.append((name, scores, tables, probe))
    upper = {name: None for name in rows}
    total = classes = 0
    packings = [0, 0, 0]
    prefix = (1 << bits(7))-1
    for orbit in orbits(8, 0):
        total += len(orbit)
        classes += 1
        packings = [a+b for a, b in zip(packings, path_packings(min(orbit)))]
        for name, scores, tables, probe in tests:
            value = sum(scores[g & prefix]*probe[(g >> 21) & 3] for g in orbit if not g & 1)
            for mask, table in tables:
                value += sum(table.get(g & mask, 0) for g in orbit)
            avg = Fraction(value, len(orbit)*UNIT*SCALE)
            if upper[name] is None or avg > upper[name]:
                upper[name] = avg
    assert (total, classes) == (4682270, 410)
    assert packings == [5473, 4109, 3655]
    print(total, 'diagrams,', classes, 'orbits')
    print('maximum path families (all, quarter, fifth)', packings)
    for name, bound in upper.items():
        counts = Counter(row[0] for row in rows[name])
        expected = {'relative': (76, 118, 17, 181, 2, 1265),
                    'absolute': (56, 118, 22, 174, 13, 1039),
                    'fifth': (42, 41, 31, 278, 2, 96),
                    'quarter': (113, 53, 31, 347, 3, 95460)}
        print(name, counts, 'upper', bound, 'margin', -bound*10**9 // 1)
        assert tuple(counts[k] for k in 'PSCQH') + (-bound*10**9 // 1,) == expected[name]
        assert bound < -margins[name]


def parameters(weights, adj, paths=False):
    """Compute D and the ordered deficits. Requesting paths adds W5 and W4."""
    n = len(weights)
    assert n and min(weights) > 0 and len(adj) == n
    assert all(i not in adj[i] and all(i in adj[j] and adj[i].isdisjoint(adj[j])
               for j in adj[i]) for i in range(n))
    total = sum(weights)
    d = [sum(weights[v] for v in row) for row in adj]
    density = Fraction(sum(w*k for w, k in zip(weights, d)), total**2)
    relative = absolute = fifth = quarter = 0
    for i, j in combinations(range(n), 2):
        if j in adj[i]:
            continue
        c = sum(weights[v] for v in adj[i] & adj[j])
        relative += weights[i]*weights[j]*max(0, d[i]+d[j]-6*c)
        absolute += weights[i]*weights[j]*max(0, 21*total-200*c)
        if paths and d[i]+d[j] > 5*c:
            mass = sum(weights[a]*weights[b] for a in adj[i] for b in adj[a] & adj[j])
            factor = 2*weights[i]*weights[j]*mass
            fifth += factor*max(0, d[i]+d[j]-6*c)
            quarter += factor*(d[i]+d[j]-5*c)
    # Each unordered pair represents both orders. Repeated draws contribute
    # to the absolute deficit if a vertex has degree below 21/200.
    absolute = 2*absolute + sum(w*w*max(0, 21*total-200*k) for w, k in zip(weights, d))
    deficits = {'relative': Fraction(relative, 3*total**3),
                'absolute': Fraction(absolute, 200*total**3)}
    if paths:
        deficits.update(fifth=Fraction(fifth, 6*total**5), quarter=Fraction(quarter, 5*total**5))
    return density, deficits


def common_cut(weights, adj, name=None):
    """Return cost and red vertices using relative, absolute, fifth or quarter."""
    density, deficits = parameters(weights, adj, paths=name in PATH_MARGINS)
    margins = MARGINS | PATH_MARGINS
    if density > HIGH:
        raise ValueError('Above the constructive density range')
    if name is None:
        if all(deficits[key] > MARGINS[key] for key in MARGINS):
            _, deficits = parameters(weights, adj, paths=True)
        name = next((key for key in margins if deficits[key] <= margins[key]), None)
    if name not in margins or deficits[name] > margins[name]:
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
    rules = [fields for kind, *fields in read_rows(name in PATH_MARGINS)[name] if kind == 'C']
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


def extend_cut(adj, u, v, weights, red):
    """Fix the red vertices outside N(u) ∪ N(v) and optimize inside by flow."""
    group = adj[u] | adj[v]
    if not red.isdisjoint(group):
        raise ValueError('Only exterior vertices may be fixed red')
    base = sum(weights[i]*weights[j] for i, row in enumerate(adj) for j in row
               if i < j and (i in red) == (j in red))
    prices = [0]*len(adj)
    for i in group:
        gain = sum(-weights[j] if j in red else weights[j] for j in adj[i])
        prices[i] = weights[i]*max(0, gain)
    flow, side = pair_flow(adj, u, v, prices, weights)
    return base-sum(prices)+flow, red | {i for i in side if prices[i] > 0}


def path_incidences():
    """Count each induced four-vertex path once, using its endpoints in order."""
    cases = extensions = 0
    for orbit in orbits(6, 0):
        g = min(orbit)
        adj = [{j for j in range(6) if i != j and g & edge(i, j)} for i in range(6)]
        for w in ([1]*6, [1, 2, 3, 4, 5, 6]):
            n = sum(w)
            d = [sum(w[j] for j in row) for row in adj]
            loss = Counter()
            loads = Counter()
            for u, i, j, v in permutations(range(6), 4):
                if not (u < v and i in adj[u] and j in adj[i] and v in adj[j]
                        and v not in adj[u]):
                    continue
                c = sum(w[a] for a in adj[u] & adj[v])
                mass = w[u]*w[i]*w[j]*w[v]
                for k in (5, 6):
                    loss[k] += 2*mass*max(0, d[u]+d[v]-k*c)
                for a, b in ((u, i), (i, j), (j, v)):
                    loads[tuple(sorted((a, b)))] += mass
            _, deficits = parameters(w, adj, paths=True)
            for k, name in [(5, 'quarter'), (6, 'fifth')]:
                assert Fraction(loss[k], k*n**5) == deficits[name]
            edges = [(a, b) for a, b in combinations(range(6), 2) if a in adj[b]]
            for a, b in edges:
                union = adj[a] | adj[b]
                inside = sum(w[i]*w[j] for i, j in edges if i in union and j in union)
                crossing = sum(w[i]*w[j] for i, j in edges if (i in union) != (j in union))
                assert loads[a, b] == w[a]*w[b]*(d[a]*d[b]-inside+crossing)

            # Group all colorings by the colors outside the union.
            costs = {side: sum(w[i]*w[j] for i, j in edges if (i in side) == (j in side))
                     for size in range(7) for side in map(frozenset, combinations(range(6), size))}
            for a, b in combinations(range(6), 2):
                union = adj[a] | adj[b]
                best = {}
                for side, value in costs.items():
                    red = side - union
                    best[red] = min(value, best.get(red, value))
                for red, optimum in best.items():
                    value, side = extend_cut(adj, a, b, w, red)
                    assert side - union == red and costs[side] == value == optimum
                    extensions += 1
            cases += 1
    assert (cases, extensions) == (76, 16650)
    print(cases, 'weighted diagrams, endpoint and edge incidence identities')
    print(extensions, 'fixed exterior colorings')


def mycielski_profiles(base):
    """Verify the two lower hulls for arbitrary original, shadow and apex sizes."""
    masks = [sum(1 << i for i in row) for row in base]
    # At t = p/q record q times the minimum cost of coloring the shadows.
    knots = [(0, 1), (1, 1), (10, 7), (3, 1), (5, 1)]
    eight = sum(1 << i for i in (2, 3, 4, 5, 8, 9, 14, 15))
    profiles = set()
    optimum = 40*21**2
    for mask in range(1 << 16):
        counts = [(mask & row).bit_count() for row in masks]
        mono = sum(r if mask >> i & 1 else 5-r for i, r in enumerate(counts))//2
        assert 8 <= mono <= 40
        # Direct evaluation for the 541-vertex example with (a,b,c) = (21,9,61).
        optimum = min(optimum, 21**2*mono+9*sum(min(21*r, 21*(5-r)+61) for r in counts))
        values = []
        for p, q in knots:
            cost = sum(min(q*r, q*(5-r)+p) for r in counts)
            u = 16*q+8*min(p, 3*q)
            v = 20*q+min(p, 5*q)
            if 7*p <= 10*q:
                assert 32*cost >= (40-mono)*u
            if 7*p >= 10*q:
                assert 7*cost >= (15-mono)*u+(mono-8)*v
                assert 25*cost >= (40-mono)*v
            if mask == 0:
                assert (mono, cost) == (40, 0)
            if mask == eight:
                assert (mono, cost) == (8, u)
            if mask == masks[8]:
                assert (mono, cost) == (15, v)
            if (p, q) != (10, 7):
                values.append(cost)
        profiles.add((mono, *values))
    assert len(profiles) == 136
    assert optimum == 10944 and Fraction(optimum, 541**2) > Fraction(37392, 10**6)

    def cubic(t):
        return 686*t**3+147*t**2-4508*t-4656

    low, high = Fraction(28824347, 10**7), Fraction(28824349, 10**7)
    assert cubic(low) < 0 < cubic(high)
    # Both numerator and denominator increase across this interval.
    def ratio(t, s):
        return 16*(7*t-4)*(7*t+5)/(7*s*s+108*s+48)**2

    assert Fraction(373929, 10**7) < ratio(low, high)
    assert ratio(high, low) < Fraction(373931, 10**7)
    print(1 << 16, 'old colorings,', len(profiles), 'profiles,', len(knots), 'knots')


def examples():
    # Repeated draws at a lone vertex contribute the full absolute deficit.
    assert parameters([1], [set()])[1] == {'absolute': Fraction(21, 200), 'relative': 0}
    base = [{v ^ i for i in (1, 2, 4, 8, 15)} for v in range(16)]
    mycielski_profiles(base)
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

    # With smaller old parts both tests from Theorem 37 fail.
    for size, name, expected in [(5, 'quarter', 288), (200, 'fifth', 323208)]:
        w = [size]*16 + [1]*17
        density, deficits = parameters(w, lifted, paths=True)
        assert all(deficits[k] > MARGINS[k] for k in MARGINS)
        assert deficits[name] <= PATH_MARGINS[name]
        if size == 5:
            assert deficits['quarter'] == Fraction(683600, 97**5)
            assert deficits['fifth'] > PATH_MARGINS['fifth']
        cost, side = common_cut(w, lifted)
        assert cost == expected == sum(w[i]*w[j] for i, j in combinations(range(33), 2)
                                       if j in lifted[i] and (i in side) == (j in side))
        print(sum(w), name, density, deficits[name], 'cost', cost, sorted(side))

    # Include repeated old labels since two distinct twins can be endpoints.
    w = [2]*16 + [1]*17
    density, deficits = parameters(w, lifted, paths=True)
    assert density == Fraction(672, 49**2)
    assert all(deficits[k] > value for k, value in (MARGINS | PATH_MARGINS).items())
    pairs = [(i, j) for i, j in combinations(range(33), 2) if j not in lifted[i]]
    pairs += [(i, i) for i in range(16)]
    assert len(pairs) == 408
    assert min(extend_cut(lifted, i, j, w, set())[0] for i, j in pairs) == 101
    d = [sum(w[j] for j in row) for row in lifted]
    assert max(d) == 16
    for u in range(16):
        c = sum(w[j] for j in lifted[u] & lifted[32])
        p = sum(w[i]*w[j] for i in lifted[u] for j in lifted[i] & lifted[32])
        assert (d[u]+d[32], c, p) == (31, 5, 50)
    # Count all 32 pairs with the apex in the uncompressed graph.
    labels = [i for i, weight in enumerate(w) for _ in range(weight)]
    adj49 = [{j for j, v in enumerate(labels) if v in lifted[u]} for u in labels]
    apex = 48
    loads = Counter()
    for u in range(32):
        for i in adj49[u]:
            for j in adj49[i] & adj49[apex]:
                for a, b in ((u, i), (i, j), (j, apex)):
                    loads[tuple(sorted((a, b)))] += 1
    assert sum(loads.values()) == 3*32*50 and max(loads.values()) == 100
    budget = Fraction(49**2, 1000)
    assert 32*(50-budget) > 50*budget/Fraction(2, 25)
    red = lifted[1] - lifted[0] - lifted[32]
    cost, side = extend_cut(lifted, 0, 32, w, red)
    assert cost == 90 == sum(w[i]*w[j] for i, j in combinations(range(33), 2)
                             if j in lifted[i] and (i in side) == (j in side))
    print('49 vertices, best nonedge', 101, 'third neighborhood', cost, sorted(side))
    cost, side = extend_cut(lifted, 0, 1, w, set())
    assert cost == 72 == sum(w[i]*w[j] for i, j in combinations(range(33), 2)
                             if j in lifted[i] and (i in side) == (j in side))
    print('49 vertices, adjacent roots', cost, sorted(side))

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
    flow, side = pair_flow(adj, 4, 7, prices, w)
    assert side == {0, 3, 5, 6, 8, 11}
    assert 45-sum(prices[i] for i in adj[4] | adj[7])+flow == 7
    # Allow even twins to take different colors. Fix the final vertex blue.
    parts = [v for v, size in enumerate(w) for _ in range(size)]
    edges = [(1 << i, 1 << j) for i, j in combinations(range(17), 2)
             if parts[j] in adj[parts[i]]]
    assert len(edges) == 45
    assert sum((parts[i] in side) == (parts[j] in side)
               for i, j in combinations(range(17), 2) if parts[j] in adj[parts[i]]) == 7
    assert min(sum(bool(a & m) == bool(b & m) for a, b in edges)
               for m in range(1 << 16)) == 7
    print('17 vertices, first network and unrestricted optimum', 7, sorted(side))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Checks require assertions enabled')
    check()
    path_incidences()
    examples()
