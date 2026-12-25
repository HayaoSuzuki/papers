"""Check the local weights for fractional colorings with integer arithmetic."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, permutations, product
from math import factorial, prod
from pathlib import Path

from check_degree_cuts import SCALE, UNIT, bits, cut, edge, orbits, relabel, square

DEN = 27 * 10000**2
LOW, HIGH = 3080, 3197
P = Fraction(10, 27)
ETA = Fraction(46, 10**7)
BOUND = Fraction(3999, 100000)


def certificate():
    lines = Path(__file__).with_name('fractional_cuts.txt').read_text().splitlines()
    name, lo, hi, bound, mult = lines[0].split()
    assert name == 'fractional' and (int(lo), int(hi)) == (LOW, HIGH)
    assert Fraction(int(bound), 10**6) == BOUND and int(mult) > 0
    values = defaultdict(Counter)
    rules, scores = [], {}
    counts = Counter()
    for line in lines[1:]:
        kind, *raw = line.split()
        args = list(map(int, raw))
        counts[kind] += 1
        if kind == 'F':
            # The input code uses positions 1 through 6 renumbered from zero.
            t, w = args
            assert 0 <= t < 1 << bits(6) and -SCALE <= w <= SCALE
            group = {relabel(t, (0, *p)) for p in permutations(range(1, 6))}
            assert t == min(group) and group.isdisjoint(scores)
            scores.update(dict.fromkeys(group, w))
        elif kind == 'H':
            t, w = args
            assert 0 <= t < 1 << bits(5) and w > 0
            table = values[((1 << bits(5))-1) | edge(5, 6)]
            for b in (0, 1):
                table[t | b*edge(5, 6)] += w * (HIGH - 10000*b) * (UNIT//10000)
        else:
            r, t, *entries = args
            assert 1 <= r <= 5 and 0 <= t < 1 << bits(r)
            if kind == 'C':
                cut(values[(1 << bits(r+2))-1], r, t, *entries)
                rules.append((r, t, entries[0]))
            else:
                assert kind == 'Q'
                m = (r+7)//2
                cross = sum(edge(i, j) for i in range(r, m) for j in range(m, 7))
                square(values[((1 << bits(7))-1) ^ cross], 7, r, t, entries)
    assert len(scores) == 5789
    return int(mult), scores, rules, counts, list(values.items())


def check():
    mult, scores, _, counts, tables = certificate()
    assert DEN % UNIT == 0
    ordinary = [(edge(i+1, j+1), edge(i, j)) for i, j in combinations(range(6), 2)]
    upper = None
    total = classes = 0
    for orbit in orbits(7, 1):
        total += len(orbit)
        classes += 1
        value = 0
        for g in orbit:
            # One fresh draw tests membership. The other five are unmarked
            # for the score, even when they happen to belong to the set.
            u = sum(dst for src, dst in ordinary if g & src)
            value += scores[u] * (17 if g & edge(0, 1) else -10) * (DEN//27)
            a = 10000 * bool(g & edge(1, 2))
            b = 10000 * bool(g & edge(3, 4))
            value += mult * (a-LOW) * (HIGH-b) * (DEN//10000**2)
            value += sum(table.get(g & mask, 0) for mask, table in tables) * (DEN//UNIT)
        avg = Fraction(value, len(orbit) * DEN * SCALE)
        upper = avg if upper is None else max(upper, avg)
    assert (total, classes) == (133501, 431)
    assert counts == Counter(F=111, H=6, C=73, Q=209)
    assert upper < -ETA and -upper*10**9 // 1 == 4643
    print(counts, total, classes, 'upper', upper, 'margin', -upper*10**9 // 1)


def thinned_sets(weights, adj, cover):
    """Support after capping all marginals at P with one shared uniform draw."""
    n = len(weights)
    marks = [0]*n
    size = 0
    for group, mult in cover:
        assert mult > 0 and group <= set(range(n))
        size += mult
        for i in group:
            assert group.isdisjoint(adj[i])
            marks[i] += mult
    assert size > 0
    assert sum(w * max(0, P*size-v) for w, v in zip(weights, marks)) <= ETA*size*sum(weights)
    for group, _ in cover:
        yield group
        # At a threshold all vertices with the same marginal leave together.
        for v in sorted({marks[i] for i in group if marks[i] > P*size}, reverse=True):
            yield {i for i in group if marks[i] < v}


def dual_weights(weights, adj):
    """Compute y on a small weighted base, summing all five further draws."""
    total = sum(weights)
    degrees = [sum(weights[j] for j in row) for row in adj]
    if 10000*sum(w*d for w, d in zip(weights, degrees)) <= LOW*total**2:
        return [Fraction(w*d, total**2) for w, d in zip(weights, degrees)]
    scores = certificate()[1]
    n = len(weights)
    sums = [0]*n
    # Scores are invariant under permutations of the last five positions.
    for draws in combinations_with_replacement(range(n), 5):
        orders = factorial(5) // prod(factorial(k) for k in Counter(draws).values())
        mass = orders * prod(weights[j] for j in draws)
        code = sum(edge(i+1, j+1) for i, j in combinations(range(5), 2)
                   if draws[i] in adj[draws[j]])
        for v, row in enumerate(adj):
            links = sum(edge(0, j) for j, u in enumerate(draws, 1) if u in row)
            sums[v] += mass * scores[code | links]
    return [Fraction(w * max(0, z), SCALE*total**6) for w, z in zip(weights, sums)]


def fractional_cut(weights, adj, cover=None, *, marker=None):
    """Return a cost and a red vertex set for D <= 0.3197.

    Use integer or rational weights, neighbor sets numbered from zero and
    (independent set, positive multiplicity) pairs satisfying the deficit bound.
    Without a cover, test the supplied independent marker, or all open
    neighborhoods if it is omitted. Return None if none qualifies.
    """
    n = len(weights)
    total = sum(weights)
    assert len(adj) == n and n and min(weights) > 0
    assert all(i not in adj[i] and all(i in adj[j] and adj[i].isdisjoint(adj[j])
               for j in adj[i]) for i in range(n))
    edges = [(i, j, weights[i]*weights[j]) for i in range(n) for j in adj[i] if i < j]
    double = 2*sum(w for i, j, w in edges)
    if 10000*double > HIGH*total**2:
        raise ValueError('Above the constructive density range')
    if cover is None:
        y = dual_weights(weights, adj)
        target = P*sum(y) - ETA
        if marker is not None:
            assert marker <= set(range(n)) and all(marker.isdisjoint(adj[i]) for i in marker)
        choices = adj if marker is None else [marker]
        marker = next((row for row in choices if sum(y[v] for v in row) >= target), None)
        if marker is None:
            return None
        groups = [{v for v in marker if y[v] > 0}]
    else:
        assert marker is None
        groups = thinned_sets(weights, adj, list(cover))

    def cost(red):
        return sum(w for i, j, w in edges if (i in red) == (j in red))

    if 10000*double <= LOW*total**2:
        return min(((cost(s), s) for s in groups), key=lambda pair: pair[0])

    rules = defaultdict(list)
    for r, t, mask in certificate()[2]:
        rules[r-1, t].append(mask)
    for group in groups:
        for k in sorted({k for k, t in rules}):
            for roots in product(range(n), repeat=k):
                code = sum(edge(0, j) for j, v in enumerate(roots, 1) if v in group)
                code += sum(edge(i+1, j+1) for i, j in combinations(range(k), 2)
                            if roots[i] in adj[roots[j]])
                if (k, code) not in rules:
                    continue
                labels = [int(i in group) + sum(1 << j for j, v in enumerate(roots, 1)
                                                if v in adj[i]) for i in range(n)]
                for mask in rules[k, code]:
                    red = {i for i, label in enumerate(labels) if mask >> label & 1}
                    value = cost(red)
                    if value < BOUND*total**2:
                        return value, red
    raise AssertionError('No certified cut found')


def independent_masks(graph):
    """Enumerate the independent sets of a graph given by neighborhood masks."""
    def extend(mask, left):
        yield mask
        while left:
            bit = left & -left
            left ^= bit
            yield from extend(mask | bit, left & ~graph[bit.bit_length()-1])

    return list(extend(0, (1 << len(graph))-1))


def example():
    # Bit i names vertex i. Each row describes the open neighborhood.
    graph = [16466, 165, 842, 148, 10537, 4626, 1029, 2570, 5140, 106660,
             82240, 49296, 106784, 135696, 134145, 137728, 136704, 122880]
    weights = [1, 1, 11, 3, 13, 1, 1, 1, 9, 8, 1, 9, 2, 5, 1, 5, 1, 1]
    masks = [42149, 134181, 138245, 76073, 106793, 138761, 133962, 123210,
             138762, 21074, 136722, 136340, 114836, 123360]
    multiplicities = [3, 1, 1, 3, 1, 1, 3, 1, 1, 4, 1, 2, 3, 2]
    dual = [2, 2, 3, 1, 2, 2, 0, 1, 3, 2, 1, 1, 2, 0, 2, 1, 1, 1]
    vertices = range(18)

    def members(mask):
        return {i for i in vertices if mask >> i & 1}

    adj = list(map(members, graph))
    cover = list(zip(map(members, masks), multiplicities))
    assert sum(multiplicities) == sum(dual) == 27
    assert all(sum(m for s, m in cover if v in s) == 10 for v in vertices)
    full = (1 << 18)-1
    independent = independent_masks(graph)
    assert max(sum(dual[i] for i in members(s)) for s in independent) == 10
    assert max(sum(weights[i] for i in members(s)) for s in independent) == 32
    # A three-coloring would leave an independent set after removing two.
    family = set(independent)
    assert not any(full ^ (s | t) in family for s in independent for t in independent)
    pairs = {s | t for s in independent for t in independent}
    assert any(full ^ u in pairs for u in pairs)
    n = sum(weights)
    d = [sum(weights[i] for i in row) for row in adj]
    assert n == 74 and sum(w*t for w, t in zip(weights, d)) == 2*847
    D = Fraction(2*847, n*n)
    variance = sum(w*(Fraction(t, n)-D)**2 for w, t in zip(weights, d))/n
    assert variance + (D-Fraction(11, 40))**2/3 < Fraction(3, 500)
    assert sum(m*(847-sum(weights[i]*d[i] for i in s)) for s, m in cover) == 7*847
    assert 7*847*25 > 27*n*n
    value, red = fractional_cut(weights, adj, cover)
    assert value == sum(weights[i]*weights[j] for i in red for j in adj[i] & red if i < j) + sum(
        weights[i]*weights[j] for i in set(vertices)-red for j in adj[i]-red if i < j)
    assert value == 210 < BOUND*n*n
    print('74 vertices, independence number 32, fractional chromatic number 27/10, cost', value)
    # One uncovered vertex of mass exactly 1/100000 in the low density branch.
    assert fractional_cut([99999, 1], [{1}, {0}], [({0}, 10), (set(), 17)])[0] == 0
    # Unequal marginals. The first two vertices leave the set simultaneously.
    law = [({0, 1, 2}, 40), ({0, 1}, 10), (set(), 50)]
    support = thinned_sets([1]*3, [set()]*3, law)
    assert list(support) == [{0, 1, 2}, {2}, set(), {0, 1}, set(), set()]


def neighborhood_example():
    vertices = range(16)
    adj = [{v ^ j for j in (1, 2, 4, 8, 15)} for v in vertices]
    weights = [2, 1, 3] + [1]*13
    d = [sum(weights[v] for v in row) for row in adj]
    assert sum(w*t for w, t in zip(weights, d)) == 2*57
    independent = independent_masks([sum(1 << v for v in row) for row in adj])
    assert max(s.bit_count() for s in independent) == 5
    assert max(sum(weights[v] for v in vertices if s >> v & 1) for s in independent) == 7
    # Completing a nonempty part of an independent set can only lower its cut cost.
    best = min(57-sum(weights[v]*d[v] for v in vertices if s >> v & 1) for s in independent)
    assert best == 15 and 25*best > 19**2
    y = dual_weights(weights, adj)
    share = sum(y[v] for v in adj[2])/sum(y)
    assert Fraction(370945, 10**6) < share < Fraction(370946, 10**6)
    assert [i for i in vertices if sum(y[v] for v in adj[i]) >= P*sum(y)-ETA] == [2]
    value, red = fractional_cut(weights, adj)
    assert red == {1, 2, 4, 7, 8, 11, 12, 15}
    assert value == sum(weights[i]*weights[j] for i, j in combinations(vertices, 2)
                        if j in adj[i] and (i in red) == (j in red))
    assert value == 12 < BOUND * 19**2
    assert sum(dual_weights([1]*16, adj)) > Fraction(62, 1000)
    assert fractional_cut([1]*16, adj) is None
    print('19 vertices, best independent-set cut', best, 'rooted cost', value, sorted(red))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Checks require assertions enabled')
    check()
    example()
    neighborhood_example()
