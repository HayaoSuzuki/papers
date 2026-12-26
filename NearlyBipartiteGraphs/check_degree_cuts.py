"""Exact orbit sums for the two cut tests without a proper coloring.

Only the standard library is needed. Position 0 in the seven-position
calculation is a fixed marker. All other positions can be permuted.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product
from pathlib import Path

UNIT = 600_000  # clears 100000, 2 and 3 * 40^2
SCALE = 10**24
B = 3999 * (UNIT // 100_000)


def bits(n):
    return n * (n - 1) // 2


def edge(i, j):
    return 1 << (bits(max(i, j)) + min(i, j))


def relabel(g, order):
    """The i-th position in g is moved to order[i]."""
    return sum(edge(order[i], order[j]) for i, j in combinations(range(len(order)), 2)
               if g & edge(i, j))


def swap_table(n, pos):
    """Apply an adjacent transposition via two lookups on disjoint bits."""
    order = list(range(n))
    order[pos], order[pos+1] = order[pos+1], order[pos]
    maps = [[0], [0]]
    for j in range(1, n):
        for i in range(j):
            table = maps[int(bits(j) + i >= 14)]
            bit = edge(order[i], order[j])
            table.extend([x | bit for x in table])
    return maps


def orbits(n, fixed):
    """Extend one representative of each smaller orbit by an independent set."""
    if n == 1:
        yield {0}
        return
    forbidden = [sum(edge(i, j) for i, j in combinations(range(n-1), 2)
                     if mask >> i & mask >> j & 1) for mask in range(1 << (n-1))]
    todo = {g | (mask << bits(n-1)) for prev in orbits(n-1, fixed)
            for g in [min(prev)] for mask, pairs in enumerate(forbidden) if not g & pairs}
    swaps = [swap_table(n, i) for i in range(fixed, n-1)]
    while todo:
        start = todo.pop()
        seen, queue = {start}, [start]
        for g in queue:
            lo, hi = g & 16383, g >> 14
            for low, high in swaps:
                z = low[lo] | high[hi]
                if z not in seen:
                    seen.add(z)
                    queue.append(z)
        todo.difference_update(seen)
        yield seen


def square(table, n, r, t, entries):
    """Expand the two disjoint extensions, allowing every order on each."""
    k = (n-r)//2
    assert k > 0 and r+2*k == n and entries and len(entries) % 2 == 0
    left, right = {}, {}
    for code, value in zip(entries[::2], entries[1::2]):
        assert 0 <= code < 1 << bits(r+k) and code % (1 << bits(r)) == t
        for p in permutations(range(r, r+k)):
            a = relabel(code, (*range(r), *p))
            b = relabel(code, (*range(r), *(i+k for i in p)))
            assert left.setdefault(a, value) == right.setdefault(b, value) == value
    for a, x in left.items():
        for b, y in right.items():
            table[a | b] += UNIT * x * y


def cut(table, r, t, mask, weight, threshold=B):
    """One root event, followed by an ordered edge probe."""
    assert 0 <= mask < 1 << (1 << r) and weight > 0
    for i, j in product(range(1 << r), repeat=2):
        g = t | (i << bits(r)) | (j << bits(r+1))
        mono = ((mask >> i) & 1) == ((mask >> j) & 1)
        table[g] -= weight * threshold
        table[g | edge(r, r+1)] += weight * (mono * (UNIT//2) - threshold)


def tables(path, fixed):
    n = 8 - fixed
    rows = path.read_text().splitlines()
    name, target, scalar = rows[0].split()
    assert (name, int(target)) == (('alpha', 46300) if fixed else ('variance', 600))
    scalar = int(scalar)
    assert (scalar == 0 if fixed else scalar > 0)
    score = defaultdict(Counter)
    if not fixed:
        for g in range(1 << bits(4)):
            x, y, z = (int(bool(g & e)) for e in (edge(0, 1), edge(0, 2), edge(2, 3)))
            moment = UNIT*x*(y-z) + (UNIT//4800)*(40*x-11)*(40*z-11)
            score[63][g] += scalar * (moment - 3*UNIT//500)
    counts = Counter()
    for line in rows[1:]:
        kind, *raw = line.split()
        values = list(map(int, raw))
        counts[kind] += 1
        if kind == 'E':
            t, w = values
            assert fixed and 0 <= t < 1 << bits(6)
            table = score[((1 << bits(6))-1) | edge(0, 6)]
            table[t] -= w * (463*UNIT//1000)
            table[t | edge(0, 6)] += w * (537*UNIT//1000)
            continue
        r, t, *entries = values
        assert fixed <= r <= n-2 and 0 <= t < 1 << bits(r)
        if kind == 'C':
            cut(score[(1 << bits(r+2))-1], r, t, *entries)
        else:
            assert kind == 'Q'
            m = (r+n)//2
            cross = sum(edge(i, j) for i in range(r, m) for j in range(m, n))
            square(score[((1 << bits(n))-1) ^ cross], n, r, t, entries)
    return counts, [(mask, dict(table)) for mask, table in score.items()]


def check(filename, fixed):
    counts, data = tables(Path(__file__).with_name(filename), fixed)
    total = classes = 0
    upper = None
    for orbit in orbits(8-fixed, fixed):
        total += len(orbit)
        classes += 1
        value = sum(table.get(g & mask, 0) for g in orbit for mask, table in data)
        avg = Fraction(value, len(orbit)*UNIT*SCALE)
        upper = avg if upper is None else max(upper, avg)
    assert (total, classes) == ((133501, 431) if fixed else (4682270, 410))
    assert upper < 0
    print(filename, counts, total, classes, 'upper', upper, 'margin', -upper*10**9 // 1)


def degree_cut(weights, adj, independent=None):
    """Return (unnormalized cost, red vertices) for either test.

    Use positive integer or rational weights and a sequence of neighbor sets
    indexed from 0. Pass an independent set of mass at least 463/1000 for the
    first test. Omitting it selects the degree test.
    """
    n = len(weights)
    total = sum(weights)
    assert n and len(adj) == n and min(weights) > 0
    assert all(u not in adj[u] and all(u in adj[v] and adj[u].isdisjoint(adj[v])
               for v in adj[u]) for u in range(n))
    partial = None
    marked = None
    if independent is not None:
        marked = set()
        group = set(independent)
        assert group <= set(range(n)) and all(group.isdisjoint(adj[v]) for v in group)
        need = 463 * total
        for v in sorted(group):
            if need <= 0:
                break
            marked.add(v)
            need -= 1000 * weights[v]
            if need < 0:
                partial = v
        if need > 0:
            raise ValueError("Independent set too small")
        filename = 'independent_cuts.txt'
    else:
        deg = [sum(weights[j] for j in nb) for nb in adj]
        D = Fraction(sum(w*d for w, d in zip(weights, deg)), total**2)
        var = sum(w*(Fraction(d, total)-D)**2 for w, d in zip(weights, deg)) / total
        if var + (D-Fraction(11, 40))**2/3 < Fraction(3, 500):
            raise ValueError("Degree condition fails")
        filename = 'variance_cuts.txt'
    rows = Path(__file__).with_name(filename).read_text().splitlines()
    return listed_cut(weights, adj, rows, marked, partial)


def listed_cut(weights, adj, rows, marked=None, partial=None, *, required=True, threshold=B):
    """Try the C rows. The optional partial vertex also has an unmarked twin."""
    n = len(weights)
    total = sum(weights)
    edges = [(u, v, weights[u]*weights[v]) for u in range(n) for v in adj[u] if u < v]
    vertices = list(range(n))
    fixed = int(marked is not None)
    if partial is not None:
        assert fixed and partial in marked
        vertices.append(partial)
    if not fixed:
        marked = set()

    def extensions(roots, r, t):
        j = fixed + len(roots)
        if j == r:
            yield roots
            return
        for i, v in enumerate(vertices):
            if fixed and (i in marked) != bool(t & edge(0, j)):
                continue
            if all((v in adj[u]) == bool(t & edge(k, j))
                   for k, u in enumerate(roots, fixed)):
                yield from extensions((*roots, v), r, t)

    for line in rows:
        if not line.startswith('C '):
            continue
        r, t, mask, _ = map(int, line.split()[1:])
        for roots in extensions((), r, t):
            red = set()
            for i, v in enumerate(vertices):
                label = int(i in marked) + sum(1 << k for k, u in enumerate(roots, fixed)
                                               if u in adj[v])
                if mask >> label & 1:
                    red.add(i)
            options = [red.intersection(range(n))]
            if len(vertices) > n:
                options.append(options[0] ^ {vertices[-1]})
            for side in options:
                cost = sum(w for u, v, w in edges if (u in side) == (v in side))
                if UNIT*cost < threshold*total**2:
                    return cost, side
    if required:
        raise AssertionError('No certified cut found')
    return None


def mycielski(adj):
    n = len(adj)
    return ([row | {v+n for v in row} for row in adj] +
            [row | {2*n} for row in adj] + [set(range(n, 2*n))])


def examples():
    base = mycielski([{(i-1) % 5, (i+1) % 5} for i in range(5)])
    adj = mycielski(base)
    for extra, alpha, edges, moment in [
        ([21, 22], 12, 89, Fraction(427873, 75_000_000)),
        ([0, 0], 11, 87, Fraction(456097, 75_000_000)),
        ([16, 22, 22], 12, 99, Fraction(827041, 137_092_800)),
    ]:
        w = [1+extra.count(i) for i in range(23)]
        d = [sum(w[v] for v in row) for row in adj]
        n = sum(w)
        assert sum(x*y for x, y in zip(w, d)) == 2*edges
        D = Fraction(2*edges, n*n)
        variance = sum(x*(Fraction(y, n)-D)**2 for x, y in zip(w, d))/n
        assert variance + (D-Fraction(11, 40))**2/3 == moment
        assert (variance >= Fraction(3, 500)) == (extra == [0, 0])
        # Fix the original vertices. The remaining choice is the apex
        # or all shadows whose neighborhoods avoid the selected vertices.
        sizes = []
        for mask in range(1 << 11):
            chosen = {i for i in range(11) if mask >> i & 1}
            if all(base[i].isdisjoint(chosen) for i in chosen):
                shadows = sum(w[i+11] for i in range(11) if base[i].isdisjoint(chosen))
                sizes.append(sum(w[i] for i in chosen) + max(w[22], shadows))
        assert len(sizes) == 103 and max(sizes) == alpha
        independent = 1000*alpha >= 463*n
        assert independent == (moment < Fraction(3, 500))
        cost, red = degree_cut(w, adj, range(11, 22) if independent else None)
        assert cost == sum(w[u]*w[v] for u in range(23) for v in adj[u]
                           if u < v and (u in red) == (v in red))
        assert 100_000 * cost < 3999 * n*n
        print(n, 'vertices, independence number', alpha, 'cut cost', cost)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Checks require assertions enabled')
    check('independent_cuts.txt', 1)
    check('variance_cuts.txt', 0)
    examples()
