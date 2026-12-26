"""Check cut certificates indexed by a triangle-free residual graph.

Python 3.10 or later, with assertions enabled. All calculations are integral.
"""

from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, permutations
from operator import mul
from pathlib import Path

DEN = 20000
BOUND = 800
DENSITY = 3197


def bit(i, j):
    i, j = sorted((i, j))
    assert i < j
    return 1 << (j * (j - 1) // 2 + i)


def codes(k):
    for t in range(1 << (k * (k - 1) // 2)):
        if not any(
            t & bit(i, j) and t & bit(j, u) and t & bit(i, u)
            for i, j, u in combinations(range(k), 3)
        ):
            yield t


def rename(t, p):
    return sum(
        bit(p[i], p[j]) for i, j in combinations(range(len(p)), 2) if t & bit(i, j)
    )


def neighbors(n, edges):
    adj = [set() for _ in range(n)]
    for i, j in edges:
        adj[i].add(j)
        adj[j].add(i)
    return adj


def target(k, t):
    base = {(i, j) for i, j in combinations(range(k), 2) if t & bit(i, j)}
    sets = [
        s for s in range(1 << k) if not any((s >> i) & (s >> j) & 1 for i, j in base)
    ]
    h = len(sets)
    n = k + 2 * h
    edges = set(base)
    for j, s in enumerate(sets):
        a = k + j
        for i in range(k):
            if s >> i & 1:
                edges.update(((i, a), (i, a + h)))
        for u, q in enumerate(sets):
            if not q & s:
                edges.add((a, k + h + u))
    auto = [(*range(k), *range(k + h, n), *range(k, k + h))]
    for p in permutations(range(k)):
        if rename(t, p) != t:
            continue
        left = [
            k + sets.index(sum((s >> i & 1) << p[i] for i in range(k))) for s in sets
        ]
        auto.append((*p, *left, *(a + h for a in left)))
    for p in auto:
        assert sorted(p) == list(range(n))
        assert {tuple(sorted((p[i], p[j]))) for i, j in edges} == edges
    adj = neighbors(n, edges)
    assert len(set(map(frozenset, adj))) == n
    assert all(
        adj[i].isdisjoint(adj[j]) == ((i, j) in edges)
        for i, j in combinations(range(n), 2)
    )
    return n, edges, auto


def orbits(n, degree, auto):
    index = {}
    for t in combinations_with_replacement(range(n), degree):
        if t in index:
            continue
        pending = [t]
        index[t] = t
        while pending:
            u = pending.pop()
            for p in auto:
                v = tuple(sorted(p[i] for i in u))
                if v not in index:
                    index[v] = t
                    pending.append(v)
                else:
                    assert index[v] == t
    return index


def add_quartics(index, totals, n, edges, forms, quadratics):
    pairs = list(combinations_with_replacement(range(n), 2))
    # Collect products of the linear forms with each cut or density constraint.
    if forms:
        cuts = [
            (
                v,
                None
                if mask is None
                else [(i, j) for i, j in edges if not ((mask >> i) ^ (mask >> j)) & 1],
            )
            for mask, v in forms
        ]
        for i, j in pairs:
            common = 0
            add = Counter()
            for v, same in cuts:
                w = v[i] * v[j] * (1 if i == j else 2)
                if same is None:
                    common += w * DENSITY
                    for e in edges:
                        add[e] -= w
                else:
                    common -= w * BOUND
                    for e in same:
                        add[e] += w
            for a, b in pairs:
                c = common * (1 if a == b else 2) + DEN * add[a, b]
                totals[index[tuple(sorted((i, j, a, b)))]] += c
    if quadratics:
        columns = list(zip(*quadratics, strict=True))
        for u, (i, j) in enumerate(pairs):
            for r in range(u + 1):
                a, b = pairs[r]
                c = sum(map(mul, columns[u], columns[r]))
                totals[index[tuple(sorted((i, j, a, b)))]] += (
                    DEN * c * (1 if r == u else 2)
                )


def verify(k, t, degree, lines):
    n, edges, auto = target(k, t)
    assert degree in (3, 4)
    terms = defaultdict(Counter)
    counts = Counter()
    forms = []
    quadratics = []
    for line in lines:
        tag, *fields = line.split()
        v = list(map(int, fields))
        counts[tag] += 1
        if tag in ("A", "H", "P"):
            assert degree == 4 and any(v)
            if tag == "P":
                assert len(v) == n * (n + 1) // 2
                quadratics.append(v)
            elif tag == "A":
                mask, *coeff = v
                assert 0 <= mask < 1 << n and not mask & 1
                assert len(coeff) == n and any(coeff)
                forms.append((mask, coeff))
            else:
                assert len(v) == n
                forms.append((None, v))
            continue
        root = tuple(v[: degree - 2])
        assert root == tuple(sorted(root)) and 0 <= root[0] <= root[-1] < n
        args = v[degree - 2 :]
        if tag == "C":
            mask, w = args
            assert w > 0 and 0 <= mask < 1 << n and not mask & 1
            terms[root][mask] += w
        elif tag == "D":
            (w,) = args
            assert w > 0
            terms[root][-1] += w
        else:
            assert tag == "Q" and len(args) == n and any(args)
            terms[root][tuple(args)] += 1
    index = orbits(n, degree, auto)
    totals = Counter()
    for root, row in terms.items():
        d = row[-1]
        common = DENSITY * d
        add = Counter()
        squares = []
        for key, w in row.items():
            if isinstance(key, tuple):
                squares.append((key, w))
            elif key >= 0:
                common -= BOUND * w
                for i, j in edges:
                    if ((key >> i) ^ (key >> j)) & 1 == 0:
                        add[i, j] += w
        for i, j in combinations_with_replacement(range(n), 2):
            c = common + DEN * sum(w * v[i] * v[j] for v, w in squares)
            if i != j:
                c *= 2
            if (i, j) in edges:
                c += DEN * (add[i, j] - d)
            totals[index[tuple(sorted((*root, i, j)))]] += c
    if forms or quadratics:
        add_quartics(index, totals, n, edges, forms, quadratics)
    assert set(totals) == set(index.values())
    high = max(totals.values())
    print(
        k,
        t,
        degree,
        n,
        len(edges),
        len(totals),
        counts["C"],
        counts["D"],
        counts["Q"],
        counts["A"],
        counts["H"],
        counts["P"],
        high,
        flush=True,
    )
    assert high < 0
    return len(totals), counts, high


def augmentation(capacity, source, sink):
    """Compute an integral flow and check a cut with the same value."""
    n = len(capacity)
    residual = [row[:] for row in capacity]
    value = 0
    while True:
        parent = {source: source}
        pending = [source]
        for u in pending:
            for v, w in enumerate(residual[u]):
                if w and v not in parent:
                    parent[v] = u
                    pending.append(v)
        if sink not in parent:
            assert value == sum(
                capacity[u][v] for u in parent for v in range(n) if v not in parent
            )
            return value
        path = []
        v = sink
        while v != source:
            path.append((parent[v], v))
            v = parent[v]
        delta = min(residual[u][v] for u, v in path)
        assert delta > 0
        value += delta
        for u, v in path:
            residual[u][v] -= delta
            residual[v][u] += delta


def min_cost(k, edges, x):
    """Fix the colors in the residue. Reverse the second side for the flow."""
    n = len(x)
    right = k + (n - k) // 2
    s, t = n, n + 1
    best = sum(x) ** 2
    for mask in range(0, 1 << k, 2):
        cap = [[0] * (n + 2) for _ in range(n + 2)]
        fixed = 0
        for i, j in edges:
            p = x[i] * x[j]
            if i >= k:
                assert i < right <= j
                cap[i][j] = cap[j][i] = p
            elif j < k:
                if ((mask >> i) ^ (mask >> j)) & 1 == 0:
                    fixed += p
            elif (mask >> i & 1) == (j >= right):
                cap[j][t] += p
            else:
                cap[s][j] += p
        best = min(best, fixed + augmentation(cap, s, t))
    return best


def pentagons(k, adj):
    """Every five-cycle meets the residue. Start at its least vertex."""
    out = set()
    for i in range(k):
        for a in adj[i]:
            for b in adj[a]:
                for c in adj[b]:
                    for v in adj[c] & adj[i]:
                        if min(a, b, c, v) > i:
                            mask = sum(1 << j for j in (i, a, b, c, v))
                            assert mask.bit_count() == 5
                            out.add(mask)
    return sorted(out)


def cover_cost(k, cycles, x):
    """Branch on a surviving cycle, using disjoint cycles for lower bounds."""
    contains = [
        sum(1 << j for j, c in enumerate(cycles) if c >> i & 1) for i in range(len(x))
    ]
    best = sum(x[:k])
    assert all(c & ((1 << k) - 1) for c in cycles)

    def search(left, free, cost):
        nonlocal best
        if cost >= best:
            return
        if not left:
            best = cost
            return
        pool = left
        bound = cost
        branch = None
        while pool:
            j = (pool & -pool).bit_length() - 1
            vertices = cycles[j] & free
            if not vertices:
                return
            options = []
            while vertices:
                i = (vertices & -vertices).bit_length() - 1
                vertices &= vertices - 1
                options.append(i)
                pool &= ~contains[i]
            bound += min(x[i] for i in options)
            if bound >= best:
                return
            if branch is None or len(options) < len(branch):
                branch = options
        # Earlier options are excluded in later branches.
        for i in branch:
            free &= ~(1 << i)
            search(left & ~contains[i], free, cost + x[i])

    search((1 << len(cycles)) - 1, (1 << len(x)) - 1, 0)
    return best


def three_colors(adj):
    def assign(palette):
        if not palette:
            return True
        v = min(palette, key=lambda i: (palette[i].bit_count(), -len(adj[i])))
        colors = palette.pop(v)
        while colors:
            one = colors & -colors
            colors -= one
            if assign(
                {j: (b & ~one if j in adj[v] else b) for j, b in palette.items()}
            ):
                return True
        return False

    return assign(dict.fromkeys(range(len(adj)), 7))


def example():
    k = 5
    n, edges, _ = target(k, 136)
    x = [5] * k + [2] * (n - k)
    adj = neighbors(n, edges)
    assert min(map(len, adj)) == 7
    assert not three_colors(adj)
    total = sum(x)
    mass = sum(x[i] * x[j] for i, j in edges)
    assert (n, total, mass) == (41, 97, 1298)
    assert 2486 * total**2 < 20000 * mass < 3197 * total**2
    cycles = pentagons(k, adj)
    assert len(cycles) == 7149
    hit = cover_cost(k, cycles, x)
    assert hit == 25
    for s, limit in ((200, 50), (210, 15), (216, 1)):
        assert 100 * s * total + limit * total**2 < 100000 * hit
    assert total**2 < 2500 * min(x[i] * x[j] for i, j in edges)
    cost = min_cost(k, edges, x)
    assert cost == 312 and 25 * cost < total**2
    print(
        "Example",
        total,
        "vertices,",
        mass,
        "edges, five-cycle cover",
        hit,
        "minimum cost",
        cost,
    )


def check(lines):
    """Cross off every labeled residue covered by each certificate."""
    residues = set(codes(5))
    todo = residues - {0}
    remaining = len(todo)
    header = None
    block = []
    types = 0
    monomials = 0
    worst = None
    counts = Counter()
    for line in lines:
        if header is None:
            tag, k, t, d = line.split()
            assert tag == "R"
            header = tuple(map(int, (k, t, d)))
            k, t, d = header
            assert k == 5 and t in todo and d in (3, 4)
            todo.difference_update(rename(t, p) for p in permutations(range(k)))
        elif line.strip() == ".":
            amount, rows, high = verify(*header, block)
            types += 1
            monomials += amount
            counts.update(rows)
            worst = high if worst is None else max(worst, high)
            header = None
            block = []
        else:
            block.append(line)
    assert header is None and not todo and types > 0
    print(
        len(residues), "triangle-free codes,", remaining, "covered by", types, "blocks"
    )
    print(monomials, "monomial orbits,", dict(counts), "maximum", worst)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    with Path(__file__).with_name("bipartite_remainder.txt").open() as source:
        check(source)
    example()
