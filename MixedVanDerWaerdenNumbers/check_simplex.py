"""Integer checks for MULTIDIMENSIONAL.md. Run with python3 (assertions on)."""


from fractions import Fraction
from math import gcd


def smooth(limit):
    y, v = 0, 1
    while v <= limit:
        x, w = 0, v
        while w <= limit:
            yield w, x, y
            x, w = x + 1, w * 2
        y, v = y + 1, v * 3


def thresholds(d, limit):
    """Infinite packing bound truncated at limit."""
    w = 2**d
    while w <= 3**d:
        if w <= limit:
            yield w
        w *= 3
    w = max(3**d, 2 * (w // 3))
    while w <= limit:
        yield w
        w *= 2


def parameters(d, X):
    m = (X // 3**d).bit_length() - 1
    rows = []
    v = X // 2**d
    while v:
        rows.append(v.bit_length() - 1)
        v //= 3
    b = sum(i > m for i in rows)
    return m, rows, b


def pairs(m, rows, b):
    """Match high diagonal labels with pairs of unused column labels."""
    used = set(rows[b:])
    high = sorted(i for i in used if i >= b)
    h = len(high)
    if not h:
        return []
    low = [i for i in range(b) if i not in used]
    assert len(low) >= 2*h
    choices = sorted(zip(low[-2*h:-h], reversed(low[-h:])), key=sum)
    triples = [(i, j, s) for (i, j), s in zip(choices, high)]
    assert all(i+j+1 >= s and j >= 2*(m+1-b) for i, j, s in triples)
    return triples


def construct(d, X):
    """Cover the three directions, allowing x >= 2d to be deleted separately."""
    m, rows, b = parameters(d, X)
    triples = pairs(m, rows, b)
    moved = {j: (i, s) for i, j, s in triples}
    used = set(rows[b:])
    cover = {(rows[j], j) for j in range(b, len(rows))}
    for j in range(b):
        if j in moved:
            i, s = moved[j]
            cover.update(((d + s - j, j), (i, j)))
            used.add(i)
        else:
            cover.add((d, j))
    cover.update((i, d) for i in range(m+1) if i not in used)
    return cover


def verify(d, X):
    cover = construct(d, X)
    assert len(cover) == len(list(thresholds(d, X))), (d, X)
    assert all(0 <= x < 2*d and 0 <= y and 2**x * 3**y <= X for x, y in cover)
    # Intersections with lines, indexed by x, y and x+y respectively.
    columns, rows, diagonals = {}, {}, {}
    for x, y in cover:
        columns.setdefault(x, []).append(y)
        rows.setdefault(y, []).append(x)
        diagonals.setdefault(x+y, []).append(y)
    for _, i, j in smooth(X // 2**d):
        if i < d:
            assert any(i <= x <= i+d for x in rows[j])
    for _, i, j in smooth(X // 3**d):
        assert any(j <= y <= j+d for y in columns[i])
        assert any(j <= y <= j+d for y in diagonals[d+i+j])


def exact_jumps(d, limit):
    """Independent exhaustive search using *all* pairs of smooth endpoints."""
    vertices = sorted(smooth(limit))
    edges = []
    jumps = []

    def possible(remaining, budget):
        if not remaining:
            return True
        if not budget:
            return False
        taken = set()
        count = 0
        for edge in remaining:
            if taken.isdisjoint(edge):
                taken.update(edge)
                count += 1
                if count > budget:
                    return False
        freq = {}
        for edge in remaining:
            for v in edge:
                freq[v] = freq.get(v, 0) + 1
        pick = min(remaining, key=lambda e: sum(freq[v] for v in e))
        return any(possible([e for e in remaining if v not in e], budget-1)
                   for v in sorted(pick, key=freq.get, reverse=True))

    for n, (w, x, y) in enumerate(vertices):
        before = len(edges)
        for _, i, j in vertices[:n]:
            if (x-i) % d == (y-j) % d == 0:
                edges.append(tuple((i+t*((x-i)//d), j+t*((y-j)//d))
                                   for t in range(d+1)))
        if len(edges) > before and not possible(edges, len(jumps)):
            jumps.append(w)
    return jumps


def first_occurrence(d, v):
    """Minimize the last term of a GP containing v, over all positive ratios > 1."""
    best = v * 2**d
    r = 2
    while r**d < best:
        for q in range(1, r):
            for i in range(d + 1):
                t = q**(d - i) * r**i
                if v % t == 0:
                    best = min(best, (v // t) * r**d)
        r += 1
    return best


def cross_bound(d, internal):
    # Search a finite selection of smooth multipliers, without assuming optimality.
    if d == 2:
        m, p, q = 210, 11, 13
        excluded = {1, 2, 3, 5, 7, 10, 14}
        # SmoothProof.units_seven and SmoothProof.ticks use downward rounding.
        internal = 1 - Fraction(99451298971 * 8, 35 * 10**11) - Fraction(269678362, 10**11)
    else:
        m, p, q = 6, 5, 7
        excluded = set()
    phi = sum(gcd(i, m*p) == 1 for i in range(m*p))
    pairs = []
    gain = Fraction()
    for v in range(1, 106):
        if v in excluded or m**16 % v:
            continue
        h = first_occurrence(d, v)
        if q**d * v < p**d * h:
            pairs.append((v, h))
            gain += Fraction(phi, m*p) * (Fraction(1, q**d * v) - Fraction(1, p**d * h))
    improved = internal - gain
    ceiling = -(-improved.numerator * 10**9 // improved.denominator)
    assert ceiling == {2: 769934916, 3: 917860609, 4: 964415746, 5: 982947616}[d]
    print(f"  ratio {q}/{p}, {pairs}, gain = {gain}, bound <= 0.{ceiling:09d}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for d in range(2, 104):
        limit = 4**d - 1
        jumps = list(thresholds(d, limit))
        for X, _, _ in smooth(limit):
            m, rows, b = parameters(d, X)
            assert b+m+1 == sum(w <= X for w in jumps)
            if d >= 35 or m < b or b >= 5*(m+1-b)+5:
                pairs(m, rows, b)
                if d <= 40:
                    verify(d, X)
    print("Pairing conditions verified at all smooth breakpoints for 35 <= d <= 103.")
    for d in range(2, 11):
        limit = 4**d - 1
        jumps = exact_jumps(d, limit)
        packing = list(thresholds(d, limit))
        assert len(jumps) >= len(packing)
        assert all(a <= b for a, b in zip(jumps, packing))
        print("k =", d+1, "exact jumps:", jumps)

    for d, limit in [(2, 144), (3, 1024), (4, 1024), (5, 4096)]:
        jumps = exact_jumps(d, limit)
        bound = 1 - sum(Fraction(1, 3*x) for x in jumps)
        ceiling = -(-bound.numerator * 10**9 // bound.denominator)
        print(f"k = {d+1}, X <= {limit}: {jumps}, bound = {bound} <= 0.{ceiling:09d}")
        cross_bound(d, bound)
