"""Optimize the second side of a partial cut and test the separating family."""

from fractions import Fraction
from itertools import combinations

from check_partial_deletion import require

TARGET = Fraction(1, 25)


def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def mass(x, mask):
    return sum(x[i] for i in indices(mask))


def optimize_side(adj, x, v, b=TARGET):
    """Fix N(v) on one side. Return the optimum F_b and the opposite weights.

    adj uses bit masks, x uses positive rational weights and b must be positive.
    The value uses the original units and scales as the square of sum(x).
    """
    n = sum(x)
    a = adj[v]
    d = mass(x, a)
    slopes = sorted(
        (mass(x, neighbors) - 2 * mass(x, a & neighbors), i)
        for i, neighbors in enumerate(adj)
        if not (a >> i & 1)
    )
    s = d
    linear = sum(x[i] * mass(x, adj[i]) for i in indices(a))
    z = [0] * len(x)
    for slope, i in slopes:
        z[i] = min(x[i], max(0, n - s - Fraction(slope, 4 * b)))
        s += z[i]
        linear += slope * z[i]
        if z[i] < x[i]:
            break
    return Fraction(linear, 2) - b * s * (2 * n - s), tuple(z)


def brute_side(adj, x, v):
    """Enumerate each box edge. Compute the linear cost directly from edges."""
    total = sum(x)
    a = adj[v]
    outside = ((1 << len(x)) - 1) ^ a
    edges = [(i, j) for i in range(len(x)) for j in indices(adj[i]) if i < j]
    best = None
    mask = outside
    while True:
        s = mass(x, a | mask)
        # The integer Q is 50 times F. Edges inside the second side cost
        # their full weight, edges across the selected sides cost zero.
        q = -2 * s * (2 * total - s)
        slopes = [0] * len(x)
        for i, j in edges:
            ci = (a >> i & 1) - (mask >> i & 1)
            cj = (a >> j & 1) - (mask >> j & 1)
            q += 25 * abs(ci + cj) * x[i] * x[j]
            slopes[i] += 25 * (1 - 2 * (a >> j & 1)) * x[j]
            slopes[j] += 25 * (1 - 2 * (a >> i & 1)) * x[i]
        best = q if best is None else min(best, q)
        for i in indices(outside ^ mask):
            slope = slopes[i] - 4 * (total - s)
            if -4 * x[i] < slope < 0:
                best = min(best, q - Fraction(slope**2, 8))
        if not mask:
            break
        mask = (mask - 1) & outside
    return best


def small_graphs():
    x = (1, 3, 2, 4, 1)
    pairs = list(combinations(range(len(x)), 2))
    count = splits = 0
    for code in range(1 << len(pairs)):
        adj = [0] * len(x)
        for k in indices(code):
            i, j = pairs[k]
            adj[i] |= 1 << j
            adj[j] |= 1 << i
        if any(adj[i] & adj[j] for i, j in pairs if adj[i] >> j & 1):
            continue
        for v in range(len(x)):
            f, z = optimize_side(adj, x, v)
            require(50 * f == brute_side(adj, x, v), "minimum with one side fixed")
            t = sum(z)
            threshold = 2 * TARGET * (sum(x) - mass(x, adj[v]) - t)
            split = sum(0 < w < xi for w, xi in zip(z, x))
            require(split <= 1, "too many splits")
            splits += split
            for i in range(len(x)):
                if adj[v] >> i & 1:
                    require(z[i] == 0, "sides intersect")
                    continue
                r = Fraction(mass(x, adj[i]), 2) - mass(x, adj[v] & adj[i])
                require(0 <= z[i] <= x[i], "infeasible weight")
                require(r <= threshold or z[i] == 0, "upper threshold")
                require(r >= threshold or z[i] == x[i], "lower threshold")
            count += 1
    require(count == 1940 and splits, "incomplete small graph check")
    print(f"{count} rooted graphs checked by exhaustive minimization, {splits} splits")


BASE = [sum(1 << ((i + j) % 13) for j in (1, 5, 8, 12)) for i in range(13)]
OTHER = {0, 4, 6, 7, 9}
REMAINDER = {2, 3, 10, 11}


def base_check():
    whole = (1 << 13) - 1
    independent = []
    for a in range(whole + 1):
        if all(not BASE[i] & a for i in indices(a)):
            independent.append(a)
    require(len(set(BASE)) == 13 and all(a in independent for a in BASE), "base")
    for i in range(13):
        for j in indices(whole ^ BASE[i]):
            require(BASE[i] & BASE[j], "missing common neighbor")
    require(max(map(int.bit_count, independent)) == 4, "independence number")
    table = [None] + [10**6] * 8
    count = 0
    for a in independent:
        for b in independent:
            if a & b or not (a | b):
                continue
            s = (a | b).bit_count()
            m = sum((BASE[i] & b).bit_count() for i in indices(a))
            table[s] = min(table[s], 48 * s + 2 * s * s - 50 * m)
            count += 1
    require(table[1:] == [50, 54, 62, 24, 40, 10, 34, 12], "proper supports")
    value, z = optimize_side(BASE, (1,) * 13, 0)
    require(z == tuple(int(i in OTHER) for i in range(13)), "opposite side")
    require(50 * value == -6, "optimized value")
    require(set(indices(BASE[0])) | OTHER == set(range(13)) - REMAINDER, "remainder")
    require(
        all(len(set(indices(BASE[i])) & REMAINDER) == 2 for i in REMAINDER), "cycle"
    )
    print(f"{count} ordered pairs of independent sets, minimum 10, optimized value -6")


def family_check(m=12):
    """Use masks for entire classes and bit positions, avoiding a dense matrix."""
    k = 1 << m
    h = 26 * m
    n = 13 * k + h
    require(10 * h <= k, "exceptional weight")
    block = (1 << k) - 1
    whole = (1 << (13 * k)) - 1

    def union(classes):
        return sum(block << (i * k) for i in classes)

    old = [union(indices(mask)) for mask in BASE]
    digits = [sum(1 << i for i in range(k) if i >> j & 1) for j in range(m)]
    signatures = {
        sum(((bits >> i) & 1) << j for j, bits in enumerate(digits)) for i in range(k)
    }
    require(len(signatures) == k, "old twins in a single class")

    # Vertex 2l+b (within each group) sees exactly the old labels with bit l=b.
    attached = []
    for i in range(13):
        for bits in digits:
            for bit, offsets in enumerate(((2, 4, 6), (3, 7, 9))):
                full = [(i + j) % 13 for j in offsets]
                partial = (bits if bit else block ^ bits) << (i * k)
                mask = partial | union(full)
                require(mask.bit_count() == 7 * k // 2, "old degree of a new vertex")
                dominated = old[i]
                for j in full:
                    dominated |= old[j]
                require(not mask & dominated, "two old vertices in a triangle")
                require(
                    (mask | dominated) & (whole ^ (block << (i * k)))
                    == whole ^ (block << (i * k)),
                    "missing old witness",
                )
                attached.append(mask)
    require(len(set(old + attached)) == 13 + h, "equal old neighborhoods")
    new = [1 << (i ^ 1) for i in range(h)]
    for i, mask in enumerate(attached):
        require(not mask & attached[i ^ 1], "overlap on a paired edge")
        k0 = (i // (2 * m)) * k
        require(
            (mask | attached[i ^ 1]) >> k0 & block == block, "missing paired witness"
        )
    for i, j in combinations(range(h), 2):
        if not (attached[i] & attached[j] or new[i] & new[j]):
            new[i] |= 1 << j
            new[j] |= 1 << i
    for i, j in combinations(range(h), 2):
        common = attached[i] & attached[j] or new[i] & new[j]
        require(bool(new[i] >> j & 1) != bool(common), "maximality or triangle")

    # Use the full neighborhood of label 0 in class 0 and the proposed
    # opposite side. Count the monochromatic and boundary edges directly.
    a = old[0]
    b = union(OTHER)
    exceptional_a = sum(1 << i for i in range(h) if attached[i] & 1)
    s = (a | b).bit_count() + exceptional_a.bit_count()
    chosen = set(indices(BASE[0])) | OTHER
    inside = boundary = 0
    for i, j in combinations(range(13), 2):
        if not BASE[i] >> j & 1:
            continue
        inside += k**2 * (i in OTHER and j in OTHER)
        boundary += k**2 * ((i in chosen) != (j in chosen))
    for i, mask in enumerate(attached):
        if exceptional_a >> i & 1:
            require(not mask & a and not new[i] & exceptional_a, "first side")
            boundary += (mask & (whole ^ (a | b))).bit_count() + new[i].bit_count()
        else:
            boundary += (mask & (a | b)).bit_count()
    q = 50 * inside + 25 * boundary - 2 * s * (2 * n - s)
    require(q < 0 and inside == 2 * k**2, "partial cut cost")
    require(25 * (4 * k * h + h * (h - 1) // 2) < (n - s) ** 2, "residual bound")

    # The two orientations of the residual cycle and remaining new vertices.
    costs = []
    for orientation in (0, 1):
        red = a | union(({2, 11}, {3, 10})[orientation])
        extra = exceptional_a if orientation else (1 << h) - 1
        cost = sum(
            k**2
            for i, j in combinations(range(13), 2)
            if BASE[i] >> j & 1 and (red >> (i * k) & 1) == (red >> (j * k) & 1)
        )
        for i, mask in enumerate(attached):
            color = extra >> i & 1
            cost += (mask & (red if color else whole ^ red)).bit_count()
            cost += sum(j < i and (extra >> j & 1) == color for j in indices(new[i]))
        costs.append(cost)
    require(25 * min(costs) < n**2, "explicit bipartization")
    print(f"{n} vertices, {h} new vertices, scaled slack {q}, cut cost {min(costs)}")


if __name__ == "__main__":
    small_graphs()
    base_check()
    family_check()
