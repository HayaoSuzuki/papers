"""Check the finite colorings for up to five enlarged parts in F40 and F55."""
from itertools import combinations

from check_circulants import S40, S55, require, triangle_free


# For a bipartite set of five vertices use rotations of the listed masks.
BIPARTITE = {
    40: (0x2AAAA55555, 0x2AAAAB5555, 0x2AAD52AD55, 0x18C6AB8E55, 0x15CE338CE3),
    55: (0x15555555555555, 0x152A952AD56AD5, 0x152A95AAD56A55,
         0x551E178BC5E8F, 0x3A2E0F87C3E1F, 0x3A2E0E8BC3E1F,
         0x3A1D0F85C3D57, 0x3D1E1543C5E2F, 0x550F178BD1E8F),
}


def degree(adj, mask, i):
    return (adj[i] & (mask if (mask >> i) & 1 else ~mask)).bit_count()


def total(adj, mask):
    return sum(degree(adj, mask, i) for i in range(len(adj))) // 2


def check_sets(adj):
    """For each pair, precompute a bit set of all acceptable colorings."""
    n = len(adj)
    allowed = [[0]*n for _ in range(n)]
    for t, seed in enumerate(BIPARTITE[n]):
        cost = total(adj, seed)
        slack = n*n-25*cost
        require(slack >= 0, "baseline cut")
        good = [i for i in range(n)
                if max(0, 25*degree(adj, seed, i)-2*n)**2 <= 4*slack]
        for i, j in combinations(good, 2):
            if adj[i] & (1 << j) and ((seed >> i) ^ (seed >> j)) & 1 == 0:
                continue
            for r in range(n):
                a, b = sorted(((i+r) % n, (j+r) % n))
                allowed[a][b] |= 1 << (t*n+r)

    # Translation sends any five-set to one containing zero.
    pentagons = 0
    checked = 0
    for tail in combinations(range(1, n), 4):
        vertices = (0, *tail)
        bits = sum(1 << i for i in vertices)
        if all((adj[i] & bits).bit_count() == 2 for i in vertices):
            pentagons += 1
            continue
        choices = allowed[0][tail[0]]
        for i, j in combinations(vertices, 2):
            choices &= allowed[i][j]
        require(choices, ("uncovered set", vertices))
        checked += 1
    print(f"{n}: {checked} bipartite five-sets containing zero")
    return pentagons


def extension(adj, cycle):
    """Find and verify an extension with cycle[0:2] the only uncut pair."""
    n = len(adj)
    fixed = sum(1 << i for i in cycle)
    ones = (1 << cycle[2]) | (1 << cycle[4])
    limits = {i: (3 if n == 40 else 4 + int(i in cycle[:2])) for i in cycle}
    free = [i for i in range(n) if not fixed & (1 << i)]
    near = {i: [j for j in cycle if adj[i] & (1 << j)] for i in free}
    # Deterministic starting colorings. Penalize each excess incidence by 8.
    # Only the independently checked final inequalities enter the proof.
    for seed in range(16):
        mask = (seed*0x9E3779B97F4A7C15 & ((1 << n)-1) & ~fixed) | ones
        while True:
            best, vertex = 0, None
            for i in free:
                gain = 2*degree(adj, mask, i)-adj[i].bit_count()
                for j in near[i]:
                    excess = degree(adj, mask, j)-limits[j]
                    if ((mask >> i) ^ (mask >> j)) & 1:
                        gain -= 8*int(excess >= 0)
                    else:
                        gain += 8*int(excess > 0)
                if gain > best:
                    best, vertex = gain, i
            if not best:
                break
            mask ^= 1 << vertex
        if (mask & fixed == ones and 25*total(adj, mask) <= n*n and
                all(degree(adj, mask, i) <= limits[i] for i in cycle)):
            return
    raise ArithmeticError(("missing extension", cycle))


def verify(n, steps):
    triangle_free(n, steps)
    adj = [sum((1 << ((i+d) % n)) | (1 << ((i-d) % n)) for d in steps)
           for i in range(n)]
    expected = check_sets(adj)
    # Specify a distinguished edge. Translate and orient it as (0,d)
    # with d positive in the step list. Enumerate the other three vertices.
    count = 0
    for d in steps:
        for b in range(1, n):
            if not adj[d] & (1 << b):
                continue
            for c in range(n):
                if c == d or not adj[b] & (1 << c):
                    continue
                for e in range(n):
                    if adj[c] & adj[0] & (1 << e):
                        cycle = (0, d, b, c, e)
                        require(len(set(cycle)) == 5, "not simple")
                        extension(adj, cycle)
                        count += 1
    # Both counts equal five times the total pentagon count divided by n.
    require(count == expected, "inconsistent pentagon enumeration")
    print(f"{n}: {count} pentagons with a distinguished edge, up to translation")


if __name__ == "__main__":
    verify(40, S40)
    verify(55, S55)
