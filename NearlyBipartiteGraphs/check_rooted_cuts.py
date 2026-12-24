"""Integer certificates for the rooted colorings and their cubic obstruction.

Each block in rooted_cuts.txt starts with 'order kind count', followed by
count lines of hexadecimal masks and integer multiplicities (total S).
Bit i colors vertex i. The next n lines give the upper triangle of 2S Q,
including the diagonal. The final '40 barrier' block gives the upper
triangle of H directly. No optimizer or floating-point arithmetic is used.
"""
from collections import Counter
from fractions import Fraction
from pathlib import Path

from check_circulants import S40, S55, check_psd, require, triangle_free

S = 10**10
# Order, bound, alpha, beta, gamma (each in units 1/S), limit on 2M or
# 2M_F in millionths. The ratio bound instead improves the edgewise factor.
ROWS = (
    (40, "ratio", 2829500000, 0,        2250000000, None),
    (40, "sub",   2546820000, 39403000, 2546820000, 283174),
    (40, "full",  2335120000, 65074700, 1050000000, 286859),
    (40, "low",   2334600000, 65133000, 1000000000, 286873),
    (40, "high",  2338500000, 64571000, 1000000000, 286873),
    (55, "ratio", 2842700000, 0,        2390000000, None),
    (55, "sub",   2607040000, 32322500, 2607040000, 282065),
    (55, "full",  2534831000, 39783950, 1530000000, 284213),
)


def read_matrix(lines, n):
    matrix = [[0]*n for _ in range(n)]
    for i in range(n):
        row = list(map(int, next(lines).split()))
        require(len(row) == n-i, "wrong triangle width")
        for j, entry in enumerate(row, i):
            matrix[i][j] = matrix[j][i] = entry
    check_psd([row[:] for row in matrix])
    return matrix


def edges_of(n):
    steps = {40: S40, 55: S55}[n]
    triangle_free(n, steps)
    return [(i, (i+d) % n) for d in steps for i in range(n)]


def charges(lines, n, edges, count):
    """Numerators of p_ij over 2S, conditional on root zero."""
    costs = Counter()
    total = 0
    for _ in range(count):
        mask, weight = next(lines).split()
        m, w = int(mask, 16), int(weight)
        require(0 <= m < 1 << n and w > 0, "invalid weighted coloring")
        total += w
        for sign in (1, -1):
            color = [(m >> (sign*i % n)) & 1 for i in range(n)]
            for i, j in edges:
                if color[i] == color[j]:
                    costs[i, j] += w
    require(total == S, "mask normalization")
    return costs


def extra(kind, i, j):
    """2S times the extra cubic coefficient on the specified parity branch."""
    if kind == "low":
        cosine = (1, 0, -1, 0)
        # 2S * 0.000564 * (0.41 A - C)
        return 112800 * (41*cosine[i % 4] - 100*cosine[(i+j) % 4])
    if kind == "high":
        # 2S * 0.0002715 * (D² - 0.41²), after homogenizing
        return 543 * (10000*(-1)**i - 41**2)
    return 0


def verify_row(lines, n, kind, alpha, beta, gamma, limit):
    order, tag, count = next(lines).split()
    require((int(order), tag) == (n, kind), "wrong block")
    edges = edges_of(n)
    p = charges(lines, n, edges, int(count))
    q = read_matrix(lines, n)
    # Expand 2S times the cubic over actual vertices, including repeated
    # indices. Q uses ordered pairs. Each edge contributes only once.
    slack = Counter()
    for r in range(n):
        shift = [(r+i) % n for i in range(n)]
        for i in range(n):
            for j in range(n):
                key = tuple(sorted((r, shift[i], shift[j])))
                slack[key] += 2*beta - q[i][j] - extra(kind, i, j)
        for i, j in edges:
            key = tuple(sorted((r, shift[i], shift[j])))
            slack[key] -= max(p[i, j], 2*gamma) - 2*alpha
    require(len(slack) == n*(n+1)*(n+2)//6, "incomplete cubic")
    require(min(slack.values()) >= 0, f"negative coefficient: {min(slack, key=slack.get)}")

    rho = {40: Fraction(659, 2315), 55: Fraction(30683, 107265)}[n]
    require(0 <= gamma <= alpha, "invalid discount")
    if kind == "ratio":
        require(beta == 0 and alpha < rho*S, "no ratio improvement")
    else:
        require(kind != "sub" or alpha == gamma, "depends on completion")
        require(25*(alpha*limit + 2*10**6*beta) <= 2*10**6*S, "density limit")
        require(25*rho*limit > 2*10**6, "no density improvement")
    print(f"{n} {kind}: {count} masks, {len(slack)} coefficients, min {min(slack.values())}")


def check_cuts(n, edges, H, threshold):
    """Rule out every coloring of cost at most threshold by branching."""
    adj = [[] for _ in range(n)]
    for i, j in edges:
        adj[i].append((j, H[i][j]))
        adj[j].append((i, H[i][j]))
    red, blue = [0]*n, [0]*n

    def visit(left, bound):
        if bound > threshold:
            return
        if not left:
            raise ArithmeticError(f"cheap coloring: {bound}")
        v = max(left, key=lambda i: 4*(red[i]+blue[i]) + abs(red[i]-blue[i]))
        rest = left - {v}
        neighbors = [(i, w) for i, w in adj[v] if i in rest]
        for same, other in ((red, blue), (blue, red)):
            # Keep the paid cost plus the cheaper charge to assigned
            # neighbors at each vertex that is still uncolored.
            lower = bound + max(0, same[v]-other[v])
            for i, w in neighbors:
                lower += min(w, max(0, other[i]-same[i]))
                same[i] += w
            visit(rest, lower)
            for i, w in neighbors:
                same[i] -= w
            if len(left) == n:  # Complementing all colors preserves cost.
                break

    visit(set(range(n)), 0)


def barrier(lines):
    n = 40
    require(next(lines).split() == ["40", "barrier"], "missing barrier")
    h = read_matrix(lines, n)
    # Symmetry in the two offsets holds by construction. Swapping root
    # and first offset then gives all permutations of a triple.
    for i in range(n):
        for j in range(n):
            require(h[i][j] >= 0 and h[i][j] == h[-i][(j-i) % n], "triple symmetry")
    edges = edges_of(n)
    total = sum(map(sum, h))
    mass = sum(h[i][j] for i, j in edges)
    require(286859*total < 2*10**6*mass < 286860*total, "barrier density")
    # The same H fails both tests obeyed in the two parity branches.
    for kind in ("low", "high"):
        value = sum(extra(kind, i, j)*h[i][j] for i in range(n) for j in range(n))
        require(value < 0, "parity test does not separate H")
    check_cuts(n, edges, h, total//25)
    print(f"{n} barrier: total {total}, edge mass {mass}, every cut costs > {total//25}")


if __name__ == "__main__":
    data = Path(__file__).with_name("rooted_cuts.txt")
    with data.open(encoding="ascii") as stream:
        for row in ROWS:
            verify_row(stream, *row)
        barrier(stream)
        require(not stream.read().strip(), "trailing data")
