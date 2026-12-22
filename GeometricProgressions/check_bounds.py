"""Check the short-length bounds and optionally the general table against main.tex."""

from argparse import ArgumentParser
from bisect import bisect_right
from fractions import Fraction
from math import floor, gcd, isqrt
from pathlib import Path
import re


def lengths(k, q, limit):
    """Compute sufficient lengths using only the proved upper estimates."""
    old = [0]
    best = [0]
    for r in range(1, limit + 1):
        old.append(r * k - (q - 1 if r >= q else 0))
        candidates = [old[r]]
        b = r - 1
        if b:
            # Largest possible gap left after excluding small divisors.
            g = max(u for u in range(1, k + 1)
                    if all(u % d for d in range(2, b + 1)))
            candidates.append(max(b * k, 2 * k + (b - 1) * g))
        if k % 2 and r == k + 1:
            candidates.append(k * (k - 1) + 2)
        candidates.extend(best[i] + best[r - i] for i in range(1, r))
        best.append(min(candidates))
    return old[1:], best[1:]


def column(k, primes):
    d = k - 1
    q = next(p for p in primes if k % p == 0)
    old, best = lengths(k, q, 16)
    print(f"k={k}  lengths={best}")

    def inv(n):
        return Fraction(1, n**d)

    density = Fraction(4, 15)
    nathanson = (1 - Fraction(1, 2**k - 1) - Fraction(2, 5) * (inv(5) - inv(6))
                 - density * (inv(7) - inv(10)))
    improved = nathanson
    scaled = Fraction()
    # Consecutive triples starting with p_4, p_5, p_6 and ending at p_1001.
    for a, p, b in zip(primes[3:], primes[4:], primes[5:]):
        density *= Fraction(a - 1, a)
        mass = density * (inv(p) - inv(b) + (inv(b) - inv(2*a)) / p)
        improved -= mass
        if a >= 11:
            scaled += (Fraction(1, 4) - inv(5)) * mass
    extra = improved - Fraction(12, 35) * (inv(10) - inv(11))
    cover = extra - Fraction(2**(q - 1) - 1, 2**((q - 1) * k) * (2**k - 1))
    mixed = cover - sum(Fraction(1, 2**t) - Fraction(1, 2**s)
                        for t, s in zip(best, old))
    assert mixed < cover
    b = 0
    while 2**d * 3**(b+1) <= 3**d:
        b += 1
    t = max(3**d, 2**(d+1)*3**b)
    u = min(4**d, 2**d * 3**(b+1))
    assert t < u
    column_gain = Fraction(8, 35) * (Fraction(1, t) - Fraction(1, u))
    # Evaluate the two-axis density both by threshold sums and in closed form.
    axes = (sum(Fraction(1, 2**d * 3**j) for j in range(b+1)) + Fraction(2, t)) / 3
    rho = Fraction(3**d, 2**d * 3**b)
    assert axes == Fraction(1, 2**(d+1)) + min(rho, 4-rho) / (6 * 3**d)
    tail = 1 - Fraction(1, 2**k-1) - Fraction(2, 5) * (inv(5) - inv(6)) - improved
    first = mixed - column_gain
    second = 1 - axes - tail
    assert first < mixed and second < 1 - axes
    assert scaled > 0
    ternary = sum(Fraction(2, 3**u) for u in best[1:])
    assert ternary > 0
    # A row starting by half the second ternary threshold propagates at full weight.
    edge = 3**(2*d + k % 2)
    assert best[1] == 2*d + 1 + k % 2
    strips = Fraction()
    start = 2**d * 3**k
    while start < edge:
        strips += Fraction(1, start) - (Fraction(1, edge) if 2*start > edge else 0)
        start *= 3
    strips /= 3
    assert strips > 0
    grid = second - scaled - ternary
    return nathanson, extra, cover, mixed, first - scaled, second - scaled, grid, grid - strips


def ceiling(x):
    n = -(-x.numerator * 10**9 // x.denominator)
    return f"{n // 10**9}.{n % 10**9:09d}"


def pairs(tex, name):
    line = tex.split(r"\mathcal " + name + r"&=\{", 1)[1].split(r"\}", 1)[0]
    return [(int(a), int(b)) for a, b in re.findall(r"\((\d+),(\d+)\)", line)]


def first_endpoint(d, v):
    """Minimize the last term over every possible position of v."""
    best = 2**d * v
    r = 2
    while r**d < best:
        for u in range(1, r):
            for i in range(d + 1):
                factor = u**(d-i) * r**i
                if v % factor == 0:
                    best = min(best, v // factor * r**d)
        r += 1
    return best


def value(seq):
    return sum(Fraction(1, t) for t in seq)


def replacement(p, cutoff, previous, current):
    """Check both parts of the split, keeping repeated thresholds."""
    assert previous == sorted(previous) and current == sorted(current)
    assert 0 < previous[0] and 0 < current[0] <= current[-1] <= cutoff
    a = bisect_right(previous, cutoff)
    b = bisect_right(current, cutoff // p)
    removed = previous[:a] + [p*t for t in current[:b]]
    assert a + b == len(current)
    assert max(removed) == cutoff
    return a, b, value(current) - value(removed)


def check_chains(tex, primes, k, within):
    """Reconstruct the two independent matchings and check their Lean certificates."""
    d = k - 1
    base = 210 if k == 3 else 6
    values = [v for v in range(1, base**(d-1)+1) if base**(d-1) % v == 0]
    labels = [(v, first_endpoint(d, v)) for v in values]
    if k == 3:
        assert labels == pairs(tex, "V_3")
        for v, h in labels:
            assert h == min([4*v] + [v*v//x for x in range(1, v) if v*v % x == 0])

    def volume(pair, label, j):
        p, q = pair
        v, h = label
        return max(0, Fraction(1, q**(d+j)*v) - Fraction(1, p**(d+j)*h))

    # Exclude a coefficient when its total exponent at a prior pair reaches d.
    # Partition that event by the exponent at the first prime.
    def excluded(pair):
        p, q = pair
        return Fraction(1, p**d) + sum(
            Fraction(p-1, p**(i+1) * q**(d-i)) for i in range(d))

    weight = Fraction(8, 35) if k == 3 else Fraction(1, 3)
    source = Path(__file__).parent / f"anc/ChapterOne/Simplex/Chains/Separate{k}.lean"
    lean = source.read_text()

    def score(group, cap, omit=False, name=None):
        outside = [p for p in primes if base % p and p <= cap and not (omit and p == 23)]
        matching = list(zip(outside[::2], outside[1::2]))
        gain = {pair: sum(volume(pair, label, j) - volume(pair, label, j+1)
                          for label in group for j in (0, k)) for pair in matching}
        order = sorted(matching, key=lambda pair: gain[pair] / excluded(pair), reverse=True)
        if name:
            block = lean.split(f"def {name}{k} ", 1)[1].split("].get i", 1)[0]
            verified = [(int(p), int(q)) for p, q in re.findall(r"\((\d+),(\d+)\)", block)]
            assert order == verified
            assert len(order) == (68 if k == 3 else 69)
        total = Fraction()
        for pair in reversed(order):
            total = gain[pair] + (1 - excluded(pair)) * total
        return weight * total

    wide = [(v, h) for v, h in labels if h > min(d, 4)*v]
    narrow = [(v, h) for v, h in labels if h <= min(d, 4)*v]
    old = score(labels, 397)
    regrouped = score(wide, 397) + score(narrow, 397, True)
    common = score(labels, 811)
    exact = score(wide, 811, name="high") + score(narrow, 811, True, "low")
    assert old < regrouped < exact and old < common < exact
    print(f"k={k}  floor(10^14 J) common/split at 397 and 811:",
          *(floor(x * 10**14) for x in (old, regrouped, common, exact)))
    units = floor(exact * 10**14)
    assert f"theorem units{k} : ({units} : ℚ)/10^14" in lean
    if k == 3:
        assert rf"\lfloor10^{{14}}J_3\rfloor={units}" in tex
        assert rf"\frac{{{units}}}{{10^{{14}}}}" in tex
    else:
        assert f"{k} & {len(labels)} & {units}" in " ".join(tex.split())
    bound = 1 - within - Fraction(units, 10**14)
    assert 1 - within - exact <= bound
    assert rf"\alpha_{k}&<{ceiling(bound)}" in tex
    assert bound < Fraction(ceiling(bound))
    print(f"k={k}  floor(10^14 J)={units}  {bound} < {ceiling(bound)}")
    return Fraction(units, 10**14)


def check_short(tex, primes):
    """Apply the split recurrence and sum all dilates of the last b ranks."""
    for k, size, b in ((4, 13, 4), (5, 7, 2), (6, 9, 2)):
        row = tex.split(f"T_{k}&=(", 1)[1].split(")", 1)[0]
        thresholds = list(map(int, row.split(",")))
        assert len(thresholds) == size
        row = tex.split(f"A_{k}&=(", 1)[1].split(")", 1)[0]
        start = list(map(int, row.split(",")))
        assert len(start) == b
        q = next(p for p in primes if k % p == 0)
        row = tex.split(f"U_{k}'&=(", 1)[1].split(")", 1)[0]
        w = list(map(int, row.split(",")))
        assert w == lengths(k, q, len(w))[1]
        c = 768 if k == 4 else thresholds[-1]
        assert 2**(w[b-1]-1) <= 3*c <= 3*min(start)
        if k == 4:
            edge = [2 * 8**(3-i) * 9**i for i in range(4)]
            assert thresholds[-1] < edge[0] and all(6**12 % x == 0 for x in edge)
            expected = [edge[-1], max(2*thresholds[-1], 3**(w[1]-1))]
        else:
            expected = [max(2*thresholds[-1], 3**(w[0]-1))]
        for i in range(size + len(expected) - b, size):
            expected.append(max(3*thresholds[i], 2**(w[b-1]-1)))
        assert expected == start
        dyadic = [2**(u-1) for u in w]
        faces, copies, gain = replacement(3, 3*thresholds[-1], dyadic, thresholds + start)
        assert (faces, copies) == (b, size)
        within = (value(dyadic) + gain) / 2
        previous = value(thresholds)/3 + value(start)/2
        assert within == previous + sum(Fraction(1, 2**u) for u in w[b:])
        assert within > previous
        check_chains(tex, primes, k, within)


def check_triples(tex, primes):
    """Recompute all three propagated gains directly from the printed tables."""
    axis = list(map(int, tex.split("K_0=(", 1)[1].split(")", 1)[0].split(",")))
    assert axis == [3**(u-1) for u in lengths(3, 3, 9)[1]]
    previous = axis
    previous_cutoff = None
    weight = Fraction(2, 3)
    within = weight * value(axis)
    for p, label, cutoff, size in ((2, 3, 5184, 34), (5, 5, 800, 40), (7, 7, 324, 38)):
        row = tex.split(f"L_{label}={{}}&(", 1)[1].split(")", 1)[0]
        current = list(map(int, re.findall(r"\d+", row)))
        assert len(current) == size
        assert previous_cutoff is None or cutoff <= previous_cutoff
        a, b, gain = replacement(p, cutoff, previous, current)
        assert f"&{cutoff}&{a}+{b}={size}&{gain}" in tex
        assert gain > 0
        print(f"p={p}  cutoff={cutoff}  {a}+{b}={size}  gain={gain}  weight={weight}")
        within += weight * gain
        weight *= Fraction(p-1, p)
        previous, previous_cutoff = current, cutoff
    assert weight == Fraction(8, 35)
    base = 1 - within
    assert tex.count(rf"\frac{{{base.numerator}}}{{{base.denominator}}}") == 2
    check_chains(tex, primes, 3, within)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("This check requires assertions")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--general", action="store_true",
                        help="check the table for general lengths and print all comparison rows")
    args = parser.parse_args()
    primes = [p for p in range(2, 8000 if args.general else 812)
              if all(p % d for d in range(2, isqrt(p) + 1))][:1001]
    tex = Path(__file__).with_name("main.tex").read_text()
    check_triples(tex, primes)
    check_short(tex, primes)
    if args.general:
        assert primes[-2:] == [7919, 7927]
        rows = list(zip(*(column(k, primes) for k in range(3, 7))))
        # The printed comparison starts with Nathanson and O'Bryant.
        table = tex.split(r"\label{tab:allk}", 1)[1].split(r"\end{tabular}", 1)[0]
        printed = re.findall(r"0\.\d{9}", table)
        estimates = re.findall(r"\\alpha_[3-6]&<(0\.\d{9})", tex)
        assert len(estimates) == 4
        assert printed == [ceiling(x) for row in rows for x in row] + estimates
        for row in rows:
            print(" & ".join(map(ceiling, row)))
