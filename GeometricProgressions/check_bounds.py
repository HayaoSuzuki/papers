"""Check the short-length bounds and optionally the general table against main.tex."""

from argparse import ArgumentParser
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
    return nathanson, extra, cover, mixed, first - scaled, second - scaled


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


def tail(k, cutoff):
    """Greedily pack geometric progressions in the unused part of the divisor box."""
    power = 16 if k == 3 else 12
    box = {2**i * 3**j for i in range(power + 1) for j in range(power + 1)}
    d = k - 1
    ratios = [r for r in box if r**d <= 200000]
    candidates = sorted((a*r**d, a, q, r)
                        for q in ratios for r in ratios if q < r and gcd(q, r) == 1
                        for a in box if cutoff < a*q**d and a*r**d <= 200000)
    available = {x for x in box if x > cutoff}
    chosen = []
    for _, a, q, r in candidates:
        edge = {a * q**(d-i) * r**i for i in range(k)}
        if edge <= available:
            available -= edge
            chosen.append((a, q, r))
    file = Path(__file__).parent / "anc/ChapterOne/Simplex/TailTables.lean"
    cert = file.read_text().split(f"def lines{k} : List Line := [", 1)[1].split("]", 1)[0]
    assert chosen == [tuple(map(int, m)) for m in re.findall(r"⟨(\d+),(\d+),(\d+)⟩", cert)]
    return [a*r**d for a, q, r in chosen]


def extend_table(tex, k, prefix):
    ends = tail(k, prefix[-1])
    source = tex.split(f"B_{k}&=(", 1)[1].split(")", 1)[0]
    assert ends == list(map(int, re.findall(r"\d+", source)))
    return prefix + ends


def check_chains(tex, primes, k, within):
    """Recompute the ordered gain using the two selected distances."""
    d = k - 1
    base = 210 if k == 3 else 6
    values = [v for v in range(1, base**(d-1)+1) if base**(d-1) % v == 0]
    labels = [(v, first_endpoint(d, v)) for v in values]
    if k == 3:
        assert labels == pairs(tex, "V_3")
        for v, h in labels:
            assert h == min([4*v] + [v*v//x for x in range(1, v) if v*v % x == 0])

    outside = [p for p in primes if base % p and p <= 397]
    assert len(outside) == (74 if k == 3 else 76)
    exact = Fraction()
    pairs_in_use = list(zip(outside[::2], outside[1::2]))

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

    def pair_gain(pair):
        return sum(volume(pair, label, j) - volume(pair, label, j+1)
                   for label in labels for j in (0, k))

    order = sorted(pairs_in_use, key=lambda pair: pair_gain(pair) / excluded(pair), reverse=True)
    printed = pairs(tex, "O")
    assert len(printed) == 38
    if k == 3:
        assert printed[-1] == (5, 7)
        printed.pop()
        assert printed[19:21] == [(59, 61), (283, 293)]
        printed[19], printed[20] = printed[20], printed[19]
    assert order == printed
    weight = Fraction(8, 35) if k == 3 else Fraction(1, 3)
    for pair in order:
        exact += weight * pair_gain(pair)
        weight *= 1 - excluded(pair)
    units = floor(exact * 10**14)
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
        _, w = lengths(k, q, b)
        c = 768 if k == 4 else thresholds[-1]
        assert 2**(w[-1]-1) <= 3*c <= 3*min(start)
        if k == 4:
            first = tail(k, thresholds[-1])[0]
            expected = [first, max(2*thresholds[-1], 3**(w[1]-1))]
        else:
            expected = [max(2*thresholds[-1], 3**(w[0]-1))]
        # Each remaining rank i+b uses the old rank i and b omissions on the face.
        for i in range(size + len(expected) - b, size):
            expected.append(max(3*thresholds[i], 2**(w[-1]-1)))
        assert expected == start
        within = sum(Fraction(1, 3*t) for t in thresholds)
        within += sum(Fraction(1, 2*t) for t in start)
        check_chains(tex, primes, k, within)


def check_triples(tex, primes):
    """Check the arithmetic of the triples theorem using the printed lists."""
    lists = {}
    for p, size in ((3, 30), (5, 34), (7, 32)):
        row = tex.split(f"L_{p}={{}}&(", 1)[1].split(")", 1)[0]
        lists[p] = list(map(int, re.findall(r"\d+", row)))
        assert len(lists[p]) == size
    extended3 = extend_table(tex, 3, lists[3])

    def combine(start, refined):
        thresholds = start
        for p, r, cutoff in ((5, 7, 640 if refined else 486), (7, 6, 240 if refined else 224)):
            prefix = lists[p] if refined else lists[p][:30]
            extended = sorted(t*p**j for t in thresholds for j in range(r))
            remaining = [t for t in extended if t > cutoff]
            assert len(extended) - len(remaining) == len(prefix)
            assert max(prefix) <= cutoff
            if refined:
                assert extended[30:len(prefix)] == ([500, 512, 576, 640] if p == 5 else [225, 240])
            thresholds = prefix + remaining
        return sorted(thresholds)

    original = combine(lists[3], False)
    coarse = combine(extended3, False)
    thresholds = combine(extended3, True)
    added = [t*5**i*7**j for t in extended3[30:] for i in range(7) for j in range(6)]
    assert coarse == sorted(original + added)
    assert thresholds == sorted(combine(lists[3], True) + added)
    assert len(thresholds) == len(coarse) == 2058
    scale = 10**14
    within = sum(scale // t for t in thresholds)
    assert within == 99903635838987
    assert rf"\frac{{8\cdot{within}}}{{35\cdot10^{{14}}}}" in tex
    across = check_chains(tex, primes, 3, Fraction(8*within, 35*scale))
    old = sum(scale // t for t in original)
    assert len(original) == 1260 and old == 99451299586354
    pairs_only = 1 - Fraction(8*old, 35*scale) - across
    gain = sum(Fraction(8, 35*t) for t in added)
    assert ceiling(pairs_only) == "0.768863577" and ceiling(pairs_only) in tex
    assert gain > Fraction("0.00040439") and ">0.00040439" in tex
    previous = sum(scale // t for t in coarse)
    assert previous == 99628222734001 and f"{within}-{previous}" in tex
    refinement = Fraction(8*(within-previous), 35*scale)
    assert refinement > Fraction("0.00062951") and ">0.00062951" in tex
    print(f"Triple table extension: {len(added)} thresholds, gain {gain}")
    print(f"Six refined ranks: rounded gain {refinement}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("This check requires assertions")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--general", action="store_true",
                        help="check the table for general lengths and print all comparison rows")
    args = parser.parse_args()
    primes = [p for p in range(2, 8000 if args.general else 398)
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
