"""Check the triples bound or the table for general lengths against main.tex."""

from argparse import ArgumentParser
from fractions import Fraction
from math import floor, isqrt, prod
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

    riddell = 1 - Fraction(1, 2**k - 1)
    third = Fraction(2, 5) * (inv(5) - inv(6))
    brown = 1 - Fraction(1, 2**k) - third
    density = Fraction(4, 15)
    nathanson = riddell - third - density * (inv(7) - inv(10))
    thesis = retained = nathanson
    # Consecutive triples starting with p_4, p_5, p_6 and ending at p_1001.
    for a, p, b in zip(primes[3:], primes[4:], primes[5:]):
        density *= Fraction(a - 1, a)
        term = density * (inv(p) - inv(b))
        thesis -= term
        retained -= term + density / p * (inv(b) - inv(2 * a))
    extra = retained - Fraction(12, 35) * (inv(10) - inv(11))
    cover = extra - Fraction(2**(q - 1) - 1, 2**((q - 1) * k) * (2**k - 1))
    mixed = cover - sum(Fraction(1, 2**t) - Fraction(1, 2**s)
                        for t, s in zip(best, old))
    assert mixed < cover
    return riddell, brown, nathanson, thesis, retained, extra, cover, mixed


def ceiling(x):
    n = -(-x.numerator * 10**9 // x.denominator)
    return f"{n // 10**9}.{n % 10**9:09d}"


def pairs(tex, name):
    line = tex.split(r"\mathcal " + name + r"&=\{", 1)[1].split(r"\}", 1)[0]
    return [(int(a), int(b)) for a, b in re.findall(r"\((\d+),(\d+)\)", line)]


def multiplier_gain(labels, k, p, q, modulus):
    """Check admissibility by enumerating ratios with last term below h."""
    d = k - 1
    assert len({v for v, h in labels}) == len(labels)
    gain = Fraction()
    for v, h in labels:
        assert v > 0 and modulus**16 % v == 0 and q**d * v <= p**d * h
        r = 2
        while r**d < h:
            for u in range(1, r):
                for i in range(d + 1):
                    t = u**(d-i) * r**i
                    assert v % t or v // t * r**d >= h, (k, v, h, u, r, i)
            r += 1
        gain += Fraction(1, q**d * v) - Fraction(1, p**d * h)
    return gain


def check_short(tex):
    """The Lean certificates prove the lists. Recompute their printed bounds."""
    for k, size, count in ((4, 13, 5), (5, 7, 8), (6, 9, 11)):
        row = tex.split(f"T_{k}&=(", 1)[1].split(")", 1)[0]
        thresholds = list(map(int, row.split(",")))
        labels = pairs(tex, f"V_{k}")
        assert len(thresholds) == size and len(labels) == count
        within = sum(Fraction(1, 3*t) for t in thresholds)
        extra = Fraction(4, 15) * multiplier_gain(labels, k, 5, 7, 6)
        bound = 1 - within - extra
        assert rf"\frac{{{bound.numerator}}}{{{bound.denominator}}}" in tex
        assert rf"\alpha_{k}&<{ceiling(bound)}" in tex
        print(f"k={k}  {bound} < {ceiling(bound)}")


def check_triples(tex, primes):
    """Check the arithmetic of the triples theorem using the printed lists."""
    lists = {}
    for p in (3, 5, 7):
        row = tex.split(f"L_{p}={{}}&(", 1)[1].split(")", 1)[0]
        lists[p] = list(map(int, re.findall(r"\d+", row)))
        assert len(lists[p]) == 30
    thresholds = lists[3]
    for p, r, cutoff in ((5, 7, 486), (7, 6, 224)):
        extended = [t * p**j for t in thresholds for j in range(r)]
        tail = [t for t in extended if t > cutoff]
        assert len(extended) - len(tail) == len(lists[p])
        assert max(lists[p]) <= cutoff
        thresholds = lists[p] + tail
    assert len(thresholds) == 1260

    scale = 10**11
    within = sum(scale // t for t in thresholds)
    across = []
    labels = pairs(tex, "V")
    for p, q in pairs(tex, "P"):
        multiplier_gain(labels, 3, p, q, 210)
        weight = prod(Fraction(r - 1, r) for r in primes if r <= p)
        for v, h in labels:
            term = weight * (Fraction(1, q*q*v) - Fraction(1, p*p*h))
            assert term > 0
            across.append(floor(scale * term))
    assert len(across) == 35
    assert (within, sum(across)) == (99451298971, 269678362)
    text = tex.split(r"\mathcal E=\{", 1)[1].split(r"\}", 1)[0]
    extra = [(int(a), int(b)) for a, b in re.findall(r"\((\d+),(\d+)\)", text)]
    assert len(extra) == 6
    assert {v for v, _ in labels}.isdisjoint(v for v, _ in extra)
    saving = Fraction(480, 2310) * multiplier_gain(extra, 3, 11, 13, 210)
    assert saving == Fraction(886136, 17359667325)
    assert rf"\frac{{{saving.numerator}}}{{{saving.denominator}}}" in tex
    bound = 1 - (Fraction(8, 35) * within + sum(across)) / scale - saving
    assert bound < Fraction("0.769934916")
    assert str(within) in tex and str(sum(across)) in tex
    assert rf"\alpha_3&<{ceiling(bound)}" in tex
    print(f"k=3  {bound} < {ceiling(bound)}")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--general", action="store_true",
                        help="check the table for general lengths and print all comparison rows")
    args = parser.parse_args()
    primes = [p for p in range(2, 8000 if args.general else 42)
              if all(p % d for d in range(2, isqrt(p) + 1))][:1001]
    tex = Path(__file__).with_name("main.tex").read_text()
    if args.general:
        assert primes[-2:] == [7919, 7927]
        rows = list(zip(*(column(k, primes) for k in range(3, 7))))
        # The printed comparison starts with Nathanson and O'Bryant.
        table = tex.split(r"\label{tab:allk}", 1)[1].split(r"\end{tabular}", 1)[0]
        printed = re.findall(r"0\.\d{9}", table)
        estimates = re.findall(r"\\alpha_[3-6]&<(0\.\d{9})", tex)
        assert len(estimates) == 4
        assert printed == [ceiling(x) for row in rows[2:] for x in row] + estimates
        for row in rows:
            print(" & ".join(map(ceiling, row)))
    else:
        check_triples(tex, primes)
        check_short(tex)
