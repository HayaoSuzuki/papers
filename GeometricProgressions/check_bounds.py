"""Reproduce the density table using integer and rational arithmetic."""

from fractions import Fraction
from math import isqrt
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


if __name__ == "__main__":
    primes = [p for p in range(2, 8000)
              if all(p % d for d in range(2, isqrt(p) + 1))][:1001]
    assert primes[-2:] == [7919, 7927]
    rows = list(zip(*(column(k, primes) for k in range(3, 7))))
    for row in rows:
        print(" & ".join(map(ceiling, row)))
    table = Path(__file__).with_name("main.tex").read_text().split(r"\begin{tabular}")[1]
    assert re.findall(r"0\.\d{9}", table) == [ceiling(x) for row in rows for x in row]
