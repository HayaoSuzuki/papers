"""Verify the rational chain calculation and reproduce the Lean certificate.

Run with python3 -B check_chains.py. Use --write to refresh Bounds.lean.
"""

from fractions import Fraction
from math import floor, gcd, prod
from pathlib import Path
import re
import sys

from check_simplex import first_occurrence


ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "GeometricProgressions/anc/ChapterOne/Simplex/Chains/Bounds.lean"
SCALE = 10**15
LAYERS = 2
PRIMES = [p for p in range(2, 200) if all(p % i for i in range(2, p))]
INTERNAL = {
    3: 1 - Fraction(99451299586354 * 8, 35 * 10**14),
    4: Fraction(514361, 559872),
    5: Fraction(40003, 41472),
    6: Fraction(20383, 20736),
}


def check_moduli():
    source = OUT.with_name("Primes.lean").read_text()
    rows = re.findall(r"⟨(\d+),(\d+),(\d+)⟩,(\d+)", source)
    assert [tuple(map(int, row)) for row in rows] == [
        (PRIMES[i], PRIMES[i+1], prod(PRIMES[:i]), prod(t-1 for t in PRIMES[:i]))
        for i in range(2, len(PRIMES), 2)
    ]


def check_finite():
    """Compare the alternating count against explicit progressions and a cover."""
    for p, q, m in ((2, 3, 5), (5, 7, 6), (11, 13, 210), (4, 5, 3)):
        for k in range(3, 7):
            for n in (0, 1, 49, 480, 10000):
                for lower, upper in ((2, 1), (3, 3), (7, 17), (1, 101)):
                    def count(j):
                        return sum(gcd(b, m) == 1 for b in range(
                            n // (upper * p**j) + 1, n // (lower * q**j) + 1))

                    a_set = {a for a in range(n // upper + 1, n // lower + 1)
                             if gcd(a, m) == 1}
                    edges = {a: [a * p**(k-1-i) * q**i for i in range(k)] for a in a_set}
                    used, cover = set(), set()
                    for a in sorted(a_set, reverse=True):
                        if used.isdisjoint(edges[a]):
                            cover.add(edges[a][0])
                            used.update(edges[a])
                    assert all(not cover.isdisjoint(edge) for edge in edges.values())
                    assert len(cover) == sum(count(j) - count(j+1)
                                             for j in range(0, n.bit_length()+1, k))


def compute(k):
    d = k - 1
    start = 4 if k == 3 else 2
    multipliers = [1]
    for p in PRIMES[:start]:
        multipliers = [v * p**e for v in multipliers for e in range(d)]
    labels = [(v, first_occurrence(d, v)) for v in sorted(multipliers)]
    credit = Fraction()
    totals = [0, 0]
    for index in range(start, len(PRIMES), 2):
        p, q = PRIMES[index:index + 2]
        weight = Fraction(prod(t-1 for t in PRIMES[:index]), prod(PRIMES[:index]))
        for v, h in labels:
            for j in range(LAYERS):
                for e in (0, 1):
                    power = d + k*j + e
                    vol = weight * max(0, Fraction(1, q**power * v) - Fraction(1, p**power * h))
                    totals[e] += floor(vol * SCALE) + e
                    credit += (-1)**e * vol
    rounded = Fraction(totals[0] - totals[1], SCALE)
    upper = INTERNAL[k] - rounded
    decimal = floor(upper * 10**9) + 1
    assert rounded <= credit and upper < Fraction(decimal, 10**9)
    print(f"k={k}, {len(labels)} multipliers, gain={float(credit):.13f}, alpha < 0.{decimal:09d}")
    return labels, totals, decimal


def certificate(k):
    labels, totals, decimal = compute(k)
    d = k - 1
    m = 210 if k == 3 else 6
    test_bound = next(i for i in range(32) if i**d >= max(h for _, h in labels))
    display = ",\n  ".join(
        ",".join(f"({v},{h})" for v,h in labels[i:i+6]) for i in range(0, len(labels), 6)
    )
    if k == 3:
        args = "later laterPhi"
        proof = "triples_bound later_pairs later_phi points3"
        norm = ""
    else:
        args = "ratios phi"
        proof = f"table_bound all_pairs all_phi (by decide) points{k} table{k}"
        norm = ",Numeric.mass,Density.weight,show Nat.totient 6 = 2 by decide"
    return f"""
def labels{k} : Labels := {{
  {display}}}

theorem points{k} : Points {m} {d} labels{k} := by
  have ht : ∀ l ∈ labels{k}, test {d} l.1 l.2 {test_bound} = true := by decide +kernel
  exact ⟨by decide +kernel,by decide +kernel,fun l hl => quiet_of_test (ht l hl)⟩

theorem complete{k} : Complete {m} {d} labels{k} :=
  complete_of_tests (B := {test_bound}) (by decide) (by decide +kernel) (by decide +kernel)

theorem alpha{k} : alpha {k} < 0.{decimal:09d} := by
  have pos : total {args} {d} labels{k} {LAYERS} 0 = {totals[0]} := by decide +kernel
  have neg : total {args} {d} labels{k} {LAYERS} 1 = {totals[1]} := by decide +kernel
  refine ({proof} {LAYERS}).trans_lt ?_
  norm_num [credit,pos,neg,scale{norm}]
"""


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check_moduli()
    check_finite()
    source = """module
public import ChapterOne.Simplex.Chains.Threshold
public import ChapterOne.Simplex.Chains.Primes
import Mathlib.Tactic.NormNum

/-! Generated by MixedVanDerWaerdenNumbers/check_chains.py. All numerical
claims, including completeness of the multiplier lists, are checked in Lean. -/

@[expose] public section
noncomputable section
namespace MasterThesis.Simplex.Chains
open Across

set_option maxHeartbeats 10000000
set_option maxRecDepth 20000
""" + "".join(certificate(k) for k in range(3, 7)) + """
end MasterThesis.Simplex.Chains
"""
    if sys.argv[1:] == ["--write"]:
        OUT.write_text(source)
    elif sys.argv[1:] or OUT.read_text() != source:
        raise SystemExit("Use --write to regenerate Bounds.lean, or no arguments to check.")


if __name__ == "__main__":
    main()
