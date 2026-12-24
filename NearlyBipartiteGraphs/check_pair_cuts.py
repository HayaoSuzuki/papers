"""Quartic cut certificates with two sampled vertices.

Each file starts with the upper triangle of J. The matrix Q is the
average of J/S and its reflection. Each remaining line gives an offset,
a hexadecimal mask, and a weight in units of 1/(4S) per sign and root order.
Bit i is the color at offset i. All arithmetic is integral.
"""
from collections import Counter
from math import comb
from pathlib import Path

from check_circulants import require
from check_rooted_cuts import edges_of, read_matrix

S = 10**9


def tables(lines, n, edges):
    """Average over signs, then over swapping the two roots, in units of 1/(4S)."""
    weight = [0]*n
    hits = [Counter() for _ in range(n)]
    masks = 0
    for line in lines:
        offset, bits, value = line.split()
        d, m, w = int(offset), int(bits, 16), int(value)
        require(0 <= 2*d <= n and 0 <= m < 1 << n and w > 0, "invalid cut")
        masks += 1
        for sign in (-1, 1):
            for swap in (False, True):
                h = (-sign*d if swap else sign*d) % n
                colors = [(m >> ((sign*i + (d if swap else 0)) % n)) & 1
                          for i in range(n)]
                weight[h] += w
                for i, j in edges:
                    if colors[i] == colors[j]:
                        hits[h][i, j] += w
    return masks, weight, hits


def check(n, density, discount, lower, upper):
    edges = edges_of(n)
    with Path(__file__).with_name(f"pair_cuts_{n}.txt").open(encoding="ascii") as lines:
        q = read_matrix(lines, n)
        masks, weight, hits = tables(lines, n, edges)
    print(f"{n}: {masks} masks, pair weights {min(weight)}..{max(weight)}, "
          f"minimum edge charge {min(row[e] for row in hits for e in edges)}, scale {4*S}")
    require(0 < lower*4*S <= 100*min(weight) <= 100*max(weight) <= upper*4*S,
            "pair weight range")
    require(all(1000*row[e] >= discount*4*S for row in hits for e in edges),
            "missing edge discount")

    # Coefficients of z_r z_{r+d} z_{r+i} z_{r+j}, multiplied by 4S*25.
    # density is in millionths, so 4S*density/(2*10^6) is integral.
    base = -25*(4*S//2000000)*density
    # Include both reflected copies of Q. Each matrix entry occurs
    # twice in the four choices of sign and root order.
    coeff = []
    for d in range(n):
        row = [[base + weight[d] - 50*(q[i][j]+q[-i][-j])
                for j in range(n)] for i in range(n)]
        for i, j in edges:
            row[i][j] += 25*(4*S - hits[d][i, j])
        coeff.append(row)

    slack = Counter()
    for r in range(n):
        shift = [(r+i) % n for i in range(n)]
        for d in range(n):
            for i in range(n):
                for j, c in enumerate(coeff[d][i]):
                    slack[tuple(sorted((r, shift[d], shift[i], shift[j])))] += c
    require(len(slack) == comb(n+3, 4), "incomplete quartic")
    print(f"{n}: {len(slack)} coefficients, min {min(slack.values())}/{100*S}")
    require(min(slack.values()) >= 0, f"negative coefficient at {min(slack, key=slack.get)}")


if __name__ == "__main__":
    check(40, 288886, 553, 438, 479)
    check(55, 285004, 640, 388, 436)
