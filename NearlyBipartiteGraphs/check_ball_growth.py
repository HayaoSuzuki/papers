"""Integer certificate for the small-packing thresholds in Theorem 10.

All integrands are bounded from below. K, beta, and delta are rounded
up, since increasing any of them can only weaken the lower bounds.
"""

from fractions import Fraction as Q
from math import isqrt


N = 2000         # intervals per unit of scaled radius
S = 10**12       # fixed-point denominator
STEP = S // N
ROWS = (
    # first odd girth, target p, slope a, switching point T
    (5,   Q(1, 6),  Q(49, 10), Q(8, 5)),   # through g = 11
    (13,  Q(1, 6),  Q(47, 10), Q(8, 5)),
    (21,  Q(3, 16), Q(39, 10), Q(13, 10)),
    (29,  Q(1, 5),  Q(18, 5),  Q(6, 5)),
    (81,  Q(2, 9),  Q(16, 5),  Q(11, 10)),
    (201, Q(3, 13), Q(31, 10), Q(1)),
    (501, Q(4, 17), Q(3),      Q(1)),
)


def ceil_scaled(x):
    return -(-x.numerator * S // x.denominator)


def exponential_grid(n):
    """E[i]/S <= exp((n-i)/N), using the quadratic Taylor lower bound."""
    values = [S]
    for _ in range(n):
        values.append(values[-1] * (2*N*N + 2*N + 1) // (2*N*N))
    return values[::-1]


def multiplier(e, k):
    """Lower bound for m at the right endpoint, scaled by S."""
    if e <= S+k:
        return S
    return S + isqrt(S*S*(e-S-k)//(e-S))


def capped_integral(weights, j, delay):
    """Pay for the interval [0,T] from the surplus above the cap on [T,a]."""
    total = cap = 0
    for i in range(j, len(weights)):
        total += weights[i]
        cap = max(cap, total//(i+1))
    if j*cap > sum(max(0, w-cap) for w in weights[j:]):
        raise ArithmeticError("cap exceeds available surplus")
    return sum(min(w, cap)*max(0, i*STEP-delay)
               for i, w in enumerate(weights))//(S*N)


def verify(g, target, a, switch):
    r = 1 - a*target - Q(1, 100000)
    if not (S % N == 0 and 1 <= switch < a and r > 0
            and (a*N).denominator == (switch*N).denominator == 1):
        raise ArithmeticError("invalid parameters")
    n, j = int(a*N), int(switch*N)
    e = exponential_grid(n)
    t = j*STEP
    beta = min(S, ceil_scaled(2*a/g))
    delta = min(S, ceil_scaled(4*a/g))
    k = ceil_scaled(a/r)
    limit = a*a/r

    for _ in range(12):
        # For g <= 11 use the vertex deletion term. Otherwise use
        # the integrated delay bound before T and the chord at T.
        if g == 5:
            c = 35*int(a*S)*S//(242*k)
            start = t-S+c
        else:
            root = ((S-beta)*isqrt(t*S) + beta*isqrt((t-S)*S))//S
            start = root*root//S
        z = e[j]*start//S
        m = [multiplier(v, k) for v in e[1:]]
        w = [v*factor//S for v, factor in zip(e[1:], m)]
        tail = [0]*n
        suffix = 0
        for i in reversed(range(n)):
            tail[i] = w[i]*suffix//(S*N)
            suffix += m[i]

        area = z*sum(m[j:])//(S*N)
        if g == 5:
            area += sum(w[i]*(i*STEP-S+c) for i in range(N, j))//(S*N)
        else:
            area += sum(w[i]*max(0, i*STEP-beta) for i in range(j))//(S*N)
        area += capped_integral(tail, j, delta)*S//k
        end = z + capped_integral(w, j, delta)*S//k
        k = min(k, ceil_scaled(limit*S/end))

    ratio = Q(area, S)/limit
    if ratio <= 1:
        raise ArithmeticError(("inconclusive lower bound", g, ratio))
    return int(ratio*10000)


if __name__ == "__main__":
    for row in ROWS:
        print(f"g = {row[0]}: normalized integral >= {verify(*row)}/10000")
