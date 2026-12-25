"""Exact six-draw proof for properly three-colored triangle-free graphs.

The checker covers 3 times the edge mass up to 0.48. The paper uses
the density theorem of Balogh, Clemen and Lidicky above that range.
"""
from fractions import Fraction as Q
from functools import cache
from itertools import product
from pathlib import Path

from check_balanced import (
    CLASSES, PAIRS, SLOTS, cut_cost, degrees, orbits, read_blocks, require,
    rooted_cut, switches,
)
from check_unequal import constant, event, imbalance, scalars, verify

FILE = Path(__file__).with_name('tripartite_cuts.txt')
BASE = 39999
BOUND = Q(BASE, 10**6)


def amplified(score, alpha, weight):
    """Sum the clipped gain estimates for the three pairs.

    For u = 3 times the absolute difference of the two neighbor masses,
    the lower bound for the linear gain is alpha*u² - 4*alpha³*u⁴/27.
    """
    require(weight >= 0 and alpha > 0, 'amplified switching parameters')
    t = 9*BOUND
    constant(score, weight*(2*alpha**2*t*t-t))
    edge = ((0, 1), 1)
    event(score, weight*(1-4*alpha**2*t), (0, 1), edge)
    event(score, weight*2*alpha**2, (0, 1, 0, 1), edge, ((2, 3), 1))
    for d, factor in ((2, -alpha), (4, 4*alpha**3/27)):
        edges = [((0, i), 1) for i in range(1, d+1)]
        for leaves in product((1, 2), repeat=d):
            sign = (-1)**leaves.count(2)
            event(score, sign*weight*factor, (0,)+leaves, *edges)


def limits(rec):
    lo, hi, _, upper, *_ = rec['range']
    return [lo, hi, BASE, 0, 10*upper]


def extra(score, rec):
    _, _, lower, upper, *rates = rec['range']
    weights = rec['multipliers']
    n = 3 if upper else 2
    require(len(weights) == n+len(rates), 'multiplier count')
    scalars(score, limits(rec), weights[:n], lower=Q(lower, 10000))
    for rate, weight in zip(rates, weights[n:]):
        amplified(score, Q(rate, 100), weight)


def check_block(rec):
    return verify(rec, limits=limits(rec), extra=extra)


def covers(blocks):
    """Every closed q and s cell, in units of 1/1000 and 1/10000."""
    boxes = []
    for rec in blocks:
        lo, hi, bot, top, *rates = rec['range']
        require(rec['kind'] == 'three' and not rec['zero'], 'unexpected certificate row')
        require(0 <= lo < hi <= 480 and 0 <= bot <= top <= 20000, 'rectangle')
        require(rates in ([], [125]), 'clipped rate')
        boxes.append((lo, hi, bot, top or 20000))
    qs = sorted({0, 480} | {v for box in boxes for v in box[:2]})
    ss = sorted({0, 20000} | {v for box in boxes for v in box[2:]})
    for q0, q1 in zip(qs, qs[1:]):
        for s0, s1 in zip(ss, ss[1:]):
            require(any(l <= q0 and q1 <= h and g <= s0 and s1 <= k
                        for l, h, g, k in boxes), f'uncovered cell {q0, q1, s0, s1}')


@cache
def records():
    result = read_blocks(FILE)
    covers(result)
    return result


def certificate():
    print('q and s endpoints, optional rate, cuts, squares, margin times 10^9 rounded down')
    for rec in records():
        margin = check_block(rec)
        print(rec['range'], len(rec['cuts']), len(rec['squares']), int(margin*10**9))


def tripartite_cut(colors, x, adj):
    """Find a cut of normalized cost below 0.039999 when 3M <= 0.48."""
    _, density = degrees(colors, x, adj, balanced=False)
    q = 1500*density
    require(q <= 480, 'outside the certified density range')
    s = 10000*imbalance(colors, x)
    for rec in records():
        lo, hi, lower, upper, *rates = rec['range']
        if not (lo <= q <= hi and (not upper or lower <= s <= upper)):
            continue
        for alpha in [None]+[Q(rate, 100) for rate in rates]:
            for red in switches(colors, x, adj, alpha=alpha):
                cost = cut_cost(x, adj, red)
                if cost < BOUND*sum(x)**2:
                    return cost, red
        return rooted_cut(colors, x, adj, rec, bound=BOUND)
    raise ArithmeticError('no covering rectangle')


def check_clipping(colors, x, adj):
    """Compare all three rounded cuts to independent switches, edge by edge."""
    n = sum(x)
    alpha = Q(5, 4)
    mu = [Q(3*w, n) for w in x]
    groups = [{v for v, c in enumerate(colors) if c == i} for i in CLASSES]
    choices = switches(colors, x, adj, alpha=alpha)
    moments = 0
    for i, j in PAIRS:
        red = groups[i] | groups[j]
        d = {v: sum(mu[w] if w in red else -mu[w] for w in adj[v]) for v in red}
        prob = {v: min(1, alpha*max(0, d[v])) if v in red else 1 for v in SLOTS}
        initial = cut_cost(mu, adj, red)
        gain = [initial-cut_cost(mu, adj, next(choices)) for _ in range(2)]
        actual = cut_cost(mu, adj, next(choices))
        expected = sum(mu[v]*mu[w]*(prob[v]*prob[w]+(1-prob[v])*(1-prob[w]))
                       for v in SLOTS for w in adj[v] if v < w)
        poly = sum(mu[v]*(alpha*max(0, d[v])**2-4*alpha**3*max(0, d[v])**4/27)
                   for v in red)
        moments += poly
        require(actual <= expected <= initial-poly+2*alpha**2*gain[0]*gain[1],
                'clipped rounding and double switches')
    direct = 0
    for v in SLOTS:
        u = sum(mu[w] if colors[w] == (colors[v]+1) % 3 else -mu[w] for w in adj[v])
        direct += mu[v]*(alpha*u**2-4*alpha**3*u**4/27)
    require(moments == direct, 'signed second and fourth moments')


def small_tests():
    colors = (0, 0, 1, 1, 2, 2)
    tested = searched = 0
    for group in orbits(colors):
        for rows in group:
            adj = [{j for j in SLOTS if row >> j & 1} for row in rows]
            for x in ((1, 4, 2, 5, 3, 6), (5, 11, 6, 10, 9, 8)):
                check_clipping(colors, x, adj)
                tested += 1
                if 25*sum(x[i]*x[j] for i in SLOTS for j in adj[i] if i < j) <= 4*sum(x)**2:
                    cost, red = tripartite_cut(colors, x, adj)
                    require(cost == cut_cost(x, adj, red) < BOUND*sum(x)**2, 'cut search')
                    searched += 1
    require((tested, searched) == (3398, 2556), 'weighted graph counts')
    print(tested, 'rounding tests,', searched, 'cut searches')


def examples():
    colors = [v//5 for v in range(15)]
    adj = [{w for w in range(15) if colors[v] != colors[w] and (v-w) % 5 in (1, 4)}
           for v in range(15)]
    x = [4, 1, 6, 10, 8, 1, 1, 6, 10, 10, 9, 3, 3, 8, 11]
    require(min(cut_cost(x, adj, red) for red in switches(colors, x, adj)) == 345,
            'original switching costs')
    cost, red = tripartite_cut(colors, x, adj)
    require(cost == cut_cost(x, adj, red) == 315, 'clipped switch witness')
    x = [1]*15
    require(all(cut_cost(x, adj, red) == 10 for rate in (None, Q(5, 4))
                for red in switches(colors, x, adj, alpha=rate)), 'rooted step needed')
    cost, red = tripartite_cut(colors, x, adj)
    require(cost == cut_cost(x, adj, red) == 6, 'rooted witness')
    print('91 vertices, clipped cost 315. 15 vertices, rooted cost 6.')


if __name__ == '__main__':
    certificate()
    small_tests()
    examples()
