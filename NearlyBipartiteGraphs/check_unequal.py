"""Exact certificates for triangle-free graphs with a proper three-coloring.

Draw vertices independently from the whole graph. A specified color word
is part of the event. Its probability, including any adjacency tests,
is multiplied by 3 to the power of the word length.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, permutations, product
from math import prod
from pathlib import Path

from check_balanced import (
    CLASSES, PAIRS, SHAPES, SLOTS, UNIT, add_square, all_red_or_blue,
    check_switches, contribute, cut_cost, degrees, encode, orbits, outcomes,
    read_blocks, require, rooted_cut, switches,
)

FILE = Path(__file__).with_name('unequal_cuts.txt')
# Clear the six-draw denominators and the squared threshold and rate.
SCALE = 3**6 * 10**16
WORDS = Counter(tuple(sorted((word.count(i) for i in CLASSES), reverse=True))
                for word in product(CLASSES, repeat=6))
MULTIPLICITY = {w: WORDS[tuple(w.count(i) for i in CLASSES)] for w in SHAPES}


def event(score, factor, word, *tests):
    """Sum over all suffixes, averaging out the unused color letters."""
    if not factor:
        return
    pad = 6-len(word)
    value = Q(factor*SCALE, 3**pad)
    require(value.denominator == 1, 'scale')
    for suffix in product(CLASSES, repeat=pad):
        contribute(score, value.numerator, tuple(word)+suffix, *(tests or [((), 0)]))


def constant(score, factor):
    # All 729 words, grouped by the sorted counts of their colors.
    for shape in SHAPES:
        event(score, factor*Q(MULTIPLICITY[shape], 729), shape)


def scalars(score, limits, multipliers, *, lower=0):
    """Expand R, (q-l)(h-q) and optionally (s-lower)(c-s)."""
    lo, hi, base, slope, cap = limits
    l, h, c = Q(lo, 1000), Q(hi, 1000), Q(cap, 100000)
    t, u = Q(9*base, 10**6), Q(9*slope, 10**6)
    require(min(multipliers) >= 0, 'negative scalar multiplier')
    switch, interval, size = multipliers if cap else [*multipliers, 0]
    # 9b = t + u*s. Collect 1, q, s, s², s*q and q².
    a = 2*t*t*switch - l*h*interval - lower*c*size
    b = (l+h)*interval - 4*t*switch
    d = u*(4*t-1)*switch + (lower+c)*size
    e = u*(Q(1, 2)+2*u)*switch - size
    f = -4*u*switch
    edge, other = ((0, 1), 1), ((2, 3), 1)
    constant(score, a-d+e)
    event(score, b-f, (0, 1), edge)
    event(score, d-2*e, (0, 0))
    for i in CLASSES:
        event(score, e/3, (0, 0, i, i))
        event(score, f/3, (0, 1, i, i), edge)
    for i, j in PAIRS:
        event(score, -Q(interval, 3), (0, 1, i, j), edge, other)
    # The remaining terms of R use a fixed pair and two signed stars.
    event(score, -switch*t, (0, 1))
    event(score, switch, (0, 1, 0, 1), edge)
    event(score, 2*switch, (0, 1, 0, 1), edge, other)
    for last, sign in ((1, -1), (2, 1)):
        event(score, 2*switch*sign, (0, 0, 1, last), ((0, 2), 1), ((0, 3), 1))


def cut(score, limits, word, pattern, red, weight):
    """Score 3^r E[1_E (cost - base - slope*s)] for a rooted cut."""
    r = len(word)
    require(r in (3, 4) and weight >= 0, 'cut parameters')
    _, _, base, slope, _ = limits
    roots = SLOTS[:r]
    event(score, Q(weight*(slope-base), 10**6), word, (roots, pattern))
    for i in CLASSES:
        event(score, -Q(weight*slope, 3*10**6), word+[i, i], (roots, pattern))
    unit = SCALE//(9*3**(4-r))
    chosen = set(red)
    for i, j in PAIRS:
        for suffix in product(CLASSES, repeat=4-r):
            for key, rows in outcomes(tuple(word)+(i, j)+suffix):
                if (rows[r] >> (r+1) & 1 and encode(rows, roots) == pattern
                        and all_red_or_blue(rows, r, i, j, chosen)):
                    score[key] += unit*weight


def verify(rec, *, limits=None, extra=None):
    if limits is None:
        limits = rec['range']
    score = Counter()
    for word, pat, terms in rec['squares']:
        add_square(score, word, pat, terms)
    for key in score:
        score[key] *= SCALE//UNIT
    if extra is None:
        scalars(score, limits, rec['multipliers'])
    else:
        extra(score, rec)
    for rule in rec['cuts']:
        cut(score, limits, *rule)
    # Each shape has its own mass. Only the sum across all words is fixed.
    upper = max(Q(729*score[shape, i], MULTIPLICITY[shape]*len(g))
                for shape in SHAPES for i, g in enumerate(orbits(shape)))
    require(upper < 0, f'nonnegative upper bound for {rec["range"]}: {upper}')
    return -upper/(SCALE*10**20)


@cache
def records():
    result = read_blocks(FILE)
    expected = []
    for ends, base, slope, cap in (((0, 430, 450, 500, 550, 750), 40100, 0, 0),
                                   ((0, 425, 435, 442, 450, 500, 750), 39990, 20000, 550)):
        expected.extend([l, h, base, slope, cap] for l, h in zip(ends, ends[1:]))
    require([r['range'] for r in result] == expected and
            all(r['kind'] == 'weighted' and not r['zero'] for r in result), 'coverage')
    return result


def certificate():
    require(sum(MULTIPLICITY.values()) == 729 and sum(len(orbits(w)) for w in SHAPES) == 307,
            'word and orbit counts')
    require(SCALE % UNIT == 0, 'square scale')
    print('q endpoints, base, slope, cap, cuts, squares, margin times 10^9 rounded down')
    for rec in records():
        margin = verify(rec)
        print(*rec['range'], len(rec['cuts']), len(rec['squares']), int(margin*10**9))


def imbalance(colors, x):
    sizes = [sum(w for c, w in zip(colors, x) if c == i) for i in CLASSES]
    return Q(sum((sizes[i]-sizes[j])**2 for i, j in PAIRS), sum(x)**2)


def threshold(s):
    return min(Q(401, 10000), Q(3999, 100000)+s/50)


def unequal_cut(colors, x, adj):
    """Return cost in original units and a red vertex set. Use exact weights."""
    _, density = degrees(colors, x, adj, balanced=False)
    s = imbalance(colors, x)
    bound = threshold(s)
    for red in switches(colors, x, adj):
        cost = cut_cost(x, adj, red)
        if cost < bound*sum(x)**2:
            return cost, red
    for rec in records():
        lo, hi, base, slope, cap = rec['range']
        if (lo <= 1500*density <= hi and (not cap or s <= Q(cap, 100000))
                and (base+slope*s)/10**6 == bound):
            return rooted_cut(colors, x, adj, rec, bound=bound)
    raise ArithmeticError('missing weighted interval')


def check_expansion():
    """Compare the orbit expansion to vertex draws with three distinct masses."""
    colors = (0, 0, 1, 1, 2, 2)
    x = (1, 4, 2, 5, 3, 6)
    n = sum(x)
    adj = [set() for _ in SLOTS]
    for i, j in ((0, 2), (2, 1), (1, 4), (4, 3), (3, 5), (5, 0), (0, 4)):
        adj[i].add(j)
        adj[j].add(i)
    _, density = degrees(colors, x, adj, balanced=False)
    q = 3*density/2
    s = imbalance(colors, x)
    z = [Q(sum(x[v] for v in SLOTS if colors[v] == c), n) for c in CLASSES]
    m = [Q(sum(x[v]*x[w] for v in SLOTS for w in adj[v]
               if colors[v] == i and colors[w] == j), n*n) for i, j in PAIRS]
    star = sum(z[colors[v]]*x[v]*Q(sum(x[w] if colors[w] == (colors[v]+1) % 3
                                          else -x[w] for w in adj[v]), n)**2
               for v in SLOTS)/n
    require(len(set(m)) == 3 and sum(m)*3 == q, 'edge masses')

    def draws(names, word):
        groups = [tuple(v for v in SLOTS if colors[v] == c) for c in names]
        for draw in product(*(groups[c] for c in word)):
            yield draw, prod(x[v] for v in draw)

    def code(draw):
        return sum(1 << i for i, (v, w) in enumerate(combinations(draw, 2)) if w in adj[v])

    probs = {}
    for shape in SHAPES:
        counts = Counter()
        for names in permutations(CLASSES):
            for draw, weight in draws(names, shape):
                counts[code(draw)] += weight
        for i, group in enumerate(orbits(shape)):
            values = {counts[encode(rows, SLOTS)] for rows in group}
            require(len(values) == 1, 'orbit symmetry')
            probs[shape, i] = Q(729*values.pop(), 6*n**6)
    require(sum(MULTIPLICITY[w]*len(g)*probs[w, i] for w in SHAPES
                for i, g in enumerate(orbits(w))) == 729, 'total word mass')

    def mean(score, unit=SCALE):
        return sum(value*probs[key] for key, value in score.items())/unit

    tested = set()
    for rec in records():
        limits = rec['range']
        lo, hi, base, slope, cap = limits
        b = (base+slope*s)/10**6
        direct = 27*(sum(z[i]*z[j]*(mass-b)+2*(mass-b)**2
                         for (i, j), mass in zip(PAIRS, m))-star)
        values = [direct, (q-Q(lo, 1000))*(Q(hi, 1000)-q)]
        if cap:
            values.append(s*(Q(cap, 100000)-s))
        for i, value in enumerate(values):
            score = Counter()
            scalars(score, limits, [int(i == j) for j in range(len(values))])
            require(mean(score) == value, 'scalar expansion')
        for word, pat, red, _ in rec['cuts']:
            score = Counter()
            cut(score, limits, word, pat, red, 1)
            total = 0
            r = len(word)
            for names in permutations(CLASSES):
                for roots, weight in draws(names, word):
                    if code(roots) == pat:
                        labels = [(names.index(colors[v]) << r) +
                                  sum(1 << j for j, w in enumerate(roots) if w in adj[v])
                                  for v in SLOTS]
                        chosen = {v for v in SLOTS if labels[v] in red}
                        total += weight*(Q(cut_cost(x, adj, chosen), n*n)-b)
            require(mean(score) == total*Q(3**r, 6*n**r), 'cut expansion')
        for word, pat, terms in rec['squares']:
            r = len(word)
            if r in tested:
                continue
            score = Counter()
            add_square(score, word, pat, terms)
            total = 0
            for names in permutations(CLASSES):
                for roots, weight in draws(names, word):
                    if code(roots) == pat:
                        value = sum(a*w for u, p, a in terms for draw, w in draws(names, u)
                                    if code(roots+draw) == p)
                        total += weight*value**2
            if total:
                require(mean(score, UNIT) == Q(729*total, 6*n**6), 'conditional square')
                tested.add(r)
    require(tested == {0, 2, 4}, 'square root counts')
    print('Direct vertex checks of the scalar terms, all rooted cuts and three squares')


def small_tests():
    colors = (0, 0, 1, 1, 2, 2)
    count = 0
    for block in orbits(colors):
        for rows in block:
            adj = [{j for j in SLOTS if row >> j & 1} for row in rows]
            for x in ((1, 4, 2, 5, 3, 6), (5, 11, 6, 10, 9, 8)):
                check_switches(colors, x, adj)
                cost, red = unequal_cut(colors, x, adj)
                require(cost == cut_cost(x, adj, red) and
                        cost < threshold(imbalance(colors, x))*sum(x)**2, 'weighted cut')
                count += 1
    require(count == 3398, 'weighted test count')
    print(count, 'weighted cut searches')
    # A balanced blow-up of a pentagon attains equality in the conjecture.
    adj = [{(v-1) % 5, (v+1) % 5} for v in range(5)]
    cost, red = unequal_cut([0, 1, 0, 1, 2], [1]*5, adj)
    require(cost == cut_cost([1]*5, adj, red) == 1, 'equitable pentagon')
    colors = [v//5 for v in range(15)]
    x = [3]+[2]*14
    adj = [{j for j in range(15) if colors[i] != colors[j] and (i-j) % 5 in (1, 4)}
           for i in range(15)]
    require(min(cut_cost(x, adj, red) for red in switches(colors, x, adj)) == 40,
            'equitable switches')
    cost, red = unequal_cut(colors, x, adj)
    require(cost == cut_cost(x, adj, red) == 24, 'equitable root witness')
    print('Equitable examples on 5 and 31 vertices, costs 1 and 24')


if __name__ == '__main__':
    certificate()
    check_expansion()
    small_tests()
