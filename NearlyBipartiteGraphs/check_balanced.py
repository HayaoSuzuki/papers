"""Integer verification of the balanced three-color certificates.

A position in a word is an independent draw from the given class, with
replacement. The three class names are permuted uniformly once per experiment.
All adjacency codes read the upper triangle row by row, least significant bit
first. This checker needs only Python's standard library.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, combinations_with_replacement, islice, permutations, product
import json
from pathlib import Path

from check_circulants import require


CLASSES = range(3)
SLOTS = tuple(range(6))
PAIRS = tuple(combinations(CLASSES, 2))
UNIT = 9 * 400_000_000
FILE = Path(__file__).with_name('balanced_cuts.txt')


def encode(rows, slots):
    value = 0
    for bit, (i, j) in enumerate(combinations(slots, 2)):
        value |= ((rows[i] >> j) & 1) << bit
    return value


def permute(rows, order):
    return tuple(sum(((rows[i] >> j) & 1) << b for b, j in enumerate(order))
                 for i in order)


@cache
def orbits(word):
    """All labeled triangle-free outcomes for a sorted word, grouped in orbits."""
    pairs = [(i, j) for i, j in combinations(SLOTS, 2) if word[i] != word[j]]
    group = [p for p in permutations(SLOTS)
             if all(word[p[i]] != word[p[j]] for i, j in pairs)]
    seen = set()
    blocks = []
    for mask in range(1 << len(pairs)):
        rows = [0]*6
        for bit, (i, j) in enumerate(pairs):
            if mask >> bit & 1:
                if rows[i] & rows[j]:
                    break
                rows[i] |= 1 << j
                rows[j] |= 1 << i
        else:
            if tuple(rows) not in seen:
                orbit = {permute(rows, p) for p in group}
                require(seen.isdisjoint(orbit), 'overlapping orbits')
                blocks.append(orbit)
                seen.update(orbit)
    return blocks


@cache
def outcomes(word):
    require(len(word) == 6 and set(word) <= set(CLASSES), 'class word')
    names = sorted(CLASSES, key=lambda c: -word.count(c))
    order = sorted(SLOTS, key=lambda i: names.index(word[i]))
    shape = tuple(names.index(word[i]) for i in order)
    undo = tuple(order.index(i) for i in SLOTS)
    return [((shape, k), permute(rows, undo))
            for k, orbit in enumerate(orbits(shape)) for rows in orbit]


@cache
def events(word, groups):
    """Counts by orbit of all requested simultaneous induced patterns."""
    table = defaultdict(Counter)
    for key, rows in outcomes(word):
        table[tuple(encode(rows, g) for g in groups)][key] += 1
    return table


def contribute(score, weight, word, *patterns):
    groups, codes = zip(*patterns)
    for key, count in events(tuple(word), groups).get(codes, {}).items():
        score[key] += weight*count


def add_moments(score, lo, hi, sd, interval, variance):
    """interval*(p-lo)*(hi-p) + variance*((3 sd/2)^2 - Var(p_v))."""
    require(interval >= 0 and variance >= 0, 'negative multiplier')
    require(sd or not variance, 'unconditional row cannot use variance')
    # Here lo, hi are in thousandths, sd is in ten-thousandths.
    constant = 9*sd*sd*variance*(UNIT//400_000_000) - lo*hi*interval*(UNIT//10**6)
    contribute(score, constant, (0,)*6, ((), 0))
    contribute(score, (lo+hi)*interval*(UNIT//1000), (0, 1, 0, 0, 0, 0), ((0, 1), 1))
    # Two independent edge queries, with the class pair of each chosen uniformly.
    for ij, kl in product(PAIRS, repeat=2):
        contribute(score, (variance-interval)*(UNIT//9), (0, 1, 2)*2,
                   (ij, 1), ((kl[0]+3, kl[1]+3), 1))
    # Two queries with the same center and independent choices of the other class.
    for j, k in product((1, 2), repeat=2):
        contribute(score, -variance*(UNIT//4), (0, j, k, 0, 0, 0),
                   ((0, 1), 1), ((0, 2), 1))


def add_tail(score, bound, weight):
    """Add 3(p-9b)/5 + 3/2000 minus the signed star probabilities."""
    require(weight >= 0, 'negative imbalance multiplier')
    constant = 3*(UNIT//2000) - 27*bound*(UNIT//500_000)
    contribute(score, weight*constant, (0,)*6, ((), 0))
    contribute(score, weight*3*(UNIT//5), (0, 1, 0, 0, 0, 0), ((0, 1), 1))
    # The first two leaves use opposite signs for the two possible classes.
    # The other leaves count ordinary successes, independently of their class.
    for n, factor in enumerate((8, -24, 32, -16), 2):
        for leaves in product((1, 2), repeat=n):
            sign = 1 if leaves[0] == leaves[1] else -1
            word = (0,)+leaves+(0,)*(5-n)
            edges = [((0, i), 1) for i in range(1, n+1)]
            contribute(score, -weight*factor*sign*(UNIT//2**n), word, *edges)


def add_cut(score, bound, word, pattern, red, weight):
    r = len(word)
    require(r in (3, 4) and weight >= 0, 'cut parameters')
    roots = tuple(range(r))
    # Use one padded marginal for the probability of the root event.
    contribute(score, -weight*bound*(UNIT//100_000), tuple(word)+(1, 2)+(0,)*(4-r),
               (roots, pattern))
    for i, j in PAIRS:
        for key, rows in outcomes(tuple(word)+(i, j)+(0,)*(4-r)):
            if encode(rows, roots) != pattern:
                continue
            same = all_red_or_blue(rows, r, i, j, red)
            mono = same and (rows[r] >> (r+1) & 1)
            score[key] += weight*mono*(UNIT//9)


def all_red_or_blue(rows, r, i, j, red):
    mask = (1 << r)-1
    return (((i << r) + (rows[r] & mask) in red) ==
            ((j << r) + (rows[r+1] & mask) in red))


def add_square(score, word, pattern, terms):
    """Multiply two copies of a conditional expectation given the same roots."""
    r = len(word)
    require(r in (0, 2, 4), 'square root count')
    k = (6-r)//2
    roots = tuple(range(r))
    left = roots+tuple(range(r, r+k))
    right = roots+tuple(range(r+k, 6))
    for i, (u, a, x) in enumerate(terms):
        require(len(u) == k, 'wrong number of additional samples')
        for j, (v, b, y) in enumerate(terms[:i+1]):
            contribute(score, UNIT*x*y*(1 if i == j else 2), word+u+v,
                       (roots, pattern), (left, a), (right, b))


def verify(record):
    lo, hi, sd, bound = record['range']
    score = Counter()
    add_moments(score, lo, hi, sd, record['interval'], record['variance'])
    if 'tail' in record:
        require(tuple(record['range']) == TAIL, 'unexpected imbalance condition')
        add_tail(score, bound, record['tail'])
    for word, pat, weight in record['zero']:
        require(len(word) == 7, 'marginal word')
        for c, sign in zip(word[5:], (-1, 1)):
            contribute(score, sign*UNIT*weight, word[:5]+[c], (SLOTS[:5], pat))
    for word, pat, red, weight in record['cuts']:
        add_cut(score, bound, word, pat, set(red), weight)
    for word, pat, terms in record['squares']:
        add_square(score, word, pat, terms)
    # The outcome distribution is uniform within each orbit, with nonnegative
    # orbit masses summing to one separately for each multiplicity pattern.
    upper = sum(max(Q(score[shape, i], len(g)) for i, g in enumerate(orbits(shape)))
                for shape in SHAPES)
    require(upper < 0, f'nonnegative upper bound for {record["range"]}: {upper}')
    return -upper / (UNIT*10**20)


SHAPES = [w for w in combinations_with_replacement(CLASSES, 6)
          if w.count(0) >= w.count(1) >= w.count(2)]

# Endpoints in thousandths (p is 3/2 times the ordered edge density).
# The third entry is the degree standard deviation cap times 10000.
# Zero means no degree restriction. The fourth entry is cost times 100000.
# The final row also assumes the imbalance condition T_{3/5} <= 1/1000.
TAIL = (0, 750, 0, 3999)
ROWS = [(0, 750, 0, 4054), (0, 399, 0, 3999), (399, 408, 60, 3999),
        (408, 414, 40, 3999), (414, 418, 34, 3999), (418, 422, 32, 3999),
        (422, 426, 35, 3999), (426, 435, 41, 3999), (435, 450, 66, 3999),
        (450, 480, 120, 3999), (480, 750, 160, 3999), TAIL]


def integers(value):
    return type(value) is int or (isinstance(value, list) and all(map(integers, value)))


@cache
def records():
    result = []
    with FILE.open(encoding='ascii') as f:
        for line in f:
            tag, *args = json.loads(line)
            require(integers(args), 'non-integral certificate entry')
            if tag == 'bound':
                limits, a, b = args
                result.append(dict(range=limits, interval=a, variance=b,
                                   cuts=[], squares=[], zero=[]))
                basis = None
            elif tag == 'tail':
                limits, weight = args
                result.append(dict(range=limits, interval=0, variance=0, tail=weight,
                                   cuts=[], squares=[], zero=[]))
                basis = None
            elif tag == 'zero':
                result[-1]['zero'].append(args)
            elif tag == 'cut':
                result[-1]['cuts'].append(args)
            elif tag == 'basis':
                word, pattern, basis = args
            elif tag == 'square':
                coeff, = args
                require(basis and len(coeff) == len(basis), 'square dimension')
                terms = [(u, pat, x) for (u, pat), x in zip(basis, coeff)]
                result[-1]['squares'].append((word, pattern, terms))
            else:
                raise ValueError(tag)
    require([tuple(r['range']) for r in result] == ROWS, 'certificate rows')
    require('tail' in result[-1], 'missing imbalance condition')
    return result


def certificate():
    labels = [sum(map(len, orbits(shape))) for shape in SHAPES]
    sizes = [len(orbits(shape)) for shape in SHAPES]
    require(labels == [1, 32, 256, 337, 512, 1069, 1699], 'labeled graph counts')
    require(sizes == [1, 6, 22, 31, 26, 154, 67], 'orbit counts')
    require(ROWS[1][0] == 0 and ROWS[-2][1] == 750 and
            all(i[1] == j[0] for i, j in zip(ROWS[1:], ROWS[2:-1])) and
            all(s == 0 or s >= 32 for l, h, s, b in ROWS[1:]), 'coverage')
    print(f'{sum(labels)} labeled graphs, {sum(sizes)} orbits')
    print('p endpoints, sd cap, cost cap, cuts, squares, margin times 10^9 rounded down')
    for rec in records():
        if 'tail' in rec:
            print('With T(3/5) <= 1/1000 and the three class extensions:')
        margin = verify(rec)
        print(*rec['range'], len(rec['cuts']), len(rec['squares']), int(margin*10**9))


def choose_row(colors, x, adj):
    """Choose a certified row for a proper balanced three-coloring, exact weights."""
    n = sum(x)
    require(len(colors) == len(x) == len(adj) and min(x) > 0 and
            all(3*sum(w for c, w in zip(colors, x) if c == i) == n for i in CLASSES),
            'class weights')
    require(all(i in adj[j] and colors[i] != colors[j] and not (nb & adj[j])
                for i, nb in enumerate(adj) for j in nb), 'triangle-free proper coloring')
    d = [sum(x[j] for j in nb) for nb in adj]
    mean = Q(sum(w*v for w, v in zip(x, d)), n*n)
    variance = sum(w*(Q(v, n)-mean)**2 for w, v in zip(x, d))/n
    for i, (lo, hi, sd, _) in enumerate(ROWS[1:-1], 1):
        if lo <= 1500*mean <= hi and (not sd or variance <= Q(sd, 10000)**2):
            return i
    excess = 0
    for v, nb in enumerate(adj):
        j = (colors[v]+1) % 3
        diff = abs(sum(x[u] if colors[u] == j else -x[u] for u in nb))
        excess += x[v]*max(0, 5*diff-3*d[v])
    if 200*excess <= n*n:
        return len(ROWS)-1
    return 0


def balanced_cut(colors, x, adj):
    """Find a cut of certified cost by enumerating roots, in certificate order."""
    record = records()[choose_row(colors, x, adj)]
    allowed = record['range'][-1]*sum(x)**2
    if 'tail' in record:
        from check_three_colors import candidates
        for cost, red in islice(candidates(colors, x, adj), 3):
            if 100000*cost < allowed:
                return cost, red
    edges = [(i, j, x[i]*x[j]) for i, nb in enumerate(adj) for j in nb if i < j]
    rules = defaultdict(list)
    for word, pat, red, weight in record['cuts']:
        if weight > 0:
            rules[tuple(word), pat].append(set(red))
    for word in sorted({key[0] for key in rules}):
        r = len(word)
        for names in permutations(CLASSES):
            groups = [[i for i, c in enumerate(colors) if c == names[j]] for j in CLASSES]
            for roots in product(*(groups[c] for c in word)):
                code = sum((roots[i] in adj[roots[j]]) << b
                           for b, (i, j) in enumerate(combinations(range(r), 2)))
                choices = rules.get((word, code))
                if not choices:
                    continue
                states = [(names.index(c) << r) + sum((u in adj[v]) << b
                          for b, u in enumerate(roots)) for v, c in enumerate(colors)]
                for rule in choices:
                    red = {v for v, state in enumerate(states) if state in rule}
                    cost = sum(w for i, j, w in edges if (i in red) == (j in red))
                    if 100000*cost < allowed:
                        return cost, red
    raise ArithmeticError('no certified cut found')


def tail_example():
    from check_three_colors import candidates
    colors = [i//5 for i in range(15)]
    x = [5, 10, 5, 15, 15] + [10]*10
    adj = [{j for j in range(15) if colors[i] != colors[j] and (i-j) % 5 in (1, 4)}
           for i in range(15)]
    require(ROWS[choose_row(colors, x, adj)] == TAIL, 'imbalance row')
    costs = [c for c, _ in candidates(colors, x, adj)]
    base = costs[:3]
    require(min(costs[3:]) == 500, 'one-root comparison')
    require(base == [1000, 900, 900], 'class costs')
    cost, red = balanced_cut(colors, x, adj)
    actual = sum(x[i]*x[j] for i in range(15) for j in adj[i]
                 if i < j and (i in red) == (j in red))
    require(cost == actual == 800, 'imbalance cut')
    print('150-vertex blow-up, class costs', base, 'root cost', cost)


def example():
    n = 54
    colors = [i//18 for i in range(n)]
    x = [1]*n
    adj = [{(i+j) % n for j in range(19, 36)} for i in range(n)]
    for label, expected in (('regular', 108), ('irregular', 107)):
        cost, red = balanced_cut(colors, x, adj)
        actual = sum(1 for i, nb in enumerate(adj) for j in nb
                     if i < j and (i in red) == (j in red))
        require(actual == cost == expected and 25*cost < n*n, 'example cost')
        require(choose_row(colors, x, adj) == 9, 'example row')
        print(label, 'cost', cost)
        if label == 'regular':
            adj[0].remove(19)
            adj[19].remove(0)


def small_tests():
    # Test the cut search independently of the orbit inequalities.
    colors = (0, 0, 1, 1, 2, 2)
    count = 0
    for block in orbits(colors):
        for rows in block:
            adj = [{j for j in SLOTS if row >> j & 1} for row in rows]
            for x in ((1,)*6, (1, 4, 2, 3, 3, 2)):
                cost, red = balanced_cut(colors, x, adj)
                actual = sum(x[i]*x[j] for i in SLOTS for j in adj[i]
                             if i < j and (i in red) == (j in red))
                cap = ROWS[choose_row(colors, x, adj)][-1]
                require(actual == cost and cost*100000 < cap*sum(x)**2, 'cut search')
                count += 1
    require(count == 3398, 'weighted test count')
    print(count, 'weighted cut searches')


if __name__ == '__main__':
    certificate()
    small_tests()
    tail_example()
    example()
