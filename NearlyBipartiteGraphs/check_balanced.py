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
from math import prod
from pathlib import Path

from check_circulants import require


CLASSES = range(3)
SLOTS = tuple(range(6))
PAIRS = tuple(combinations(CLASSES, 2))
UNIT = 9 * 10**10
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


def add_stars(score, bound, weight, kind):
    """Expand the chosen polynomial times the squared signed leaf mean."""
    require(weight >= 0, 'negative imbalance multiplier')
    if kind == 'tail':
        linear, offset, coefficients = 3*(UNIT//5), 3*(UNIT//2000), (8, -24, 32, -16)
    else:
        require(kind == 'joint', 'unknown star condition')
        linear, offset, coefficients = UNIT, UNIT//500, (-7, 46, -49)
    constant = offset - 9*bound*(linear//100_000)
    contribute(score, weight*constant, (0,)*6, ((), 0))
    contribute(score, weight*linear, (0, 1, 0, 0, 0, 0), ((0, 1), 1))
    # The first two leaves use opposite signs for the two possible classes.
    # The other leaves count ordinary successes, independently of their class.
    for n, factor in enumerate(coefficients, 2):
        for leaves in product((1, 2), repeat=n):
            sign = 1 if leaves[0] == leaves[1] else -1
            word = (0,)+leaves+(0,)*(5-n)
            edges = [((0, i), 1) for i in range(1, n+1)]
            contribute(score, -weight*factor*sign*(UNIT//2**n), word, *edges)


def add_switch(score, bound, weight):
    """Add E[h+2h²] minus the mean squared difference of class fractions.

    Here h = p_ij - 9b. The two probes in p_ij² use the SAME class
    pair, unlike the independent choices used for the interval term.
    """
    require(weight >= 0, 'negative switching multiplier')
    t = 9*bound
    contribute(score, weight*t*(2*t-100000)*(UNIT//10**10), (0,)*6, ((), 0))
    contribute(score, weight*(100000-4*t)*(UNIT//100000),
               (0, 1, 0, 0, 0, 0), ((0, 1), 1))
    contribute(score, 2*weight*UNIT, (0, 1)*3, ((0, 1), 1), ((2, 3), 1))
    for j, k in product((1, 2), repeat=2):
        sign = -1 if j == k else 1
        contribute(score, sign*weight*UNIT, (0, j, k, 0, 0, 0),
                   ((0, 1), 1), ((0, 2), 1))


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
    if 'stars' in record:
        add_stars(score, bound, record['stars'], record['kind'])
    if 'flip' in record:
        add_switch(score, bound, record['flip'])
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
# The two final blocks have separate hypotheses on signed stars.
STAR_RANGE = (0, 750, 0, 3999)
ROWS = [(0, 750, 0, 4054), (0, 399, 0, 3999), (399, 408, 60, 3999),
        (408, 414, 40, 3999), (414, 418, 34, 3999), (418, 422, 32, 3999),
        (422, 426, 35, 3999), (426, 435, 41, 3999), (435, 450, 66, 3999),
        (450, 480, 120, 3999), (480, 750, 160, 3999), STAR_RANGE, STAR_RANGE]
TAIL, JOINT = len(ROWS)-2, len(ROWS)-1


def integers(value):
    return type(value) is int or (isinstance(value, list) and all(map(integers, value)))


def read_blocks(path):
    result = []
    with path.open(encoding='ascii') as f:
        for line in f:
            tag, *args = json.loads(line)
            require(integers(args), 'non-integral certificate entry')
            if tag == 'bound':
                limits, a, b = args
                result.append(dict(kind=tag, range=limits, interval=a, variance=b,
                                   cuts=[], squares=[], zero=[]))
                basis = None
            elif tag in ('tail', 'joint'):
                limits, weight = args
                result.append(dict(kind=tag, range=limits, interval=0, variance=0, stars=weight,
                                   cuts=[], squares=[], zero=[]))
                basis = None
            elif tag == 'flip':
                (lo, hi, bound), interval, flip = args
                result.append(dict(kind=tag, range=[lo, hi, 0, bound], interval=interval,
                                   variance=0, flip=flip, cuts=[], squares=[], zero=[]))
                basis = None
            elif tag in ('weighted', 'three'):
                limits, multipliers = args
                result.append(dict(kind=tag, range=limits, multipliers=multipliers,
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
    return result


@cache
def switch_records():
    result = read_blocks(FILE.with_name('switch_cuts.txt'))
    ends = (0, 430, 440, 450, 500, 750)
    expected = [[lo, hi, 0, 3999] for lo, hi in zip(ends, ends[1:])]
    require([r['range'] for r in result] == expected and
            all(r['kind'] == 'flip' for r in result), 'switching intervals')
    return result


@cache
def records():
    result = read_blocks(FILE)
    require([tuple(r['range']) for r in result] == ROWS, 'certificate rows')
    require([r['kind'] for r in result] == ['bound']*TAIL + ['tail', 'joint'], 'block order')
    return result


def certificate():
    labels = [sum(map(len, orbits(shape))) for shape in SHAPES]
    sizes = [len(orbits(shape)) for shape in SHAPES]
    require(labels == [1, 32, 256, 337, 512, 1069, 1699], 'labeled graph counts')
    require(sizes == [1, 6, 22, 31, 26, 154, 67], 'orbit counts')
    intervals = ROWS[1:TAIL]
    require(intervals[0][0] == 0 and intervals[-1][1] == 750 and
            all(i[1] == j[0] for i, j in zip(intervals, intervals[1:])) and
            all(s == 0 or s >= 32 for l, h, s, b in intervals), 'coverage')
    print(f'{sum(labels)} labeled graphs, {sum(sizes)} orbits')
    print('p endpoints, sd cap, cost cap, cuts, squares, margin times 10^9 rounded down')
    for rec in records()+switch_records():
        if rec['kind'] == 'flip' and rec['range'][0] == 0:
            print('With simultaneous switches:')
        if rec['kind'] == 'tail':
            print('With T(3/5) <= 1/1000 and the three class extensions:')
        if rec['kind'] == 'joint':
            print('With J <= 1/500 and the three class extensions:')
        margin = verify(rec)
        print(*rec['range'], len(rec['cuts']), len(rec['squares']), int(margin*10**9))


def star_statistics(colors, x, adj):
    """Return T(3/5), J and the mass meeting all four local inequalities."""
    n = sum(x)
    tail = joint = mass = 0
    for i, nb in enumerate(adj):
        one = sum(x[j] for j in nb if colors[j] == (colors[i]+1) % 3)
        other = sum(x[j] for j in nb if colors[j] == (colors[i]+2) % 3)
        large, small = max(one, other), min(one, other)
        u = Q(3*(large+small), 2*n)
        w = Q(3*(large-small), 2*n)
        tail += x[i]*max(0, 5*(large-small)-3*(large+small))
        joint += x[i]*((-7+46*u-49*u*u)*w*w-w)
        if 9*large > 2*n and 100*small < 9*n and large > 3*small and 6*(large-small) > n:
            mass += x[i]
    return Q(tail, 5*n*n), joint/n, Q(mass, n)


def degrees(colors, x, adj, *, balanced=True):
    """Validate the hypotheses and return raw degrees and normalized density."""
    n = sum(x)
    require(len(colors) == len(x) == len(adj) and min(x) > 0 and
            set(colors) <= set(CLASSES), 'class weights')
    if balanced:
        require(all(3*sum(w for c, w in zip(colors, x) if c == i) == n for i in CLASSES),
                'unequal classes')
    require(all(i in adj[j] and colors[i] != colors[j] and not (nb & adj[j])
                for i, nb in enumerate(adj) for j in nb), 'triangle-free proper coloring')
    d = [sum(x[j] for j in nb) for nb in adj]
    mean = Q(sum(w*v for w, v in zip(x, d)), n*n)
    return d, mean


def choose_row(colors, x, adj):
    """Choose a row for the restricted family without simultaneous switches."""
    n = sum(x)
    d, mean = degrees(colors, x, adj)
    variance = sum(w*(Q(v, n)-mean)**2 for w, v in zip(x, d))/n
    for i, (lo, hi, sd, _) in enumerate(ROWS[1:TAIL], 1):
        if lo <= 1500*mean <= hi and (not sd or variance <= Q(sd, 10000)**2):
            return i
    tail, joint, mass = star_statistics(colors, x, adj)
    require(joint <= Q(9, 20)*mass, 'joint mass estimate')
    if tail <= Q(1, 1000):
        return TAIL
    if joint <= Q(1, 500):
        return JOINT
    return 0


def restricted_cut(colors, x, adj):
    """Find a cut of certified cost by enumerating roots, in certificate order."""
    record = records()[choose_row(colors, x, adj)]
    allowed = record['range'][-1]*sum(x)**2
    if 'stars' in record:
        from check_three_colors import candidates
        for cost, red in islice(candidates(colors, x, adj), 3):
            if 100000*cost < allowed:
                return cost, red
    return rooted_cut(colors, x, adj, record)


def rooted_cut(colors, x, adj, record, *, bound=None):
    if bound is None:
        bound = Q(record['range'][-1], 100000)
    allowed = bound*sum(x)**2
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
                    if cost < allowed:
                        return cost, red
    raise ArithmeticError('no certified cut found')


def cut_cost(x, adj, red):
    return sum(x[i]*x[j] for i, nb in enumerate(adj) for j in nb
               if i < j and (i in red) == (j in red))


def switches(colors, x, adj, *, alpha=None):
    """Round the two classes in order by conditional expectation.

    The first two candidates for a pair move only one class. The third
    starts from the fractional switches and rounds both classes.
    With alpha specified, cap the probabilities at one after multiplying
    the raw gains by 3*alpha divided by the total vertex weight.
    """
    groups = [{v for v, c in enumerate(colors) if c == i} for i in CLASSES]
    for i, j in PAIRS:
        left, right = groups[i], groups[j]
        red = left | right
        gain = {v: sum(x[w] if w in red else -x[w] for w in adj[v]) for v in red}
        for side in (left, right):
            yield red - {v for v in side if gain[v] > 0}
        # Fix the left switches while the right probabilities are still fractional.
        # Store probabilities multiplied by a common denominator.
        scale = sum(x[v] for v in left) if alpha is None else sum(x)
        factor = 1 if alpha is None else 3*alpha
        scaled = {w: min(scale, factor*max(gain[w], 0)) for w in right}
        first = {v for v in left if gain[v]*scale >
                 2*sum(x[w]*scaled[w] for w in adj[v] & right)}
        second = {w for w in right if gain[w] > 2*sum(x[v] for v in adj[w] & first)}
        yield red - first - second


def balanced_cut(colors, x, adj):
    """Find a cut of cost strictly below 0.03999 times total weight squared."""
    _, density = degrees(colors, x, adj)
    for red in switches(colors, x, adj):
        cost = cut_cost(x, adj, red)
        if 100000*cost < 3999*sum(x)**2:
            return cost, red
    for rec in switch_records():
        lo, hi, _, _ = rec['range']
        if lo <= 1500*density <= hi:
            return rooted_cut(colors, x, adj, rec)
    raise ArithmeticError('missing switching interval')


def tail_example():
    from check_three_colors import candidates
    colors = [i//5 for i in range(15)]
    x = [5, 10, 5, 15, 15] + [10]*10
    adj = [{j for j in range(15) if colors[i] != colors[j] and (i-j) % 5 in (1, 4)}
           for i in range(15)]
    require(choose_row(colors, x, adj) == TAIL, 'imbalance row')
    costs = [c for c, _ in candidates(colors, x, adj)]
    base = costs[:3]
    require(min(costs[3:]) == 500, 'one-root comparison')
    require(base == [1000, 900, 900], 'class costs')
    cost, red = restricted_cut(colors, x, adj)
    actual = sum(x[i]*x[j] for i in range(15) for j in adj[i]
                 if i < j and (i in red) == (j in red))
    require(cost == actual == 800, 'imbalance cut')
    print('150-vertex blow-up, class costs', base, 'root cost', cost)


def check_stars():
    # A center of mass 1/3 sees fractions a/k and b/k of the other classes.
    # Each neighbor sees the entire first class and contributes 7/16 to J
    # before weighting. The extra case puts the smaller fraction at 27/100.
    grid = ((k, a, b) for k in range(1, 31) for a in range(k+1) for b in range(a+1))
    count = 0
    for k, a, b in [*grid, (100, 85, 27)]:
        colors, x, adj = [0], [k], [set()]
        for c, d in enumerate((a, b), 1):
            if d:
                adj[0].add(len(x))
                adj.append({0})
                colors.append(c)
                x.append(d)
            if d < k:
                adj.append(set())
                colors.append(c)
                x.append(k-d)
        _, joint, mass = star_statistics(colors, x, adj)
        u, w = Q(a+b, 2*k), Q(a-b, 2*k)
        neighbors = Q(a+b, 3*k)
        active = u+w > Q(2, 3) and u-w < Q(27, 100) and w > u/2 and w > Q(1, 4)
        require(mass == neighbors+Q(int(active), 3), 'joint thresholds')
        center = (Q(186, 49)-(7*u-Q(23, 7))**2)*w*w-w
        require(joint == Q(7, 16)*neighbors+center/3 and joint <= Q(9, 20)*mass,
                'joint star estimate')
        count += 1
    print(count, 'weighted stars')


def joint_example():
    from check_three_colors import candidates
    colors = [i//5 for i in range(15)]
    x = [9, 1, 2, 1, 7, 2, 2, 1, 9, 6, 9, 1, 2, 1, 7]
    adj = [{j for j in range(15) if colors[i] != colors[j] and (i-j) % 5 in (1, 4)}
           for i in range(15)]
    n = sum(x)
    d = [sum(x[j] for j in nb) for nb in adj]
    mean = Q(sum(a*b for a, b in zip(x, d)), n*n)
    variance = sum(w*(Q(v, n)-mean)**2 for w, v in zip(x, d))/n
    require((mean, variance) == (Q(22, 75), Q(1471, 540000)), 'joint degrees')
    require(star_statistics(colors, x, adj) == (Q(1, 750), Q(-1140097, 76800000), 0),
            'joint statistics')
    require(choose_row(colors, x, adj) == JOINT, 'joint row')
    costs = [cost for cost, _ in candidates(colors, x, adj)]
    require(costs[:3] == [156, 181, 156] and min(costs[3:]) == 14, 'joint comparison')
    cost, red = restricted_cut(colors, x, adj)
    actual = sum(x[i]*x[j] for i, nb in enumerate(adj) for j in nb
                 if i < j and (i in red) == (j in red))
    require(cost == actual == 52, 'joint cut')
    print('60-vertex blow-up, class costs', costs[:3], 'root cost', cost)


def example():
    n = 54
    colors = [i//18 for i in range(n)]
    x = [1]*n
    adj = [{(i+j) % n for j in range(19, 36)} for i in range(n)]
    for label, expected in (('regular', 108), ('irregular', 107)):
        cost, red = restricted_cut(colors, x, adj)
        actual = sum(1 for i, nb in enumerate(adj) for j in nb
                     if i < j and (i in red) == (j in red))
        require(actual == cost == expected and 25*cost < n*n, 'example cost')
        require(choose_row(colors, x, adj) == 9, 'example row')
        print(label, 'cost', cost)
        if label == 'regular':
            adj[0].remove(19)
            adj[19].remove(0)


def check_switches(colors, x, adj):
    """Recompute all nine costs and the expectation by counting edges."""
    groups = [{v for v, c in enumerate(colors) if c == i} for i in CLASSES]
    sizes = [sum(x[v] for v in group) for group in groups]
    choices = switches(colors, x, adj)
    squared = 0
    for i, j in PAIRS:
        red = groups[i] | groups[j]
        base = cut_cost(x, adj, red)
        prob = {}
        for v in SLOTS:
            if v in red:
                diff = sum(x[w] if w in red else -x[w] for w in adj[v])
                prob[v] = Q(max(0, diff), sizes[j if v in groups[i] else i])
            else:
                prob[v] = 0
        blue = {v: prob[v] if v in red else 1 for v in SLOTS}
        expected = sum(x[v]*x[w]*(blue[v]*blue[w]+(1-blue[v])*(1-blue[w]))
                       for v in SLOTS for w in adj[v] if v < w)
        gains = []
        linear = 0
        for side, other in ((groups[i], sizes[j]), (groups[j], sizes[i])):
            gains.append(base-cut_cost(x, adj, next(choices)))
            require(gains[-1] == other*sum(x[v]*prob[v] for v in side),
                    'one-sided gain')
            linear += other*sum(x[v]*prob[v]**2 for v in side)
        cost = cut_cost(x, adj, next(choices))
        squared += sizes[i]*sizes[j]*linear
        require(cost <= expected <= base-linear+Q(2, sizes[i]*sizes[j])*gains[0]*gains[1],
                'conditional expectation and collision bound')
    direct = sum(sizes[colors[v]]*x[v]*sum(x[w] if colors[w] == (colors[v]+1) % 3 else -x[w]
                                          for w in adj[v])**2 for v in SLOTS)
    require(squared == direct, 'signed star normalization')


def switch_examples():
    colors = [i//5 for i in range(15)]
    adj = [{j for j in range(15) if colors[i] != colors[j] and (i-j) % 5 in (1, 4)}
           for i in range(15)]
    x = [3, 1, 10, 10, 1, 2, 11, 1, 1, 10, 3, 1, 10, 10, 1]
    require(choose_row(colors, x, adj) == 0, 'outside the restricted criteria')
    costs = [cut_cost(x, adj, red) for red in switches(colors, x, adj)]
    require(costs == [232, 299, 232, 232, 232, 212, 299, 232, 232], 'switch example')
    cost, red = balanced_cut(colors, x, adj)
    require(cost == cut_cost(x, adj, red) == 212, 'switch witness')
    print('75-vertex blow-up, switch costs', costs)
    x = [1]*15
    require(all(cut_cost(x, adj, red) == 10 for red in switches(colors, x, adj)),
            'switches alone miss the target')
    cost, red = balanced_cut(colors, x, adj)
    require(cost == cut_cost(x, adj, red) == 6, 'root witness')
    print('15 vertices, switches cost 10, root cost', cost)


def check_expansion():
    """Compare orbit averages with direct draws, including repeated vertices."""
    colors = (0, 0, 1, 1, 2, 2)
    x = (1, 4, 2, 3, 3, 2)
    edges = ((0, 2), (2, 1), (1, 4), (4, 3), (3, 5), (5, 0), (0, 4))
    adj = [set() for _ in SLOTS]
    for i, j in edges:
        adj[i].add(j)
        adj[j].add(i)
    _, density = degrees(colors, x, adj)
    size = sum(x)//3

    def draws(word):
        for names in permutations(CLASSES):
            groups = [tuple(v for v in SLOTS if colors[v] == c) for c in names]
            for draw in product(*(groups[c] for c in word)):
                yield names, draw, prod(x[v] for v in draw)

    # Build the exact probability of each labeled outcome from the graph.
    probabilities = {}
    for shape in SHAPES:
        counts = Counter()
        for _, draw, weight in draws(shape):
            rows = tuple(sum(1 << j for j, w in enumerate(draw) if w in adj[v])
                         for v in draw)
            counts[rows] += weight
        for i, block in enumerate(orbits(shape)):
            values = {counts[rows] for rows in block}
            require(len(values) == 1, 'nonuniform orbit')
            probabilities[shape, i] = Q(values.pop(), 6*size**6)

    def expectation(score):
        return sum(v*probabilities[key] for key, v in score.items())/UNIT

    p = 3*density/2
    pairs = [Q(sum(x[v]*x[w] for v, w in edges if {colors[v], colors[w]} == {i, j}),
               size**2) for i, j in PAIRS]
    require(len(set(pairs)) == 3 and sum(pairs)/3 == p, 'distinct pair densities')
    z = Q(sum(x[v]*sum(x[w] if colors[w] == (colors[v]+1) % 3 else -x[w]
                       for w in adj[v])**2 for v in SLOTS), sum(x)*size**2)
    score = Counter()
    add_switch(score, 3999, 1)
    gaps = [v-Q(9*3999, 100000) for v in pairs]
    require(expectation(score) == sum(h+2*h*h for h in gaps)/3-z, 'pair moment')
    for rec in switch_records():
        lo, hi, _, bound = rec['range']
        score = Counter()
        add_moments(score, lo, hi, 0, 1, 0)
        require(expectation(score) == (p-Q(lo, 1000))*(Q(hi, 1000)-p), 'interval moment')
        for word, pat, red, _ in rec['cuts']:
            score = Counter()
            add_cut(score, bound, word, pat, set(red), 1)
            total = 0
            for names, roots, weight in draws(word):
                code = sum(1 << i for i, (v, w) in enumerate(combinations(roots, 2))
                           if w in adj[v])
                if code != pat:
                    continue
                labels = [(names.index(colors[v]) << len(roots)) +
                          sum(1 << j for j, w in enumerate(roots) if w in adj[v])
                          for v in SLOTS]
                chosen = {v for v in SLOTS if labels[v] in red}
                total += weight*(100000*cut_cost(x, adj, chosen)-bound*sum(x)**2)
            require(expectation(score) == Q(total, 600000*size**len(word)*sum(x)**2),
                    'direct rooted cut')
    print('Direct check of the pair and interval moments and all switching-block cut rules')


def small_tests():
    # Test the cut search independently of the orbit inequalities.
    colors = (0, 0, 1, 1, 2, 2)
    count = 0
    for block in orbits(colors):
        for rows in block:
            adj = [{j for j in SLOTS if row >> j & 1} for row in rows]
            for x in ((1,)*6, (1, 4, 2, 3, 3, 2)):
                check_switches(colors, x, adj)
                cost, red = restricted_cut(colors, x, adj)
                actual = sum(x[i]*x[j] for i in SLOTS for j in adj[i]
                             if i < j and (i in red) == (j in red))
                cap = ROWS[choose_row(colors, x, adj)][-1]
                require(actual == cost and cost*100000 < cap*sum(x)**2, 'cut search')
                cost, red = balanced_cut(colors, x, adj)
                require(cut_cost(x, adj, red) == cost and 100000*cost < 3999*sum(x)**2,
                        'unconditional cut search')
                count += 1
    require(count == 3398, 'weighted test count')
    print(count, 'weighted cut searches')


if __name__ == '__main__':
    certificate()
    check_expansion()
    small_tests()
    check_stars()
    switch_examples()
    tail_example()
    joint_example()
    example()
