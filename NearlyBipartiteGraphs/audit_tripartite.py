"""Cross-check the eleven bounds by scoring complete ordered six-tuples.

Share the certificate reader with check_tripartite. Enumerate the graphs,
orbits and color words independently and evaluate both copies of every
square in order. No padding or tables of event marginals are needed.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, permutations, product

from check_tripartite import check_block, records, require


SLOTS = range(6)
PAIRS = list(combinations(SLOTS, 2))
BITS = {pair: 1 << k for k, pair in enumerate(PAIRS)}
NAMES = range(3)


def induced(graph, order):
    return sum(1 << k for k, (i, j) in enumerate(combinations(order, 2))
               if graph & BITS[min(i, j), max(i, j)])


def graphs(word):
    possibilities = [0]
    for i, j in PAIRS:
        if word[i] != word[j]:
            possibilities += [g | BITS[i, j] for g in possibilities]
    triangles = [sum(BITS[e] for e in combinations(triple, 2))
                 for triple in combinations(SLOTS, 3)
                 if len({word[i] for i in triple}) == 3]
    return {g for g in possibilities if all(g & t != t for t in triangles)}


def orbit_words():
    """For each orbit return every labeled graph and every ordering of colors."""
    words = defaultdict(list)
    for u in product(NAMES, repeat=6):
        names = sorted(NAMES, key=lambda i: -u.count(i))
        order = [v for c in names for v in SLOTS if u[v] == c]
        word = tuple(names.index(u[v]) for v in order)
        words[word].append((u, [order.index(i) for i in SLOTS]))
    for word, variants in words.items():
        preserve = [p for p in permutations(SLOTS)
                    if all((word[i] == word[j]) == (word[p[i]] == word[p[j]])
                           for i, j in PAIRS)]
        unseen = graphs(word)
        while unseen:
            rep = min(unseen)
            orbit = {induced(rep, p) for p in preserve}
            require(orbit <= unseen, 'inconsistent permutation action')
            unseen -= orbit
            yield orbit, variants


def coefficients(blocks):
    cuts, products = defaultdict(list), defaultdict(list)
    for b, block in enumerate(blocks):
        for word, pattern, red, weight in block['cuts']:
            cuts[tuple(word), pattern].append((b, set(red), weight))
        gram = Counter()
        for roots, pattern, terms in block['squares']:
            for u, i, a in terms:
                for v, j, c in terms:
                    gram[tuple(roots+u+v), len(roots), pattern, i, j] += a*c
        for key, value in gram.items():
            products[key].append((b, value))
    return cuts, products


def count_tests(tally, u, graph):
    """Unscaled indicators on a full tuple, including its actual color word."""
    if u[:2] == (0, 1):
        edge = bool(graph & BITS[0, 1])
        both = edge and bool(graph & BITS[2, 3])
        tally['01'] += 1
        tally['edge'] += edge
        if u[2] < u[3]:
            tally['independent'] += both
        if u[2:4] == (0, 1):
            tally['product'] += edge
            tally['repeated'] += both
    if u[:2] == (0, 0):
        tally['00'] += 1
        tally['equal'] += u[2] == u[3]
        if graph & BITS[0, 2] and graph & BITS[0, 3] and u[2] == 1:
            tally['star'] += (u[3] == 1)-(u[3] == 2)
    if u[0] == 0:
        for k in (2, 4):
            leaves = u[1:k+1]
            if 0 not in leaves and all(graph & BITS[0, i] for i in range(1, k+1)):
                tally[k] += (-1)**leaves.count(2)


def labeled_scores(blocks, cuts, products, orbit, variants):
    scores = [0]*len(blocks)
    tally = Counter()
    for word, order in variants:
        for g in orbit:
            graph = induced(g, order)
            count_tests(tally, word, graph)
            for r in (3, 4):
                rules = cuts.get((word[:r], induced(graph, range(r))))
                if not rules:
                    continue
                edge = word[r] < word[r+1] and graph & BITS[r, r+1]
                if edge:
                    i, j = [word[v]*2**r + sum(2**u for u in range(r) if graph & BITS[u, v])
                            for v in (r, r+1)]
                for b, red, weight in rules:
                    mono = bool(edge) and ((i in red) == (j in red))
                    scores[b] += weight*3**r*(10**6*mono-39999)
            for r in (0, 2, 4):
                mid = 3+r//2
                key = (word, r, induced(graph, range(r)), induced(graph, range(mid)),
                       induced(graph, [*range(r), *range(mid, 6)]))
                for b, weight in products.get(key, ()):
                    scores[b] += 729*weight*10**6

    n = len(variants)*len(orbit)

    def freq(test):
        return Q(tally[test], n)

    q, q2, t = 9*freq('edge'), 27*freq('independent'), 9*Q(39999, 10**6)
    gaps = 81*freq('repeated')-2*t*q+t*t
    switch = 81*freq('product')-9*t*freq('01')+2*gaps-162*freq('star')
    s, s2 = 9*freq('00')-1, 27*freq('equal')-18*freq('00')+1
    for j, block in enumerate(blocks):
        l, h, a, b, *rates = block['range']
        terms = [switch, Q(l+h, 1000)*q-q2-Q(l*h, 10**6)]
        if b:
            terms.append(Q(a+b, 10000)*s-s2-Q(a*b, 10**8))
        for rate in rates:
            z = Q(rate, 100)
            terms.append(q-t+2*z*z*gaps-27*z*freq(2)+36*z**3*freq(4))
        values = zip(terms, block['multipliers'], strict=True)
        yield (Q(scores[j], n*10**6)+sum(v*m for v, m in values))/10**20


def audit():
    blocks = records()
    cuts, products = coefficients(blocks)
    scores = [tuple(labeled_scores(blocks, cuts, products, orbit, words))
              for orbit, words in orbit_words()]
    require(len(scores) == 307, 'orbit count')
    for block, column in zip(blocks, zip(*scores, strict=True), strict=True):
        upper = max(column)
        require(upper < 0 and upper == -check_block(block), f'disagreement at {block["range"]}')
    print('Full ordered tuples agree exactly on all', len(blocks), 'rational upper bounds')


if __name__ == '__main__':
    audit()
