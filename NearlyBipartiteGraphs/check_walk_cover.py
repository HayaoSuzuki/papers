"""Finite checks for Lemma 6 and Appendix B of ErdosConjecture.tex.

The first test relaxes the graph conditions to pairwise constraints on
marked positions. The second integrates the two-ball separation probability
on sample graphs. Neither test is needed in the general proofs.
"""

from fractions import Fraction
from itertools import combinations


def check_marks(m, h):
    """Test every possible set of positive-weight marks, up to two on S."""
    length = m - 2*h
    arc = range(length + 1)
    inner = range(length + 1, m)

    def compatible(i, j):
        gap = abs(i - j)
        return (m - gap if gap % 2 else gap) <= 2*h

    # Scale every weight to an integer. The worst total is attained
    # for g = L+2 with every position on the odd arc selected:
    # removing a position decreases the sum by at most one.
    scale = 75 if h == 2 else 6*h*h
    penalty = 9 if h == 2 else 3
    counts = [min(h-1, sum(compatible(i, j) for j in inner)) for i in arc]
    weights = [scale-penalty*c for c in counts] + [4*scale//(3*h)]*(2*h-1)
    if sum(counts) > 2*h*h+2*h-4 or 25*sum(weights) < (25*(length+2)+1)*scale:
        raise ArithmeticError(("insufficient mass", m, h, counts))
    if not all(0 <= y <= scale for y in weights):
        raise ArithmeticError(("invalid weights", m, h))

    for g in range(5, min(11, length+2)+1, 2):
        # The smallest square sum uses the lightest g-1 selected positions.
        selected = sorted(weights[:length+1])[:g-1] + weights[length+1:]
        if 4*sum(y*y for y in selected) < (4*g-9)*scale*scale:
            raise ArithmeticError(("square sum", m, h, g))

    # Extend each choice on the odd arc by all compatible subsets on
    # the even arc. Do not assume a bound on their cardinality.
    neighbors = [sum(1 << j for j in inner if j != i and compatible(i, j))
                 for i in range(m)]

    def visit(rest, cost):
        if cost > 2*scale*scale:
            raise ArithmeticError(("excess squared weight", m, h, cost))
        total = 1
        while rest:
            bit = rest & -rest
            rest ^= bit
            j = bit.bit_length() - 1
            total += visit(rest & neighbors[j], cost + weights[j]**2)
        return total

    total = 0
    for k in range(3):
        for marks in combinations(arc, k):
            if k == 2 and not compatible(*marks):
                continue
            rest = sum(1 << j for j in inner)
            for i in marks:
                rest &= neighbors[i]
            total += visit(rest, sum(weights[i]**2 for i in marks))
    return total


def check_centers(g, tail, anchors):
    """A g-cycle with a pendant path, attached to T at chosen indices.

    Vertex i at an attachment meets a terminal of label i-1. All
    attachments thus agree with the natural map of the cycle to C_g.
    Empty anchors test the distance cap in a component disjoint from T.
    """
    n = g + tail
    vertices = range(n)
    edges = [(i, (i+1) % g) for i in range(g)]
    edges += [(i-1, i) for i in range(g, n)]
    weight = [1 + (i*i + 3*i + g) % 11 for i in vertices]
    mass = sum(weight)
    adj = [set() for _ in vertices]
    for v, w in edges:
        adj[v].add(w)
        adj[w].add(v)

    def distances(v):
        result = [n]*n
        result[v] = 0
        queue = [v]
        for a in queue:
            for b in adj[a]:
                if result[b] == n:
                    result[b] = result[a] + 1
                    queue.append(b)
        return result

    dist = [distances(v) for v in vertices]
    k = [min([g-1] + [dist[v][a]+1 for a in anchors]) for v in vertices]
    # Represent the g colors at a vertex by the bits of one integer.
    all_bits = (1 << g)-1
    cycle = [0]
    for i in range(g-1):
        cycle.append(cycle[-1] ^ all_bits ^ (1 << i))
    center_color = [0]*n
    for p in vertices:
        if anchors:
            a = min(anchors, key=lambda i: dist[p][i])
            center_color[p] = cycle[a-1] ^ (all_bits if (dist[p][a]+1) % 2 else 0)

    def color(v, p):
        return center_color[p] ^ (all_bits if dist[v][p] % 2 else 0)

    for a in anchors:
        if g-(color(a, a) ^ cycle[a-1]).bit_count() > 6:
            raise ArithmeticError(("attachment", g, a))

    total = Fraction(0)
    for v, w in edges:
        # Integrate over every interval where these two balls are fixed.
        points = sorted({Fraction(1, 2)} | {Fraction(i, k[t]) for t in (v, w)
                                           for i in range((k[t]+1)//2)})
        cutoff = Fraction(5, 2*min(k[v], k[w]))
        if cutoff < Fraction(1, 2):
            points = sorted(set(points) | {cutoff})
        prob = [Fraction(0), Fraction(0)]
        small = Fraction(0)
        for left, right in zip(points, points[1:]):
            a, b = [{p for p in vertices if dist[t][p] <= left*k[t]} for t in (v, w)]
            union = sum(weight[p] for p in a | b)
            for i, diff in enumerate((a-b, b-a)):
                chance = 2*(right-left)*sum(weight[p] for p in diff)/union
                if left < cutoff:
                    small += chance
                else:
                    prob[i] += chance
            for p in a:
                for q in b:
                    errors = g-(color(v, p) ^ color(w, q)).bit_count()
                    if errors > (0 if p == q else 2*(k[v]+k[w])+5):
                        raise ArithmeticError(("color", g, v, w, p, q))
        if small*min(k[v], k[w]) > 5:
            raise ArithmeticError(("small radius", g, v, w))
        for t, probability in zip((v, w), prob):
            d = sum(weight[j] for j in adj[t])
            if 10*d*k[t]*probability > 15*mass-9*d:
                raise ArithmeticError(("separation", g, t))
        total += weight[v]*weight[w]*(2*(k[v]+k[w])+5)*(small+sum(prob))
    if total > 11*mass**2:
        raise ArithmeticError(("total cost", g, tail, anchors))
    return len(edges)


def main():
    cases = [(m, h) for m in range(7, 30, 2) for h in range(2, (m-1)//2)]
    cases += [(39, 5), (45, 7), (63, 8), (101, 4)]
    print(f"{len(cases)} spans, {sum(check_marks(*c) for c in cases)} mark sets")
    examples = [(g, tail, anchors) for g in (7, 9, 21, 23, 41)
                for tail, anchors in [(0, ()), (g, (0,)), (3, (1, g//2, g-1))]]
    print(f"{len(examples)} extensions, {sum(check_centers(*c) for c in examples)} edges")


if __name__ == "__main__":
    main()
