"""Rational certificates and deterministic cuts for the two-sample extension."""
from fractions import Fraction as Q
from itertools import product

from check_attachments import choices, core_check, extensions
from check_circulants import require
from check_three_colors import bernstein

# Maximum outside mass, imbalance threshold, allowance for other classes,
# root probability, lambda, switch, core bound, outside bound, offset.
ROWS = (
    (Q("1/2"), Q("1/10"), Q("3/128"), Q(".414"), Q(".717"), Q(".573"),
     Q(".04046"), Q(".06005"), Q(".0104")),
    (Q("5/9"), Q("1/10"), Q(0), Q(".405"), Q(".725"), Q(".574"),
     Q(".04057"), Q(".06055"), Q(".0112")),
    (Q("1/2"), Q("1/7"), Q(0), Q(".4"), Q(".742"), Q(".578"),
     Q(".04158"), Q(".06022"), Q(".01")),
)


def offsets(a, delta):
    """Each entry gives an interval and a quadratic lower bound for P."""
    k = (1+2*a)/6
    w = (1-a)/3
    return [
        (0, 40, (k+delta, 0, w)),
        (40, 50, (k, 0, w)),
        (50, 100, (k-delta, 0, w)),
        (0, 100, ((1+a)/4-Q(1, 25), Q(2, 25), 0)),
        (0, 100, (-Q(1, 10), Q(3, 5), 0)),
    ]


def certificate():
    for cap, h, q, a, lam, switch, b, beta, delta in ROWS:
        grid = sorted({Q(i, 100) for i in range(83)} | {switch})
        require(len(grid) == 84 and Q(1, 5) <= cap, "intervals")
        core = core_check(a, lam, switch, b, h, grid)
        require(0 < a <= Q(3, 5) and 0 <= Q(2, 3)-a/6 <= Q(3, 5)
                and (1-a)/3 >= Q(24, 125), "mixing")
        require(a-(1-a)/2 >= 6*q/5, "outside saving")
        require(0 < 48*delta <= 1-a, "different labels")
        require(beta >= Q(1, 25), "concavity")
        margins = [(1+r)**2/25-b-a*r/6-beta*r*r for r in (Q(1, 5), cap)]
        require(min(margins) >= Q(1, 50000), "endpoints")
        # Subtract the square of each proposed lower bound from P(t)^2.
        mins = []
        for lo, hi, (v, w, z) in offsets(a, delta):
            factor = 4*a/(6*cap)
            poly = [4*a*beta-v*v, factor*(a-6*q/5)-2*v*w,
                    -2*factor*(1-a)-2*v*z-w*w, 2*factor*(1-a)-2*w*z, -z*z]
            for t in (Q(0), Q(1, 4), Q(1, 2), Q(3, 4), Q(1)):
                g = t*(a-6*q/5-2*(1-a)*t*(1-t))
                require(sum(c*t**j for j, c in enumerate(poly)) ==
                        4*a*(beta+g/(6*cap))-(v+w*t+z*t*t)**2, "outside expansion")
            values = []
            for i in range(lo, hi):
                values.extend(bernstein(poly, Q(i, 100), Q(i+1, 100)))
            require(min(values) > 0, f"outside polynomial {lo}, {hi}, {min(values)}")
            mins.append(int(10**6*min(values)))
        print(f"A = {a}: core minimum {min(core)}, outside minima {mins} "
              f"(millionths), endpoint margins {margins}")


def attachment_data(colors, x, adj):
    """Inputs use the indexing of check_attachments.choices, with integer weights."""
    n = len(colors)
    mass = sum(x[:n])
    require(all(w > 0 for w in x) and len(adj) == len(x), "vertex weights")
    require(all(3*sum(x[v] for v in range(n) if colors[v] == c) == mass
                for c in range(3)), "class masses")
    require(all(v not in adj[v] and all(v in adj[u] and not adj[v] & adj[u]
                for u in adj[v]) for v in range(len(x))), "triangle-free graph")
    require(all(0 <= c <= 2 for c in colors) and all(
        colors[v] != colors[u] for v in range(n) for u in adj[v] if u < n),
        "proper coloring")
    outside = range(n, len(x))
    label, p, q, miss = {}, {}, {}, {}
    for v in outside:
        row = [sum(x[w] for w in adj[v] if w < n and colors[w] == c) for c in range(3)]
        p[v] = max(row)
        label[v] = row.index(p[v])
        q[v] = sum(row)-p[v]
        miss[v] = 1-Q(3*p[v], mass)
    return label, p, q, miss


def class_changes(colors, x, adj, label, prob):
    """Best expected gain from changing an independent subset of one class."""
    changes = []
    gain = 0
    for red in range(3):
        sets = [set() for _ in range(3)]
        scores = [0]*3
        for v, c in enumerate(colors):
            field = 0
            for u in adj[v]:
                if u in label:
                    value = 2*prob[u]-1
                    other = label[u]
                else:
                    value = 1
                    other = colors[u]
                field += x[u]*value*(1 if (c == red) == (other == red) else -1)
            if field > 0:
                scores[c] += x[v]*field
                sets[c].add(v)
        gain += max(scores)
        changes.append(sets[scores.index(max(scores))])
    return changes, Q(gain, 3)


def sample_cuts(colors, x, adj, data, adjust=False):
    """Fix one sample pair at a time by conditional expectation.

    Return the three red sets, and the conditional means including their
    initial value. None of the choices requires a search over six vertices.
    """
    n = len(colors)
    label, p, q, miss = data
    edges = [(v, u) for v in label for u in adj[v] if v < u]
    base = Q(sum(x[v]*x[u] for v in range(n) for u in adj[v] if v < u < n), 3)
    flips = {}

    def mean():
        total = base
        prob = {v: flips[v] if v in flips else miss[v]**2 for v in label}
        for v in label:
            total += x[v]*(Q(2*q[v], 3)+prob[v]*(p[v]-Q(q[v], 3)))
        for v, u in edges:
            if label[v] != label[u]:
                split = prob[v]+prob[u]-2*prob[v]*prob[u]
                total += x[v]*x[u]*(1+split)*Q(1, 3)
            elif v in flips:
                total += x[v]*x[u]*(flips[v] == flips[u])
            else:
                both = (miss[v]+miss[u]-1)**2
                total += x[v]*x[u]*(1-prob[v]-prob[u]+2*both)
        if adjust:
            total -= class_changes(colors, x, adj, label, prob)[1]
        return total

    means = [mean()]
    for c in range(3):
        group = [v for v in label if label[v] == c]
        # Repeated samples are allowed. Equal hit sets give identical flips.
        hits = {frozenset(v for v in group if v in adj[w])
                for w in range(n) if colors[w] == c}
        best = None
        for hit in sorted({s | t for s in hits for t in hits}, key=sorted):
            flips.update((v, v not in hit) for v in group)
            cost = mean()
            if best is None or cost < best:
                best, chosen = cost, hit
        flips.update((v, v not in chosen) for v in group)
        means.append(best)
    cuts = [({v for v in range(n) if colors[v] == i} |
             {v for v in label if (label[v] != i) != flips[v]}) for i in range(3)]
    if adjust:
        changes, _ = class_changes(colors, x, adj, label, flips)
        cuts = [red ^ switch for red, switch in zip(cuts, changes)]
    return cuts, means


def two_sample_cut(colors, x, adj):
    """Choose the cheapest candidate and make one pass of improving flips."""
    data = attachment_data(colors, x, adj)
    sampled, _ = sample_cuts(colors, x, adj, data)
    labels = [data[0][v] for v in range(len(colors), len(x))]
    adjusted, _ = sample_cuts(colors, x, adj, data, adjust=True)
    cuts = sampled+adjusted+list(choices(colors, x, adj, labels))
    edges = [(v, u, x[v]*x[u]) for v in range(len(x)) for u in adj[v] if v < u]

    def cost(red):
        return sum(w for v, u, w in edges if (v in red) == (u in red))

    red = min(cuts, key=cost)
    # One pass over the vertices can capture gains in several classes.
    for v in range(len(x)):
        if sum(x[u] if (v in red) == (u in red) else -x[u] for u in adj[v]) > 0:
            red.symmetric_difference_update({v})
    return cost(red), red


def test_cuts(colors, x, adj, enumerate_pairs=False):
    n = len(colors)
    mass = sum(x[:n])
    r = Q(sum(x[n:]), mass)
    data = attachment_data(colors, x, adj)
    label, p, q, miss = data
    classes = [[v for v in range(n) if colors[v] == c] for c in range(3)]
    edges = [(v, u, x[v]*x[u]) for v in range(len(x)) for u in adj[v] if v < u]

    def cost(red):
        return sum(w for v, u, w in edges if (v in red) == (u in red))

    sampled, means = sample_cuts(colors, x, adj, data)
    require(all(a >= b for a, b in zip(means, means[1:])), "conditional means")
    costs = list(map(cost, sampled))
    require(sum(costs) == 3*means[-1], "sampled cuts")
    changes, gain = class_changes(colors, x, adj, label, {v: miss[v]**2 for v in label})
    if enumerate_pairs:
        # Directly integrate over samples, independently of the edge formulas.
        total = revised = 0
        for pairs in product(*(product(c, repeat=2) for c in classes)):
            weight = 1
            for i, j in pairs:
                weight *= x[i]*x[j]
            for c in range(3):
                red = set(classes[c])
                for v in label:
                    hit = any(w in adj[v] for w in pairs[label[v]])
                    if (label[v] == c) != hit:
                        red.add(v)
                total += weight*cost(red)
                revised += weight*cost(red ^ changes[c])
        require(total-revised == 3*gain*Q(mass, 3)**6, "enumerated recoloring gain")
        require(total == 3*means[0]*Q(mass, 3)**6, "enumerated sample mean")

    old = [cost(cut) for cut in choices(colors, x, adj, list(label.values()))]
    adjusted, lower = sample_cuts(colors, x, adj, data, adjust=True)
    require(means[0]-lower[0] == gain and gain >= 0, "initial recoloring gain")
    require(all(a >= b for a, b in zip(lower, lower[1:])), "reoptimized conditional means")
    adjusted_costs = list(map(cost, adjusted))
    require(sum(adjusted_costs) == 3*lower[-1], "final recolorings")
    best = min(costs+[old[-1]])
    improved = min(adjusted_costs+[old[-1]])
    result, red = two_sample_cut(colors, x, adj)
    require(cost(red) == result <= min(best, improved, *old), "returned cut")
    missing = sum(x[v]*(Q(mass, 3)-p[v]) for v in label)
    other = sum(x[v]*q[v] for v in label)
    correction = sum(x[v]*q[v]*miss[v]**2 for v in label)
    applicable = 0
    for cap, h, kappa, a, *_ in ROWS:
        if not Q(1, 5) <= r <= cap:
            continue
        applicable += 1
        excess = 0
        for v in range(n):
            row = [sum(x[w] for w in group if w in adj[v]) for group in classes]
            excess += x[v]*max(0, 2*max(row)-(1+h)*sum(row))
        err = excess+Q(3, 5)*(other-Q(8, 25)*correction-kappa*missing)
        require(best <= Q(sum(x)**2, 25)-Q(mass**2, 50000)+err, "two-sample bound")
        require(improved <= Q(sum(x)**2, 25)-Q(mass**2, 50000)+err-(1-a)*gain,
                "adjusted bound")
    require(applicable > 0, "outside mass")
    return old, costs, result


def small():
    count = improved = refined = 0
    for adj in extensions():
        for x in ([15]*6+[5, 13], [11, 13, 17, 19, 17, 13, 16, 29], [15]*6+[27, 23]):
            old, new, answer = test_cuts([0, 1, 2]*2, x, adj, enumerate_pairs=True)
            count += 1
            improved += int(min(new) < min(old))
            refined += int(answer < min(old))
    require(count == 3*523, "number of extensions")
    print(f"C6: {count} weighted cases, {improved} strict improvements with sampling, "
          f"{refined} after recoloring")


def exact_cost(x, adj):
    """Branch on one color per twin class. A global flip fixes the first color."""
    order = sorted(range(len(x)), key=lambda v: -x[v]*sum(x[u] for u in adj[v]))
    earlier = [[(u, x[v]*x[u]) for u in adj[v] if u in order[:i]]
               for i, v in enumerate(order)]
    best = sum(x[v]*x[u] for v in range(len(x)) for u in adj[v] if u < v)
    color = {}

    def visit(i, cost):
        nonlocal best
        if cost >= best:
            return
        if i == len(order):
            best = cost
            return
        v = order[i]
        for side in range(2 if i else 1):
            color[v] = side
            visit(i+1, cost+sum(w for u, w in earlier[i] if color[u] == side))

    visit(0, 0)
    return best


def example():
    # Blow up each core vertex four times. For each color class,
    # split a single copy off one vertex and attach a separate K_{4,6}.
    colors = [i//5 for i in range(15)]+[0, 1, 2]
    x = [3, 4, 4, 4, 4]*3+[1]*3+[4, 6]*3
    adj = [set() for _ in x]

    def join(i, j):
        adj[i].add(j)
        adj[j].add(i)

    pos = list(range(15))+[0]*3
    for v in range(18):
        for u in range(v):
            if colors[u] != colors[v] and (pos[u]-pos[v]) % 5 in (1, 4):
                join(v, u)
    for i in range(3):
        join(18+2*i, 19+2*i)
        join(15+i, 18+2*i)
        for v in range(5*i, 5*i+5):
            join(v, 19+2*i)
    for left in (18, 19):
        for delta in (2, 4):
            join(left, left+delta)
    require(sum(x[v]*x[u] for v in range(24) for u in adj[v] if v < u) == 1010,
            "edge count")
    old, new, _ = test_cuts(colors, x, adj)
    require(old[:3] == [232, 284, 284] and new == [172, 224, 224], "example class cuts")
    # Even with arbitrary colors on X, every root cut costs at least 198.
    # Outside the root class, 8 vertices are red and 12 are blue.
    lower = 96
    for i in range(3):
        red_counts = range(8, 17) if i == 0 else (8,)
        lower += min(4*(1-z if left else z)+6*(19-d+z if right else d-z)
                     +24*(left == right)
                     for d in red_counts for z in (0, 1) if 0 <= d-z <= 19
                     for left, right in product((0, 1), repeat=2))
    require(lower == 198 and min(old) >= lower, "root cut lower bound")
    answer, _ = two_sample_cut(colors, x, adj)
    require(exact_cost(x, adj) == answer == 164, "90-vertex optimum")
    print(f"90 vertices: classes {old[0]}, root lower bound {lower}, samples {new[0]}, "
          f"optimum {answer}")


if __name__ == "__main__":
    certificate()
    small()
    example()
