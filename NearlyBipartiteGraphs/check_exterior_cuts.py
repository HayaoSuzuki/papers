"""First-hit cuts and induced-path loads, with exact small-graph checks."""

from fractions import Fraction
from functools import cache
from itertools import combinations
from math import prod

from check_partial_deletion import require
from check_side_cuts import indices, mass


def edges_of(adj):
    return tuple((i, j) for i, a in enumerate(adj) for j in indices(a) if i < j)


def first_hit_cut(adj, x, initial=3):
    """Return a red mask and cost at most B_initial in original weight units.

    adj contains the open neighborhoods as bit masks, x positive rational
    weights. Optimize the first draws jointly. Use conditional expectations
    on all later layers. A tie is resolved by mask order.
    """
    require(isinstance(initial, int) and initial >= 1, "invalid number of draws")
    n = len(x)
    all_vertices = (1 << n) - 1
    require(len(adj) == n and all(t > 0 for t in x), "invalid graph or weights")
    for i, a in enumerate(adj):
        require(0 <= a <= all_vertices and not (a >> i & 1), "invalid neighborhood")
        for j in indices(a):
            require(adj[j] >> i & 1 and not (a & adj[j]), "asymmetry or triangle")
    edges = edges_of(adj)
    if not edges:
        return 0, Fraction()
    # Every candidate has a positive probability. The size of a layer
    # is allowed to be zero after the first unconditioned draw.
    layers = sorted({(adj[i] | adj[j], adj[i]) for i, j in edges})
    weights = [x[i] * x[j] for i, j in edges]
    pairs = [(1 << i) | (1 << j) for i, j in edges]
    residual = []
    for pair, w in zip(pairs, weights):
        hit = single = 0
        for (i, j), v in zip(edges, weights):
            mask = pair & (adj[i] | adj[j])
            if mask:
                hit += v
                if mask != pair:
                    single += v
        residual.append(Fraction(w * single, 2 * hit))

    def price(uncolored, red):
        # On untouched edges the original draw distribution still applies.
        cost = Fraction()
        for pair, w, rest in zip(pairs, weights, residual):
            if pair & uncolored == pair:
                cost += rest
            elif pair & uncolored:
                cost += Fraction(w, 2)
            elif pair & red in (0, pair):
                cost += w
        return cost, uncolored, red

    states = {(all_vertices ^ u, a) for u, a in layers}
    for _ in range(1, initial):
        # Keep repeated draws. Merging states is safe when taking a minimum.
        extended = {
            (left & ~u, red | (b & left))
            for left, red in states
            for u, a in layers
            for b in (a, u ^ a)
        }
        if extended == states:
            break
        states = extended
    cost, left, red = min(price(left, red) for left, red in states)
    while left:
        choices = (
            price(left & ~u, red | (b & left))
            for u, a in layers
            if u & left
            for b in (a, u ^ a)
        )
        new, left, red = min(choices, default=(cost, 0, red))
        require(new <= cost, "conditional cost increased")
        cost = new
    return red, cost


def stationary_components(adj, x):
    """Check the equality case directly, allowing different components."""
    unseen = (1 << len(x)) - 1
    while unseen:
        component = 0
        todo = unseen & -unseen
        while todo:
            low = todo & -todo
            component |= low
            todo = (todo | adj[low.bit_length() - 1]) & ~component
        unseen &= ~component
        group = {}
        for i in indices(component):
            group[adj[i]] = group.get(adj[i], 0) + x[i]
        if len(group) <= 2:
            continue
        if len(group) != 5 or len(set(group.values())) != 1:
            return False
        for neighbors in group:
            if len({adj[i] for i in indices(neighbors)}) != 2:
                return False
    return True


def three_layers(adj, x, edges, full, total, crossing, sequential):
    """Compare signed gains with the four actual cuts for each triple."""

    @cache
    def signed(a, b, c, d):
        return crossing(a, c) + crossing(b, d) - crossing(a, d) - crossing(b, c)

    @cache
    def priced(left, red):
        return sum(
            x[i] * x[j]
            for i, j in edges
            if not (left >> i & 1 or left >> j & 1)
            and ((red >> i) ^ (red >> j)) & 1 == 0
        )

    @cache
    def tail_value(left):
        return Fraction(crossing(left, full ^ left), 2) + sequential(left)

    layers = [(adj[i], adj[j], x[i] * x[j]) for i, j in edges]
    reward = extra = check = 0
    for a, b, u in layers:
        for c0, d0, v in layers:
            c, d = c0 & ~(a | b), d0 & ~(a | b)
            p = signed(a, b, c, d)
            seen = a | b | c | d
            for e0, f0, w in layers:
                e, f = e0 & ~seen, f0 & ~seen
                q = signed(a, b, e, f)
                r = signed(c, d, e, f)
                gain = max(-p + abs(q + r), p + abs(q - r))
                require(gain >= max(abs(p), abs(q), abs(r)), "one orientation lost")
                reward += u * v * w * gain
                extra += u * v * w * (gain - abs(p))
                left = full ^ (seen | e | f)
                direct = min(priced(left, a | y | z) for y in (c, d) for z in (e, f))
                check += u * v * w * (direct + tail_value(left))
    result = check / total**3
    require(
        result == sequential(full) - Fraction(reward, 2 * total**3),
        "three-layer expectation",
    )
    return result, Fraction(extra, 2 * total**3)


def check_graph(adj, x):
    """Compare independent path counts, cut expectations and an actual cut."""
    edges = edges_of(adj)
    full = (1 << len(x)) - 1
    red, cost = first_hit_cut(adj, x)
    value = sum(x[i] * x[j] for i, j in edges if not ((red >> i ^ red >> j) & 1))
    require(cost == value, "wrong cost for returned cut")
    if not edges:
        return (Fraction(),) * 4
    total = sum(x[i] * x[j] for i, j in edges)
    degree = [mass(x, a) for a in adj]
    probe = [sum(x[j] * degree[j] for j in indices(a)) for a in adj]
    common = [[mass(x, a & b) for b in adj] for a in adj]

    def internal(mask):
        return sum(x[i] * x[j] for i, j in edges if mask >> i & mask >> j & 1)

    def crossing(a, b):
        return sum(x[i] * mass(x, adj[i] & b) for i in indices(a))

    @cache
    def sequential(mask):
        # Condition on the next draw reaching at least one new vertex.
        s = Fraction()
        scale = 0
        for u, v in edges:
            touched = mask & (adj[u] | adj[v])
            if touched:
                rest = mask ^ touched
                scale += x[u] * x[v]
                s += (
                    x[u]
                    * x[v]
                    * (Fraction(crossing(rest, touched), 2) + sequential(rest))
                )
        return s / scale if scale else Fraction()

    record = {}
    paths = 0
    for vertices in combinations(range(len(x)), 4):
        mask = sum(1 << i for i in vertices)
        deg = {i: (adj[i] & mask).bit_count() for i in vertices}
        if sorted(deg.values()) != [1, 1, 2, 2]:
            continue
        paths += prod(x[i] for i in vertices)
        for i, j in combinations(vertices, 2):
            if adj[i] >> j & 1 or deg[i] == deg[j] == 1:
                pair = (i, j)
                record[pair] = record.get(pair, 0) + prod(
                    x[k] for k in vertices if k not in pair
                )

    initial = seq = adjusted = Fraction()
    cross = middle = save = 0
    matching = skew = False
    for i, j in combinations(range(len(x)), 2):
        b = sum(x[k] * common[k][j] for k in indices(adj[i]))
        if not (adj[i] >> j & 1):
            require(record.get((i, j), 0) == b, "nonedge load")
            continue
        u = adj[i] | adj[j]
        outside = full ^ u
        k = crossing(u, outside)
        w = x[i] * x[j]
        require(b == internal(u), "wrong internal weight")
        require(record.get((i, j), 0) == degree[i] * degree[j] - b + k, "edge load")
        middle += w * (degree[i] * degree[j] - b)
        cross += w * k
        matching |= internal(outside) > 0
        initial += Fraction(w * (total - b), 2 * total)
        xi = probe[i] + probe[j] - b
        seq += Fraction(w * (xi - b), 2 * xi)
        for a in indices(outside):
            skew |= common[a][i] != common[a][j]
        for s, t in edges:
            left, right = outside & adj[s], outside & adj[t]
            delta = sum(
                x[a]
                * (common[a][i] - common[a][j])
                * ((adj[s] >> a & 1) - (adj[t] >> a & 1))
                for a in indices(outside)
            )
            save += w * x[s] * x[t] * abs(delta)
            tail = outside ^ (left | right)
            adjustment = min(
                crossing(adj[i], left) + crossing(adj[j], right),
                crossing(adj[i], right) + crossing(adj[j], left),
            )
            adjusted += Fraction(w * x[s] * x[t], total**2) * (
                adjustment + Fraction(crossing(tail, full ^ tail), 2) + sequential(tail)
            )
    require(cross == 2 * paths == 2 * middle, "path multiplicities")
    require(sequential(full) == seq, "first-hit expectation")
    require(adjusted == seq - Fraction(save, 2 * total**2), "orientation difference")
    require((adjusted < seq) == skew and (seq < initial) == matching, "equality case")
    third, extra = three_layers(adj, x, edges, full, total, crossing, sequential)
    require(adjusted - third == extra, "incremental gain")
    require((third == adjusted) == stationary_components(adj, x), "third equality case")
    require(cost <= third <= adjusted <= seq <= initial, "cut bounds out of order")
    return initial, seq, adjusted, third


def all_orientations(adj, x):
    """Optimize all relative orientations after the entire sequence is known."""
    edges = edges_of(adj)
    layers = [(adj[i], adj[j], x[i] * x[j]) for i, j in edges]
    full = 0
    for mask in adj:
        full |= mask

    @cache
    def optimal(left, colors):
        if not left:
            return min(
                sum(x[i] * x[j] for i, j in edges if not ((red >> i ^ red >> j) & 1))
                for red in colors
            )
        total = 0
        value = Fraction()
        for a, b, w in layers:
            hits = (a | b) & left
            if hits:
                more = frozenset(
                    red | (label & left) for red in colors for label in (a, b)
                )
                total += w
                value += w * optimal(left ^ hits, more)
        return value / total

    return optimal(full, frozenset({0}))


def clebsch_example():
    generators = (1, 2, 4, 8, 15)
    adj = [sum(1 << (i ^ g) for g in generators) for i in range(16)]
    edges = edges_of(adj)
    require(len(edges) == 40, "Clebsch size")
    values = [
        sum(1 for i, j in edges if not ((red >> i ^ red >> j) & 1))
        for red in range(1 << 15)
    ]
    for u, v in edges:
        seen = adj[u] | adj[v]
        require(seen.bit_count() == 10, "overlapping sides")
        best = [len(edges)] * 6
        for red, val in enumerate(values):
            delta = ((red ^ adj[u]) & seen).bit_count()
            delta = min(delta, 10 - delta)
            best[delta] = min(best[delta], val)
        require(best == [12, 11, 8, 11, 11, 8], "cost at a fixed distance")
    x = (1,) * 16
    infinite = all_orientations(adj, x)
    require(infinite == Fraction(51188, 4199), "Clebsch limit")
    require(
        check_graph(adj, x)
        == (
            Fraction(27, 2),
            Fraction(480, 37),
            Fraction(480, 37),
            Fraction(37179, 2960),
        ),
        "Clebsch expectations",
    )
    print("Clebsch, cost for 0, 1 and 2 changes", 12, 11, 8, "all layers", infinite)


def graph(n, edges):
    adj = [0] * n
    for i, j in edges:
        adj[i] |= 1 << j
        adj[j] |= 1 << i
    return adj


def main():
    pairs = list(combinations(range(5), 2))
    count = 0
    for mask in range(1 << len(pairs)):
        adj = graph(5, (pairs[i] for i in indices(mask)))
        if any(adj[i] & adj[j] for i, j in edges_of(adj)):
            continue
        for x in [(1,) * 5, (1, 3, 2, 4, 1)]:
            upper = check_graph(adj, x)[-1]
            limit = all_orientations(adj, x)
            require(limit <= upper, "orientation limit")
            require(
                (limit == upper) == stationary_components(adj, x),
                "limiting equality case",
            )
            count += 1
    require(count == 776, "incorrect graph count")
    cycle = graph(5, ((i, (i + 1) % 5) for i in range(5)))
    require(check_graph(cycle, (1,) * 5) == (1, 1, 1, 1), "balanced pentagon")
    vertices = list(map(set, pairs))
    petersen = graph(
        10,
        (
            (i, j)
            for i, j in combinations(range(10), 2)
            if not vertices[i] & vertices[j]
        ),
    )
    cases = [
        ("pentagon", cycle, (1, 3, 2, 4, 1)),
        ("Petersen", petersen, (1,) * 10),
        ("weighted Petersen", petersen, tuple(range(1, 11))),
    ]
    print(count, "weighted graphs on five labeled vertices")
    for label, adj, x in cases:
        values = check_graph(adj, x)
        if label == "Petersen":
            require(
                values
                == (5, Fraction(60, 13), Fraction(60, 13), Fraction(12668, 2925)),
                "Petersen expectations",
            )
            require(all_orientations(adj, x) == Fraction(368, 91), "Petersen limit")
        print(
            label,
            "B0 B1 B2 B3 and cut",
            *(v / sum(x) ** 2 for v in (*values, first_hit_cut(adj, x)[1])),
        )

    clebsch_example()


if __name__ == "__main__":
    main()
