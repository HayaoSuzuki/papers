"""Apply the seven-root cuts and compute their exact distribution on small graphs.

The independent C++ checker verifies the polynomial certificate. Here the graph
is a list of open-neighborhood masks and weights are positive rationals. Root
tuples may repeat vertices. All cut costs are in the original weight units.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, permutations
from math import factorial, prod
from pathlib import Path

from check_exterior_cuts import edges_of, graph
from check_partial_deletion import require
from check_side_cuts import indices

ORDER = 7
POSITIONS = range(ORDER)
ROOT_BITS = [(i, j) for j in POSITIONS for i in range(j)]
FILENAME = Path(__file__).with_name("root_recoloring.txt")


def renamings(code):
    """Orbit of a labeled graph. Distinct positions can represent twins."""
    edges = [ROOT_BITS[b] for b in indices(code)]
    bit = [
        [1 << (max(i, j) * (max(i, j) - 1) // 2 + min(i, j)) for i in POSITIONS]
        for j in POSITIONS
    ]
    return {sum(bit[p[i]][p[j]] for i, j in edges) for p in permutations(POSITIONS)}


def read_cuts(path=FILENAME):
    """Return one representative and its orbit size for each nonempty type."""
    rules = defaultdict(list)
    with path.open() as stream:
        require(next(stream).split() == ["G", "11000", "10000000"], "wrong target")
        for line in stream:
            if line.strip() == "E":
                require(not stream.read(), "extra data")
                break
            if not line.startswith("C "):
                continue
            _, r, t, color, w = line.split()
            code = int(t)
            require(r == "7" and 0 < code < 1 << 21 and int(w) > 0, "bad rule")
            require(len(color) == 128 and set(color) == {"0", "1"}, "bad colors")
            rules[code].append((int(w), color))
        else:
            raise ValueError("missing end of certificate")
    covered = set()
    for code, cuts in sorted(rules.items()):
        orbit = renamings(code)
        require(covered.isdisjoint(orbit), "repeated type")
        covered.update(orbit)
        m = len(orbit)
        require(factorial(7) % m == 0, "bad orbit")
        total = sum(w for w, _ in cuts)
        require(
            21 * total >= 2 * 10**14 * m * code.bit_count(), "insufficient cut weight"
        )
        yield code, m, cuts
    require(
        len(rules) == 106 and len(covered) == 133500, "incomplete set of root types"
    )


def embeddings(adj, code, first=None):
    """All ordered tuples with exactly the given adjacency pattern."""
    full = (1 << len(adj)) - 1
    roots = []

    def extend(j):
        if j == ORDER:
            yield tuple(roots)
            return
        allowed = (1 << first) if first is not None and not j else full
        for i, u in enumerate(roots):
            if code >> (j * (j - 1) // 2 + i) & 1:
                allowed &= adj[u]
            else:
                allowed &= ~adj[u]
        for v in indices(allowed):
            roots.append(v)
            yield from extend(j + 1)
            roots.pop()

    yield from extend(0)


def apply_cut(adj, roots, color):
    """Return the red mask. The jth bit tests adjacency to root j."""
    return sum(
        1 << i
        for i, a in enumerate(adj)
        if color[sum(((a >> v) & 1) << j for j, v in enumerate(roots))] == "1"
    )


def order_key(roots):
    return tuple(sorted(roots))


def best_for_sample(adj, x, table, sample):
    """Minimize over every rule and order for one given tuple, including repeats."""
    require(
        len(sample) == 7 and all(0 <= j < len(adj) for j in sample), "invalid roots"
    )
    rules = {t: cuts for t, m, cuts in table}
    edges = edges_of(adj)
    best = None
    for roots in set(permutations(sample)):
        t = sum(
            ((adj[roots[i]] >> roots[j]) & 1) << b for b, (i, j) in enumerate(ROOT_BITS)
        )
        for _, color in rules.get(t, ()):
            red = apply_cut(adj, roots, color)
            price = sum(
                x[i] * x[j] for i, j in edges if not ((red >> i ^ red >> j) & 1)
            )
            candidate = (price, red, roots, t, color)
            if best is None or candidate < best:
                best = candidate
    require(best is not None, "the roots must span an edge")
    return best


def distribution(adj, x, table, translations=None):
    """Return a best witness, the weighted mean and the mean after optimizing the order.

    For vertex-transitive examples one may provide weight-preserving permutations
    sending the first vertex to each possible image. Otherwise enumerate all.
    """
    n = len(adj)
    require(n == len(x) and all(w > 0 for w in x), "invalid weights")
    for i, a in enumerate(adj):
        require(0 <= a < 1 << n and not (a >> i & 1), "invalid neighborhood")
        require(
            all(adj[j] >> i & 1 and not (a & adj[j]) for j in indices(a)),
            "triangle or asymmetry",
        )
    edges = edges_of(adj)
    require(edges, "an edge is needed")
    copies = 1
    if translations is not None:
        require({p[0] for p in translations} == set(range(n)), "not transitive")
        for p in translations:
            require(
                sorted(p) == list(range(n)) and all(x[i] == x[p[i]] for i in p),
                "not weight preserving",
            )
            require(all(adj[p[i]] >> p[j] & 1 for i, j in edges), "not an automorphism")
        copies = n
        translations = list({p[0]: p for p in translations}.values())
    weights = [(x[i] * x[j], (1 << i) | (1 << j)) for i, j in edges]
    prices = {}

    def cost(red):
        if red not in prices:
            prices[red] = sum(w for w, e in weights if red & e in (0, e))
        return prices[red]

    normalizer = 42 * sum(w for w, e in weights) * sum(x) ** 5
    best = None
    frequency = Counter()
    minima = {}
    expectation = weight = Fraction()
    for t, m, cuts in table:
        scale = m * t.bit_count() * copies
        mass = price = 0
        for roots in embeddings(adj, t, 0 if translations is not None else None):
            p = prod(x[i] for i in roots)
            mass += p
            key = order_key(roots)
            frequency[key] += scale * p
            low = sum(x) ** 2
            for w, color in cuts:
                red = apply_cut(adj, roots, color)
                value = cost(red)
                low = min(low, value)
                price += p * w * value
                candidate = (value, red, roots, t, color)
                if best is None or candidate < best:
                    best = candidate
            if translations is None:
                minima[key] = min(low, minima.get(key, low))
            else:
                # Each possible first vertex is an image of vertex zero.
                # Only multisets containing zero contribute to frequency.
                for perm in translations:
                    image = order_key(perm[i] for i in roots)
                    if image[0] == 0:
                        minima[image] = min(low, minima.get(image, low))
        weight += mass * scale
        expectation += Fraction(scale * price, sum(w for w, color in cuts))
    require(weight == normalizer, "root probabilities do not sum to one")
    adaptive = Fraction(
        sum(w * minima[key] for key, w in frequency.items()), normalizer
    )
    require(best[0] <= adaptive <= expectation / normalizer, "adaptive choice")
    return best, expectation / normalizer, adaptive


def main():
    rules = list(read_cuts())
    require(sum(len(cuts) for t, m, cuts in rules) == 291, "cut count")
    pairs = list(combinations(range(5), 2))
    petersen = graph(
        10,
        (
            (i, j)
            for i, j in combinations(range(10), 2)
            if set(pairs[i]).isdisjoint(pairs[j])
        ),
    )
    automorphisms = [
        tuple(pairs.index(tuple(sorted((p[i], p[j])))) for i, j in pairs)
        for p in permutations(range(5))
    ]
    cube = [sum(1 << (i ^ g) for g in (1, 2, 4, 8, 15)) for i in range(16)]
    shifts = [tuple(i ^ j for i in range(16)) for j in range(16)]
    cycle = graph(5, ((i, (i + 1) % 5) for i in range(5)))
    for name, adj, x, auto, optimum, expected, scaled in [
        (
            "weighted pentagon",
            cycle,
            (1, 3, 2, 4, 1),
            None,
            1,
            Fraction(2764082, 1771561),
            2680650203,
        ),
        (
            "Petersen",
            petersen,
            (1,) * 10,
            automorphisms,
            3,
            Fraction(85793, 25000),
            3704639100,
        ),
        ("Clebsch", cube, (1,) * 16, shifts, 8, Fraction(5367003, 524288), 11003226239),
    ]:
        best, mean, adaptive = distribution(adj, x, rules, auto)
        value, red, roots, t, _ = best
        require(value == optimum == best_for_sample(adj, x, rules, roots)[0], "minimum")
        require(adaptive == expected and 25 * adaptive < sum(x) ** 2, "adaptive cut")
        require(scaled < 10**9 * mean < scaled + 1, "mean cost")
        print(
            name,
            "minimum",
            value,
            "mean times 10^9 rounded down",
            scaled,
            "adaptive",
            adaptive,
            "red",
            red,
            "roots",
            roots,
            "type",
            t,
        )


if __name__ == "__main__":
    main()
