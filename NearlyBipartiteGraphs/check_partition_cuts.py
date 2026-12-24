"""Finite checks of partition bounds and short paths, plus the 2000-vertex example."""
from itertools import combinations
from math import comb

from check_circulants import S40, require, triangle_free


def is_free(n, edges):
    neighbors = [set() for _ in range(n)]
    for u, v in edges:
        neighbors[u].add(v)
        neighbors[v].add(u)
    return all(neighbors[u].isdisjoint(neighbors[v]) for u, v in edges)


def match(left, right, adj):
    """Maximum matching across two disjoint independent sets."""
    if not left:
        return 0
    i = min(left)
    rest = left - {i}
    best = match(rest, right, adj)
    for j in right & adj[i]:
        best = max(best, 1 + match(rest, right - {j}, adj))
    return best


def direct(n, edges, u, v):
    """Keep as many edges as possible while identifying v with u."""
    image = [tuple(sorted((u if i == v else i, u if j == v else j))) for i, j in edges]
    for keep in range(len(edges), -1, -1):
        for chosen in combinations(image, keep):
            if (u, u) not in chosen and len(set(chosen)) == keep and is_free(n, chosen):
                return len(edges)-keep
    raise ArithmeticError("empty graph rejected")


def small_graphs(n):
    pairs = list(combinations(range(n), 2))
    count = tests = partitions = 0
    for bits in range(1 << len(pairs)):
        edges = [e for i, e in enumerate(pairs) if bits >> i & 1]
        if not is_free(n, edges):
            continue
        count += 1
        adj = [set() for _ in range(n)]
        for u, v in edges:
            adj[u].add(v)
            adj[v].add(u)
        for u, v in pairs:
            k = int(v in adj[u]) + len(adj[u] & adj[v])
            k += match(adj[u] - adj[v] - {v}, adj[v] - adj[u] - {u}, adj)
            require(direct(n, edges, u, v) == k, "short paths")
            tests += 1
        # Check every bipartition, allowing internal edges on both sides.
        for mask in range(1, 1 << n, 2):
            left = {i for i in range(n) if mask >> i & 1}
            a, b = len(left), n-len(left)
            if b == 0:
                continue
            x = sum(i in left and j in left for i, j in edges)
            y = sum(i not in left and j not in left for i, j in edges)
            z = len(edges)-x-y
            require(z*z <= (a*a-2*x)*(b*b-2*y), "cross capacity")
            partitions += 1
    require(tests == comb(n, 2)*count, "pair count")
    print(f"{n}: {count} graphs, {tests} identifications, {partitions} bipartitions")
    return count


def split_vertex():
    """Vertices in each ordinary part are twins. Keep just two special vertices."""
    n = 40
    triangle_free(n, S40)
    adj = [{(i+sign*d) % n for sign in (-1, 1) for d in S40} for i in range(n)]
    require(len({frozenset(row) for row in adj}) == n, "twins")
    require(all(adj[i] & adj[j] for i, j in combinations(range(n), 2) if j not in adj[i]),
            "not maximal")
    left = set(S40)
    right = adj[0]-left
    require(left.isdisjoint(right) and len(left) == len(right) == 5, "split")
    for group in (left, right):
        require(set.intersection(*(adj[i] for i in group)) == {0}, "image not forced")
    large = {0, 1, 3, 6, 7, 10, 11, 18, 19, 21, 22, 25, 26, 28, 29, 30, 31, 37, 38, 39}
    size = [99 if i in large else 1 for i in range(n)]
    edges = [(i, j) for i in range(n) for j in adj[i] if i < j]
    full = sum(size[i]*size[j] for i, j in edges)
    size[0] -= 2
    size.extend([1, 1])
    edges += [(i, 40) for i in left] + [(i, 41) for i in right] + [(40, 41)]
    require(sum(size) == 2000 and min(size) > 0 and is_free(n+2, edges), "split graph")
    total = sum(size[i]*size[j] for i, j in edges)
    require((full, total) == (576832, 576137), "edge totals")
    # Effective mass of part zero is sqrt(99²-2) > 98, so T > 1999.
    require(99**2-2 > 98**2 and 25*99 <= 2*2000, "part bound")
    require(2*full*10**6 < 288886*1999**2, "quartic criterion")
    require(2*total*10**6 > 286912*2000**2, "density comparison")
    print(f"Split F40: {sum(size)} vertices, {total} edges, both new images forced to 0")


if __name__ == "__main__":
    for order, expected in ((2, 2), (3, 7), (4, 41), (5, 388), (6, 5789)):
        require(small_graphs(order) == expected, "graph count")
    split_vertex()
