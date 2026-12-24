"""Check the component mass bounds for seven-vertex signed blocks.

All weights in a row sum to 200. Costs and packing masses are scaled
quadratically. Only integer inequalities are used in the exclusion test.
"""
from itertools import combinations


def merged_pair():
    """Count monochromatic triples after identifying vertices 0 and 1."""
    sides = []
    for subset in combinations(range(1, 7), 3):
        side = set(subset)
        if 1 in side:
            side.add(0)
        sides.append(side)
    for triple in combinations(range(7), 3):
        count = sum(set(triple) <= side or side.isdisjoint(triple) for side in sides)
        expected = 8 if triple[:2] == (0, 1) else 2
        if count != expected or len(sides) != 20:
            raise ArithmeticError((triple, count))


def exclude(size, d, t):
    """Rule out 'size' components of total mass 200.

    d and t are lower bounds for the excess over 6/5 and the projected
    triangle mass. Charge is twelve times the capacity of zero edges.
    """
    required = {7: 24*t, 6: 90*d + 6*t, 5: 80*d}

    def visit(k, r, h, w):
        # k entries remain in decreasing order. Their sum is at most r,
        # each is at most h and their combined charge is at least w.
        w = max(w, required.get(k, 0))
        # The first inequality uses internal edges between components.
        # The second uses sum(x_i^2) <= h * sum(x_i).
        if w + 10*k*(k-1)*d > 3*r*r or w > 3*r*h:
            return 1
        if k == 1:
            raise ArithmeticError(("unresolved tail", size, d, t, r, h, w))
        nodes = 1
        # With v <= x < v+1, remove at least v in mass and at most
        # 3*(v+1)^2 in charge. The remaining entries are at most v+1.
        for v in range(min(h, r) + 1):
            nodes += visit(k-1, r-v, v+1, w - 3*(v+1)**2)
        return nodes

    return visit(size, 200, 200, 0)


if __name__ == "__main__":
    merged_pair()
    print("Merged pair: all 35 triples checked")
    rows = [(7, 90, 1050), (6, 180, 2100)]
    # If b - t/10 > 192, then 1000 < t <= 1600. Use the left
    # endpoint for the mass and the right one for d = b - t/5.
    rows.extend((7, 192 - (t+100)//10, t) for t in range(1000, 1600, 100))
    print("size   d     t   nodes")
    for size, d, t in rows:
        print(f"{size:4} {d:3} {t:5} {exclude(size, d, t):7}")
