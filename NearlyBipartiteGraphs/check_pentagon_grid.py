"""Exhaust the supports of the two-pentagon coloring without the Lean tree."""

from collections import Counter
from itertools import combinations, product

R = range(5)
SIGNS = (1, -1)
CELLS = tuple(product(R, repeat=2))
FIRST = "20101"
SECOND = "01202"
JOINT = ("..2.2", "0..0.", ".1211", "0.202", ".1.11")


def near(i, j):
    return (i - j) % 5 in (1, 4)


def check_palette():
    labels = [(i, None, FIRST[i]) for i in R] + [(None, i, SECOND[i]) for i in R]
    labels += [(i, j, JOINT[i][j]) for i, j in CELLS if JOINT[i][j] != "."]
    assert len(labels) == 25 and {x[-1] for x in labels} == set("012")
    for u, v in combinations(labels, 2):
        shared = [near(i, j) for i, j in zip(u[:2], v[:2]) if None not in (i, j)]
        if shared and all(shared):
            assert u[2] != v[2], (u, v)


def mask(cells):
    return sum(1 << (5 * i + j) for i, j in cells)


def supports():
    rows = [
        x
        for x in range(32)
        if all(not (x >> j & 1 and x >> ((j + 1) % 5) & 1) for j in R)
    ]
    assert len(rows) == 11
    for grid in product(rows, repeat=5):
        if not any(grid[i] & grid[i - 1] for i in R):
            yield sum(row << (5 * i) for i, row in enumerate(grid))


def check_targets():
    # Columns in the last table of the proof, in cyclic coordinates.
    templates = [
        ("21 23 32 34 43", "12 14 20 23 34"),
        ("04 13 22 33 34", "20 22 31 40 42"),
        ("22 23 32 34 44", "03 14 20 23 31"),
        ("22 23 33 34 44", "03 14 20 31 42"),
    ]
    omitted = []
    for skip, extra in templates:
        cells = {(int(r), int(c)) for r, c in skip.split()}
        vertices = [(i, None) for i in R] + [(None, j) for j in R]
        vertices += [
            (i, j) for i, j in CELLS if JOINT[i][j] != "." and (i, j) not in cells
        ]
        assert len(vertices) == 20
        edges = set()
        colors = list(FIRST + SECOND) + [JOINT[i][j] for i, j in vertices[10:]]
        for i, j in combinations(range(20), 2):
            shared = [
                near(a, b)
                for a, b in zip(vertices[i], vertices[j])
                if None not in (a, b)
            ]
            if shared and all(shared):
                edges.add((i, j))
        joins = {(int(r), 5 + int(c)) for r, c in extra.split()}
        assert len(joins) == 5 and not joins & edges
        edges.update(joins)
        assert all(colors[i] != colors[j] for i, j in edges)
        for i, j, k in combinations(range(20), 3):
            assert not {(i, j), (j, k), (i, k)} <= edges
        omitted.extend(
            mask(
                (i, j)
                for i, j in CELLS
                if ((a + s * i) % 5, (b + j) % 5) not in vertices
            )
            for a, b, s in product(R, R, SIGNS)
        )
    return omitted


def check_supports():
    # Permit translations of both indices and a reflection of the first.
    holes = [
        mask((i, j) for i, j in CELLS if JOINT[(a + s * i) % 5][(b + j) % 5] == ".")
        for a, b, s in product(R, R, SIGNS)
    ]
    distinct = [
        mask((i, j) for i, j in CELLS if FIRST[(a + s * i) % 5] != SECOND[(b + j) % 5])
        for a, b, s in product(R, R, SIGNS)
    ]
    forbidden = {
        mask((i, (b + 2 * s * i) % 5) for i in R) for b, s in product(R, SIGNS)
    }
    diagonals = [
        mask(((i + s) % 5, (j + t) % 5) for s, t in product(SIGNS, repeat=2))
        for i, j in CELLS
    ]
    grids = set(supports())
    assert len(grids) == 25531
    excluded = {g for g in grids if all(g & h for h in holes)}
    assert len(excluded) == 10 and excluded == forbidden
    # Every other support extends to a maximal one inside this family.
    family = grids - excluded
    maximal = [
        g
        for g in family
        if all(g & (1 << i) or (g | (1 << i)) not in family for i in range(25))
    ]
    counts = Counter()
    targets = check_targets()
    for grid in maximal:
        assert any(not grid & missing for missing in targets)
        gaps = sum(1 << i for i, d in enumerate(diagonals) if not grid & d)
        assert gaps in grids and gaps.bit_count() >= 5
        assert any(
            not grid & h and not gaps & ~different
            for h, different in zip(holes, distinct)
        ), grid
        counts[grid.bit_count(), gaps.bit_count()] += 1
    assert counts == {(8, 5): 50, (9, 6): 150, (10, 5): 10}
    print("supports", len(grids), "outside the palette", len(excluded))
    print("maximal extensions by size and missing pairs", dict(sorted(counts.items())))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("enable assertions")
    check_palette()
    check_supports()
