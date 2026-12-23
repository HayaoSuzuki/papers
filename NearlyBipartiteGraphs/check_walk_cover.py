"""Independent checks for the short-walk estimates in ErdosConjecture.tex.

An arc is a block of cyclic steps admitting a two-step replacement.
Only necessary restrictions on these arcs are used, so unrealizable
configurations are allowed. All reductions are rounded up to thousandths.
"""

from itertools import combinations

LOSS = {4: 184, 6: 293, 8: 368}


def block(start, length, n):
    return sum(1 << (i % n) for i in range(start, start + length))


def loss(arcs):
    """The next position after the last edge belongs to the arc as well."""
    occupied = 0
    total = 0
    for length, _, positions in sorted(arcs, reverse=True):
        total += LOSS[length] * (positions & ~occupied).bit_count()
        occupied |= positions
    return total


def middle(arcs, n):
    """Find four consecutive positions hitting each marked triple twice."""
    if not arcs:
        return []
    triples = []
    for _, edges, _ in arcs:
        start = next(i for i in range(n) if block(i, 4, n) == edges)
        triples.append(sum(1 << ((start + d) % n) for d in (0, 2, 4)))
    for i in range(n):
        positions = block(i, 4, n)
        if all((p & positions).bit_count() >= 2 for p in triples):
            # Give these positions the same weight as for a six-edge arc.
            return [(6, 0, positions)]
    raise ArithmeticError(("no suitable middle block", arcs, n))


def compatible(a, b, excess):
    # Use both shortcuts in cyclic order, reversing any overlapping steps.
    # With a nested pair the test is vacuous.
    overlap = (a[1] & b[1]).bit_count()
    return a[0] + b[0] - 4 - 2 * overlap <= excess


def families(chosen, candidates, excess):
    """Enumerate by increasing index, pruning impossible pairs and triples."""
    yield chosen
    for i, a in enumerate(candidates):
        if any(not compatible(a, b, excess) for b in chosen):
            continue
        outside = [b for b in chosen if not b[1] & a[1]]
        if any(not b[1] & c[1] and a[0] + b[0] + c[0] - 6 > excess
               for b, c in combinations(outside, 2)):
            continue
        yield from families(chosen + [a], candidates[i + 1:], excess)


def check(g, excess, longest):
    n = g + excess

    def arcs(length):
        return [(length, block(i, length, n), block(i, length + 1, n))
                for i in range(n)]

    # Rotate one longest arc to start at zero. In the six-step excess
    # case with longest length four, even lowering every position works.
    root, *others = arcs(longest)
    if longest == 4 and excess == 6:
        return n * LOSS[4]
    if longest == 8:
        others.extend(arcs(6))
    small = arcs(4) if longest > 4 else []
    worst = 0
    for fixed in families([root], others, excess):
        # Pessimistically include every compatible short arc. For excess
        # six with longest length six, the ones outside the root must
        # also intersect pairwise, or three disjoint savings exceed six.
        possible = [a for a in small if all(compatible(a, b, excess) for b in fixed)]
        if excess == 2:
            worst = max(worst, loss(middle(fixed, n)))
        elif longest == 6 and excess == 6:
            inside = [a for a in possible if a[1] & root[1]]
            outside = [a for a in possible if not a[1] & root[1]]
            for extra in families([root], outside, excess):
                worst = max(worst, loss(fixed + inside + middle(extra[1:], n)))
        else:
            worst = max(worst, loss(fixed + possible))
    return worst


def main():
    for length, reduction in LOSS.items():
        if (1000 - reduction) ** 2 * (length // 2 + 1) > 2 * 1000**2:
            raise ArithmeticError("rounding in the wrong direction")
    for excess, first, limit in [(2, 9, 1300), (4, 17, 3300), (6, 21, 5500)]:
        for g in range(first, 22, 2):
            bounds = [check(g, excess, h) for h in range(4, excess + 3, 2)]
            if max(bounds) >= limit:
                raise ArithmeticError((g, excess, bounds, limit))
            print(f"g={g:2}, m=g+{excess}, losses in thousandths {bounds} < {limit}")


if __name__ == "__main__":
    main()
