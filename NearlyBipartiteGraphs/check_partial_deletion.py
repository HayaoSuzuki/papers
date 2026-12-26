"""Compare whole and partial deletion in the 17-vertex example."""

from fractions import Fraction


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def bipartite(mask, neighbors):
    """Propagate the two colors in each component of the induced graph."""
    sides = [0, 0]
    remaining = mask
    while remaining:
        pending = remaining & -remaining
        color = 0
        while pending:
            sides[color] |= pending
            remaining &= ~pending
            adjacent = 0
            while pending:
                low = pending & -pending
                adjacent |= neighbors[low.bit_length() - 1]
                pending ^= low
            if adjacent & sides[color]:
                return False
            pending = adjacent & remaining
            color ^= 1
    return True


def main():
    weights = (19, 22, 21, 21, 19, 21, 20, 18, 18, 21, 16, 18, 17, 17, 21, 15, 2)
    total = sum(weights)
    edges = [(i, j) for j in range(16) for i in range(j) if i ^ j in (1, 2, 4, 8, 15)]
    edges.extend((i, 16) for i in (0, 9, 14))
    neighbors = [0] * 17
    for i, j in edges:
        neighbors[i] |= 1 << j
        neighbors[j] |= 1 << i
    require(all(not neighbors[i] & neighbors[j] for i, j in edges), "triangle")
    require(total == 306, "total weight")
    require(sum(weights[i] * weights[j] for i, j in edges) == 14568, "edge weight")

    def slack(taken):
        # Fifty times the cost estimate minus the target, in unnormalized units.
        boundary = sum(
            taken[i] * (weights[j] - taken[j]) + taken[j] * (weights[i] - taken[i])
            for i, j in edges
        )
        residual = total - sum(taken)
        return 25 * boundary + 2 * (residual**2 - total**2)

    count = 0
    least = None
    for mask in range(1, 1 << 17):
        if not bipartite(mask, neighbors):
            continue
        count += 1
        value = slack([w if mask >> i & 1 else 0 for i, w in enumerate(weights)])
        if least is None or value < least:
            least = value
    require((count, least) == (42768, 1), "whole-vertex minimum")
    require(bipartite(255 | (1 << 16), neighbors), "partial support")
    for z in (0, 1, Fraction(5, 4), 2):
        value = slack([*weights[:8], *([0] * 8), z])
        require(value == 3 - 5 * z + 2 * z**2, "partial deletion cost")
    print(f"{count} bipartite supports, minimum scaled slack {least}")
    print("Taking 5/4 of weight 2 gives scaled slack -1/8")


if __name__ == "__main__":
    main()
