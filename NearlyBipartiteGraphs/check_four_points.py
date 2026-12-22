"""Integer certificate for the four-point estimate in ErdosConjecture.tex.

All variables representing reals use the common denominator D. The program
checks a cover in h, with a right-endpoint lower bound on the boundary
speed in each x cell. No floating point or numerical optimization is used.
"""

D = 2**18
P, Q = 13, 7


def tables():
    """up[i] = ceil(D*(i/D)^b), root[i] = floor(D*(i/D)^(1/b))."""
    scale = D ** (P - Q)
    up, root = [], []
    j = k = 0
    for i in range(D + 1):
        target = i**P
        while j**Q * scale < target:
            j += 1
        up.append(j)
    for i in range(D + 1):
        while k < D and up[k + 1] <= i:
            k += 1
        root.append(k)
    # Check both directed roundings independently of the table construction.
    for i in range(D + 1):
        if not (up[i]-1)**7 * D**6 < i**13 <= up[i]**7 * D**6:
            raise ArithmeticError("invalid upper power")
        if not root[i]**13 <= i**7 * D**6 < (root[i]+1)**13:
            raise ArithmeticError("invalid lower root")
    return up, root


def speed(lo, h, y, up, root, pieces):
    """Lower bound for v at every root capacity in [lo,h] and cost > y."""
    a = up[h]
    if y <= a:
        return lo
    rem = y - a
    base = max(lo, y*h // a, h + root[rem])
    if rem >= a:
        base = max(base, 2*h + root[rem-a])
    if base <= D or not pieces:
        return base

    # If v <= w then the smaller pair of top two sums is at most h+c.
    # Split the larger sum into equal bins from h+c to 2h. In each bin
    # the smaller sum has a complementary cap. Both caps round upwards.
    lower, upper = base, 4*h - D
    while upper - lower > D // 4096:
        w = (lower + upper) // 2
        c = (w + D + 1) // 2 - h
        if c < 0 or c > h:
            raise ArithmeticError("invalid cap")
        gap = h-c
        small = base
        for i in range(pieces):
            left = c - (i*gap // pieces)
            right = h - ((pieces-i-1)*gap // pieces)
            if left >= 0 and up[left] <= rem:
                small = max(small, h+left+root[rem-up[left]])
            large = base
            if up[right] <= rem:
                large = max(large, h+right+root[rem-up[right]])
            if small + large <= 2*w:
                break
        else:
            # Each bin contradicts v <= w. Also covers the case
            # where both top two sums are at most h+c (first bin).
            lower = w
            continue
        upper = w
    return lower


def slack(lo, h, n, up, root, pieces):
    """An upper sum for 1/v, each term rounded up to denominator D."""
    if D % n:
        raise ValueError("inexact endpoint grid")
    total = 0
    for x in range(D // n, D + 1, D // n):
        v = speed(lo, h, D-up[x], up, root, pieces)
        total += (D*D+v-1) // v
    return D*n-total


def main():
    if D % 16384:
        raise ValueError("inexact certificate grid")
    up, root = tables()
    start, end = D // 4, D * 511 // 512
    todo = [(start, end)]
    count = covered = 0
    smallest = D*16384
    while todo:
        lo, h = todo.pop()
        width = h-lo
        for n, pieces in ((256, 0), (512, 1), (2048, 4), (8192, 4), (16384, 4)):
            if pieces and width > D//32:
                break
            if n >= 2048 and width > D//256:
                break
            if n >= 8192 and width > D//2048:
                break
            if n >= 16384 and width > D//8192:
                break
            gap = slack(lo, h, n, up, root, pieces)
            if gap > 0:
                smallest = min(smallest, gap * (16384 // n))
                count += 1
                covered += width
                break
        if gap > 0:
            continue
        if width == 1:
            raise ArithmeticError(f"unproved [{lo}, {h}]/{D}, slack {gap}/{D*n}")
        mid = (lo+h)//2
        todo.extend([(lo, mid), (mid, h)])
    if covered != end-start:
        raise ArithmeticError("incomplete cover")
    print(f"b = {P}/{Q}, D = {D}")
    print(f"{count} intervals cover [1/4, 511/512], minimum slack {smallest}/{D*16384}")


if __name__ == "__main__":
    main()
