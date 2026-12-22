"""Integer certificate for the integral in ErdosConjecture.tex and SquarePacking.tex.

All fixed-point quantities use the common denominator D. There is no
floating-point arithmetic, including in the rational powers.
"""

P, Q = 41, 21
D = 2**22
N = 4096


def power(x, p, q, *, up):
    """Round D * (x/D)**(p/q) in the indicated direction."""
    target = x**p * D**q
    factor = D**p
    lo, hi = 0, D + 1
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**q * factor <= target:
            lo = mid
        else:
            hi = mid
    return lo + int(up and lo**q * factor != target)


def profile(x):
    """Lower bounds for 1-x**b and its b-th root at x/D."""
    r = D - power(x, P, Q, up=True)
    return r, power(r, Q, P, up=False)


def lower_gain(h, samples, extra=False):
    """Lower bound times N*D for the integrated gain at h/D."""
    a_power, a = profile(h)
    h_power = D - a_power
    total = 0
    for r, root in samples:
        z = a * root
        zb = a_power * r
        linear = (D * zb) // (D * h_power + zb)
        curved = (D * z) // (D * h + z)
        extended = 0
        if extra and zb >= D * h_power:
            w = power((zb - D * h_power) // D, Q, P, up=False)
            extended = D - (D * h + 2 * h + w - 1) // (2 * h + w)
        total += max(linear, curved, extended)
    return a * total // D


def check_failure(p, q, num, extra):
    """Upper sum testing the integral, not the conjecture."""
    h = num * D // 1024

    def upper_profile(x):
        r = D - power(x, p, q, up=False)
        return r, power(r, q, p, up=True)

    def ceil_div(n, d):
        return -(-n // d)

    ah, a = upper_profile(h)
    total = 0
    for j in range(N):
        r, root = upper_profile(j * D // N)
        z, zb = a * root, ah * r
        extended = 0
        if extra and zb >= D * (D - ah):
            w = power(ceil_div(zb, D) - (D - ah), q, p, up=True)
            extended = D - D * h // (2 * h + w)
        total += max(ceil_div(D * zb, D * (D - ah) + zb), ceil_div(D * z, D * h + z), extended)
    excess = N * (D - h) - ceil_div(a * total, D)
    if excess <= 0:
        raise ArithmeticError("upper sum inconclusive")
    print(f"b = {p}/{q}, h = {num}/1024, extra = {extra}: (1-h) - J(h) >= {excess}/{D * N}")


def main():
    if D % N or D % 512:
        raise ValueError("inexact grid")
    samples = [profile(j * D // N) for j in range(1, N + 1)]
    lo, hi = D // 4, 511 * D // 512
    todo = [(lo, hi, lower_gain(hi, samples))]
    count = covered = 0
    gap = D * N
    while todo:
        left, right, gain = todo.pop()
        slack = gain - N * (D - left)
        if slack > 0:
            count += 1
            covered += right - left
            gap = min(gap, slack)
            continue
        # The third bound needs a rational root for each sample.
        # Postpone it until the interval is narrower than 1/256.
        if right - left < D // 256:
            tighter = lower_gain(right, samples, extra=True) - N * (D - left)
            if tighter > 0:
                count += 1
                covered += right - left
                gap = min(gap, tighter)
                continue
        if right - left == 1:
            raise ArithmeticError(f"unproved interval [{left}, {right}] / {D}")
        mid = (left + right) // 2
        todo.append((mid, right, gain))
        todo.append((left, mid, lower_gain(mid, samples)))
    if covered != hi - lo:
        raise ArithmeticError("incomplete interval cover")
    print(f"b = {P}/{Q}, N = {N}, D = {D}")
    print(f"{count} intervals cover [1/4, 511/512], minimum slack {gap}/{D * N}")
    check_failure(41, 21, 708, False)
    check_failure(80, 41, 718, True)


if __name__ == "__main__":
    main()
