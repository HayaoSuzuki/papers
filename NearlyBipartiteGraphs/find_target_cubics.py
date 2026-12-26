"""Search for cubic proofs for the X records of find_cut_covers --targets.

Read one target key per line. Only check_target_cuts.cpp verifies the output.
Changing the optimizer, the starting point or the cut order may change the
certificates. The specified key order and the integer inequalities are fixed.
"""

import sys

import numpy as np
from scipy.optimize import minimize

B = 1 / 25
H = 3197 / 20000
SCALE = 10**8


def cut_pool(n, left, right):
    """Fix the last color and keep cuts with small unweighted cost."""
    masks = np.arange(1 << (n - 1), dtype=np.int32)[:, None]
    uncut = (((masks >> left) ^ (masks >> right)) & 1) == 0
    order = np.argsort(uncut.sum(axis=1))[:6000]
    return order, uncut[order].astype(float)


def search(n, left, right, pool, initial, extra, steps, rank, stages):
    # In slice k we use cut weights u^2, density weight d and a Gram
    # matrix R^T R. Centering d at (B/H) sum u^2 separates the coefficient
    # of the all-ones matrix. A soft constraint on sum u^2 avoids zero.
    chosen = np.tile(np.arange(initial), (n, 1))
    rng = np.random.default_rng(2541)
    start = np.concatenate(
        (
            np.full(n * initial, initial**-0.5),
            np.zeros(n),
            rng.normal(size=n * n * rank) * 0.02,
        )
    )
    for stage in range(stages):
        count = chosen.size
        cuts = pool[chosen]
        solution = None

        def objective(params, separate=False, *, count=count, cuts=cuts):
            nonlocal solution
            u = params[:count].reshape(n, -1)
            theta = params[count : count + n] * 0.065
            vectors = params[count + n :].reshape(n, rank, n) * 2
            weights = u * u
            d = weights.sum(axis=1) * (B / H) + theta
            edges = (weights[:, None, :] @ cuts)[:, 0, :] - d[:, None]
            matrix = vectors.transpose(0, 2, 1) @ vectors + (H * theta)[:, None, None]
            matrix[:, left, right] += edges / 2
            matrix[:, right, left] += edges / 2
            sym = (matrix + matrix.transpose(1, 2, 0) + matrix.transpose(2, 0, 1)) / 3
            if sym.max() < -8e-7 and d.min() >= 0:
                solution = weights, d, vectors
                raise StopIteration

            # Squared positive parts penalize coefficients above -10^-5.
            # The residual is symmetric, so it is also the derivative
            # with respect to the array before cyclic averaging.
            residual = np.maximum(0, sym + 1e-5)
            prices = residual[:, left, right]
            if separate:
                return prices
            imbalance = weights.sum() / n - 1
            loss = ((residual**2).sum() + 0.001 * imbalance**2) / 2
            price_sum = prices.sum(axis=1)
            dw = (cuts @ prices[:, :, None])[:, :, 0] - (B / H * price_sum)[:, None]
            dw += 0.001 * imbalance / n
            dt = H * residual.sum(axis=(1, 2)) - price_sum
            gradient = np.concatenate(
                (
                    (2 * u * dw).ravel(),
                    0.065 * dt,
                    (4 * (vectors @ residual)).ravel(),
                )
            )
            return loss, gradient

        try:
            result = minimize(
                objective,
                start,
                method="L-BFGS-B",
                jac=True,
                options={
                    "maxiter": steps if stage + 1 < stages else 300,
                    "gtol": 1e-15,
                    "ftol": 1e-19,
                    "maxls": 50,
                },
            )
            if stage + 1 == stages:
                break
            # Price cuts separately for each multiplier x_k.
            cost = objective(result.x, separate=True) @ pool.T
        except StopIteration:
            return chosen, *solution
        more = np.argpartition(cost, extra, axis=1)[:, :extra]
        chosen = np.column_stack((chosen, more))
        old = result.x[:count].reshape(n, -1)
        start = np.concatenate(
            (
                np.column_stack((old, np.full((n, extra), 0.045))).ravel(),
                result.x[count:],
            )
        )
    return None


def emit(key):
    n = {153: 18, 171: 19}[len(key)]
    edges = [
        (i, j) for j in range(n) for i in range(j) if key[j * (j - 1) // 2 + i] == "1"
    ]
    left, right = np.array(edges, dtype=np.int32).T
    masks, pool = cut_pool(n, left, right)
    for options in ((52, 8, 92, 3, 5), (64, 12, 122, 5, 8), (120, 18, 170, 6, 10)):
        proof = search(n, left, right, pool, *options)
        if proof is not None:
            break
    else:
        raise RuntimeError(f"no cubic proof found for {key}")
    chosen, weights, d, vectors = proof
    print(key)
    for k in range(n):
        density = round(float(d[k]) * SCALE**2)
        if density:
            print("D", k, density)
        combined = {}
        for mask, w in zip(masks[chosen[k]], weights[k]):
            combined[mask] = combined.get(mask, 0) + round(float(w) * SCALE**2)
        for mask, w in combined.items():
            if w:
                print("C", k, mask, w)
        for v in vectors[k]:
            print("Q", k, *(round(float(a) * SCALE) for a in v))
    print(".", flush=True)


if __name__ == "__main__":
    for line in sys.stdin:
        emit(line.strip())
