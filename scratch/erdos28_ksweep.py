import math
import sys
import time

import cvxpy as cp
import numpy as np


def solve(N, solver="CLARABEL", tol=None):
    k = cp.Variable()
    B = [cp.Variable((n // 2 + 1, n // 2 + 1), symmetric=True) for n in range(2 * N + 1)]
    cons = []
    for n, A in enumerate(B):
        v = np.full(n // 2 + 1, 2.0)
        if not n % 2:
            v[-1] = 1.0
        cons += [A >> 0, cp.sum(cp.multiply(np.outer(v, v), A)) == k]

    def h(i, j, p, q):
        return B[i + j][min(i, j), min(p, q)]

    def coeff(i):
        return math.comb(2 * i, i) / 4**i

    for d in range(2 * N + 1):
        m = N - d // 2 + (1 if d % 2 == 0 else 0)
        if m == 0:
            continue
        A = cp.bmat([[h(i + d, j, j + d, i) for j in range(m)] for i in range(m)])
        if d == 0:
            v = np.array([coeff(i) for i in range(m)])
            A = A - np.outer(v, v)
        cons += [A >> 0]
    prob = cp.Problem(cp.Minimize(k), cons)
    t0 = time.time()
    val = prob.solve(solver=solver, verbose=False)
    return val, prob.status, time.time() - t0


if __name__ == "__main__":
    Ns = [int(x) for x in sys.argv[1:]] or [4, 8, 12, 16, 20, 24, 28, 32]
    for N in Ns:
        val, status, dt = solve(N)
        print(f"N={N:3d} status={status:20s} k={val!r} ({dt:.1f}s)", flush=True)
