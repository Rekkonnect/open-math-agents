"""MILP (HiGHS via scipy) formulation of the cap-7 interval cover.

Binary x_a (a in S) and y_ab (a<b, a+b<=L), with y = x_a AND x_b, coverage
and at-most-3-off-diagonal constraints.  Feasibility only.

Usage: python erdos28_milp.py L [time_limit]
"""
import sys
import time

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import coo_matrix


def solve(L, time_limit=600):
    t0 = time.time()
    x = list(range(L + 1))
    pairs = []  # (a,b,idx)
    for a in range(L + 1):
        for b in range(a + 1, L + 1):
            if a + b > L:
                break
            pairs.append((a, b, L + 1 + len(pairs)))
    nvar = L + 1 + len(pairs)
    rows, cols, vals = [], [], []
    lb, ub = [], []
    r = 0

    def addrow(entries, lo, hi):
        nonlocal r
        for c, v in entries:
            rows.append(r)
            cols.append(c)
            vals.append(v)
        lb.append(lo)
        ub.append(hi)
        r += 1

    # y <= x_a, y <= x_b, x_a + x_b - y <= 1
    for a, b, idx in pairs:
        addrow([(idx, 1), (x[a], -1)], -np.inf, 0)
        addrow([(idx, 1), (x[b], -1)], -np.inf, 0)
        addrow([(x[a], 1), (x[b], 1), (idx, -1)], -np.inf, 1)

    # group pairs by sum
    bysum = {}
    for a, b, idx in pairs:
        bysum.setdefault(a + b, []).append(idx)

    # coverage
    for n in range(L + 1):
        ent = [(idx, -1) for idx in bysum.get(n, [])]
        if n % 2 == 0:
            ent.append((x[n // 2], -1))
        addrow(ent, -np.inf, -1)

    # cap: at most 3 off-diagonal pairs
    for n, lst in bysum.items():
        addrow([(idx, 1) for idx in lst], -np.inf, 3)

    A = coo_matrix((vals, (rows, cols)), shape=(r, nvar)).tocsr()
    c = np.zeros(nvar)
    integrality = np.ones(nvar)
    bounds = Bounds(np.zeros(nvar), np.ones(nvar))
    bounds.lb[x[0]] = 1
    print(f"L={L}: vars={nvar} rows={r} nnz={A.nnz} build={time.time()-t0:.1f}s", flush=True)
    res = milp(c, integrality=integrality, bounds=bounds,
               constraints=LinearConstraint(A, np.array(lb), np.array(ub)),
               options={"time_limit": time_limit, "disp": False})
    dt = time.time() - t0
    print(f"status={res.status} {res.message} ({dt:.1f}s)", flush=True)
    if res.x is not None:
        S = [a for a in range(L + 1) if res.x[x[a]] > 0.5]
        print("feasible size", len(S), "last", S[-5:], flush=True)
    return res


if __name__ == "__main__":
    L = int(sys.argv[1])
    tl = int(sys.argv[2]) if len(sys.argv) > 2 else 600
    solve(L, tl)
