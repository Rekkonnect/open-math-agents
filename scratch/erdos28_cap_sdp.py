"""Cap-dependent feasibility test.

The SDP itself does not see the cap.  The cap enters only through the sharp
support bound  k <= (sqrt(a) - sqrt(2))^2.  Adding that as a constraint to the
N=24 SDP shows exactly which even caps are excluded:

  a=5: bound 0.764  -> infeasible (cap 6 excluded, known)
  a=6: bound 1.0718 -> infeasible (cap 7, the lead's new case)
  a=7: bound 1.897  -> feasible
  a=8: bound 2.0    -> feasible (Gaussian point)

This is the numerical form of the statement that the method stops at cap 7.
"""
import math

import cvxpy as cp
import numpy as np

N = 24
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
    A = cp.bmat([[h(i + d, j, j + d, i) for j in range(m)] for i in range(m)])
    if d == 0:
        v = np.array([coeff(i) for i in range(m)])
        A = A - np.outer(v, v)
    cons += [A >> 0]

base = cp.Problem(cp.Minimize(k), cons)
print("unconstrained:", base.solve(solver="CLARABEL"), base.status)

for a in [4, 5, 6, 7, 8, 9, 10]:
    bound = (math.sqrt(a) - math.sqrt(2)) ** 2
    prob = cp.Problem(cp.Minimize(k), cons + [k <= bound])
    try:
        val = prob.solve(solver="SCS")
        print(f"a={a:2d} bound={bound:.6f} status={prob.status:20s} k={val!r}")
    except Exception as exc:
        print(f"a={a:2d} bound={bound:.6f} solver error: {exc}")
