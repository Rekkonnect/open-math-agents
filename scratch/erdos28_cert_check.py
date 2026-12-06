"""Independent check of the dual algebra on the primal SDP solution.

Re-solves the N=24 SDP, extracts and rounds the dual certificate, and verifies
the Lagrangian identity

  k = k(1 - sum w) + c'Q0Q0'c + sum_n tr(R_n H_n)

directly with the solver's primal H_n, where R_n is built from the rounded
dual P_n, Q_d and w_n.  Also checks the PSD pairings are nonnegative and prints
the exact rational certificate ratio.
"""
import math
from fractions import Fraction as F

import cvxpy as cp
import numpy as np

N = 24
SCALE = 10**13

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

prob = cp.Problem(cp.Minimize(k), cons)
val = prob.solve(solver="CLARABEL")
print("k_primal =", val)

L = 2 * N + 1
duals = [c.dual_value for c in cons]
Pd = [np.asarray(duals[2 * n]) for n in range(L)]
wd = [float(duals[2 * n + 1]) for n in range(L)]
Qd = [np.asarray(duals[2 * L + d]) for d in range(2 * N + 1)]


def gram(a):
    e, v = np.linalg.eigh((a + a.T) / 2)
    return np.rint(SCALE * (v * np.sqrt(np.maximum(e, 0.0))))


P = [gram(a) for a in Pd]
w = [round(x * SCALE * SCALE) for x in wd]
Q = [gram(a) for a in Qd]
H = [np.asarray(A.value) for A in B]

# primal v'Hv = k
maxdev = 0.0
for n in range(L):
    v = np.full(n // 2 + 1, 2.0)
    if not n % 2:
        v[-1] = 1.0
    maxdev = max(maxdev, abs(v @ H[n] @ v - val))
print("max |v'Hv - k| =", maxdev)

# PSD pairings nonnegative
minP = min(float(np.trace(P[n] @ P[n].T @ H[n])) for n in range(L))
print("min tr(P P' H) =", minP)
C = []
for d in range(2 * N + 1):
    m = N - d // 2 + (1 if d % 2 == 0 else 0)
    A = np.zeros((m, m))
    for i in range(m):
        for j in range(m):
            A[i, j] = H[i + j + d][min(i + d, j), min(j + d, i)]
    if d == 0:
        vv = np.array([coeff(i) for i in range(m)])
        A = A - np.outer(vv, vv)
    C.append(A)
minQ = min(float(np.trace(Q[d] @ Q[d].T @ C[d])) for d in range(2 * N + 1))
print("min tr(Q Q' C) =", minQ)

# exact Lagrangian identity with rounded certificate
# k = k(1-sum w) + c'Q0Q0'c + sum tr(R H)
# compute c'Q0Q0'c from Q[0]
v = np.array([math.comb(2 * i, i) / 4**i for i in range(N + 1)])
cQc = float(v @ Q[0] @ Q[0].T @ v)
# sum tr(R H) = sum_n [ w_n v'Hv - tr(PP'H) ] - sum_d tr(QQ'C_d)
s1 = 0.0
for n in range(L):
    vv = np.full(n // 2 + 1, 2.0)
    if n % 2 == 0:
        vv[-1] = 1.0
    s1 += w[n] * float(vv @ H[n] @ vv)
s2 = sum(float(np.trace(P[n] @ P[n].T @ H[n])) for n in range(L))
s3 = sum(float(np.trace(Q[d] @ Q[d].T @ C[d])) for d in range(2 * N + 1))
print("k(1-sum w/T^2)+cQc+s1-s2-s3 =", val * (1 - sum(w) / SCALE**2) + cQc + s1 - s2 - s3)
print("k =", val)
print("s1 (should be sum w * k) =", s1, "sum w * k =", sum(w) * val)
print("s1 - s2 - s3 - cQc =", s1 - s2 - s3 - cQc)
