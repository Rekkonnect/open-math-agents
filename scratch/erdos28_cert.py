"""Exact rational dual certificate for the Erdos 28 Taylor-moment SDP.

Primal (NONO6202 #1593001 formulation):
  minimize k over real symmetric PSD B_n (n = 0..2N) with
    sum_{i,j} v_n[i] v_n[j] B_n[i,j] = k          (v_n = 2 except last 1 if n even)
  and, for each lag d = 0..2N, the matrix
    C_d[i,j] = B_{i+j+d}[min(i+d,j), min(j+d,i)] - 1_{d=0} c_i c_j   (c_i = C(2i,i)/4^i)
  is PSD.

Dual certificate: integer matrices P_n, Q_d and integers w_n with
    R_n = w_n v_n v_n^T - P_n P_n^T - sum_d reshuffle(Q_d Q_d^T)  (exact integer residual)
and the weighted trace bound  sum_{n<=2N} s^n tr H_n <= k/(1-s),  s = 24/25.
Then  c^T Q_0 Q_0^T c <= (sum w + er) k  with
    er = max_n ||sym R_n||_inf / s^n / (1-s),
so  k >= c^T Q_0 Q_0^T c / (sum w + er).

This script reproduces the certificate in exact integer/rational arithmetic and
prints the certified rational lower bound on k.  No floating point enters the
final comparison.
"""
import math
import sys
import time
from fractions import Fraction as F

import cvxpy as cp
import numpy as np

N = int(sys.argv[1]) if len(sys.argv) > 1 else 24
SCALE = 10**13
print(f"N={N}", flush=True)
t0 = time.time()

k = cp.Variable()
B = [cp.Variable((n // 2 + 1, n // 2 + 1), symmetric=True) for n in range(2 * N + 1)]
cons = []
for n, A in enumerate(B):
    v = np.full(n // 2 + 1, 2.0)
    if not n % 2:
        v[-1] = 1.0
    cons += [A >> 0, cp.sum(cp.multiply(np.outer(v, v), A)) == k]


def h(i, j, p, q):
    assert i + j == p + q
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
value = prob.solve(solver="CLARABEL", verbose=False)
print(f"status={prob.status} k={value!r} elapsed={time.time()-t0:.1f}s", flush=True)
if prob.status not in ("optimal", "optimal_inaccurate"):
    sys.exit(1)

L = 2 * N + 1
duals = [c.dual_value for c in cons]
# dual of B_n >> 0
Pdual = [np.asarray(duals[2 * n], dtype=float) for n in range(L)]
# dual of the trace equality
wdual = [float(duals[2 * n + 1]) for n in range(L)]
# dual of C_d >> 0
Qdual = [np.asarray(duals[2 * L + d], dtype=float) for d in range(2 * N + 1)]

print("min eig P/n:", min(float(np.linalg.eigvalsh((A + A.T) / 2).min()) for A in Pdual))
print("min eig Q:", min(float(np.linalg.eigvalsh((A + A.T) / 2).min()) for A in Qdual))


def gram_int(a):
    """Integer matrix M with M M^T = SCALE^2 * (a restricted to its positive eigenspace)."""
    e, v = np.linalg.eigh((a + a.T) / 2)
    return np.rint(SCALE * (v * np.sqrt(np.maximum(e, 0.0)))).astype(np.int64)


def mat_int(a):
    return [[int(x) for x in row] for row in a]


def matmul_int(A, B):
    n, m, p = len(A), len(B), len(B[0])
    return [[sum(A[i][k] * B[k][j] for k in range(m)) for j in range(p)] for i in range(n)]


def transpose_int(A):
    return [list(r) for r in zip(*A)]


P = [mat_int(gram_int(A)) for A in Pdual]
w = [int(round(x * SCALE * SCALE)) for x in wdual]
Q = [mat_int(gram_int(A)) for A in Qdual]

# --- B_n dimension consistency checks
for n in range(L):
    assert len(P[n]) == n // 2 + 1, (n, len(P[n]))
for d in range(2 * N + 1):
    m = N - d // 2 + (1 if d % 2 == 0 else 0)
    assert len(Q[d]) == m, (d, len(Q[d]), m)

# --- exact residual R_n (Python integers)
R = []
for n in range(L):
    size = n // 2 + 1
    v = [2] * size
    if n % 2 == 0:
        v[-1] = 1
    PPt = matmul_int(P[n], transpose_int(P[n]))
    R.append([[w[n] * v[i] * v[j] - PPt[i][j] for j in range(size)] for i in range(size)])
for d in range(2 * N + 1):
    QQt = matmul_int(Q[d], transpose_int(Q[d]))
    for i in range(len(Q[d])):
        for j in range(len(Q[d])):
            n = i + j + d
            a = min(i + d, j)
            b = min(j + d, i)
            R[n][a][b] -= QQt[i][j]

# --- exact er bound
s = F(24, 25)


def rowsum_abs_sym(A):
    """max_i sum_j |(A + A^T)_{ij}|  (twice the ||sym A||_inf row sum)."""
    n = len(A)
    return max(sum(abs(A[i][j] + A[j][i]) for j in range(n)) for i in range(n))


er = max(F(rowsum_abs_sym(R[n]), 2) / s**n for n in range(L)) / (1 - s)

# --- exact objective c^T Q_0 Q_0^T c
v = [math.comb(2 * i, i) * 4 ** (N - i) for i in range(N + 1)]
Q0Qt = matmul_int(Q[0], transpose_int(Q[0]))
obj = sum(v[i] * Q0Qt[i][j] * v[j] for i in range(N + 1) for j in range(N + 1))
num = F(obj, 16**N)  # = c^T Q0 Q0^T c  (v = 4^N c exactly, so v^TQQ^Tv = 16^N c^TQQ^Tc)

den = sum(w) + er
print("sum w      =", sum(w))
print("er         =", float(er), "=", er)
print("den        =", den, "=", float(den))
print("numerator  =", float(num), "=", num)
print("ratio      =", float(num / den))
print("ratio exact=", num / den)
print(">= 1.07398 :", num / den >= F(107398, 100000))
print(">= 10739/10000 :", num / den >= F(10739, 10000))

# exact comparison with 8 - 4 sqrt 3:  k > 8-4sqrt3 iff (k-8)^2 < 48 and k < 8.
ratio = num / den
lhs = (ratio - 8) ** 2
print("ratio > 8-4sqrt3 (exact test):", ratio < 8 and lhs < 48)
print("8-4sqrt3 =", 8 - 4 * math.sqrt(3))

# --- sanity: primal trace bound and dual gap
H = [np.asarray(A.value, dtype=float) for A in B]
tr = sum(float(np.trace(H[n])) * (24 / 25) ** n for n in range(L))
print("sum s^n tr H_n =", tr, "  k/(1-s) =", float(value) * 25)
print("trace bound ok:", tr <= float(value) * 25 + 1e-6)

# --- save certificate
np.savez(
    f"erdos28_cert_N{N}.npz",
    w=np.array(w, dtype=object),
    P=np.array([np.array(A, dtype=object) for A in P], dtype=object),
    Q=np.array([np.array(A, dtype=object) for A in Q], dtype=object),
    meta=np.array([N, obj, int(den * 1) if den.denominator == 1 else 0], dtype=object),
    allow_pickle=True,
)
print("saved certificate", flush=True)
