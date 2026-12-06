"""Check the Gaussian moment model against the full Taylor-moment hierarchy.

If a_i are i.i.d. complex Gaussian with E|a_i|^2 = c_i = C(2i,i)/4^i, then
  H_n[i,j] = E[a_i a_{n-i} conj(a_j a_{n-j})]
is diagonal:  H_n[i,i] = c_i c_{n-i} (i != n/2),  H_n[n/2,n/2] = 2 c_{n/2}^2.
Then
  v_n^T H_n v_n = 2      for every n,
  C_d = H_{i+j+d}[min(i+d,j),min(j+d,i)]  is diag(c_i c_{i+d}) for d>=1,
  C_0 = diag(c_i^2) after subtracting c_i c_j,
so all PSD constraints hold for every degree d, with k = 2.
The radial trace bound holds with room:  sum_n s^n tr H_n <= 2/(1-s), s=24/25.

Hence the *entire* infinite holomorphic moment hierarchy (all lags d) has a
feasible point with k = 2.  Any lower bound proved from this hierarchy alone is
at most 2, and with the cap variance bound k <= (sqrt a - sqrt 2)^2 this can
exclude only caps with (sqrt a - sqrt 2)^2 <= 2, i.e. a <= 8 (cap 9).
"""
import math
from fractions import Fraction as F

import numpy as np

N = 60
s = F(24, 25)
c = [F(math.comb(2 * i, i), 4**i) for i in range(2 * N + 1)]

# H_n diagonal
H = []
for n in range(2 * N + 1):
    d = []
    for i in range(n // 2 + 1):
        j = n - i
        if i == j:
            d.append(2 * c[i] * c[j])
        else:
            d.append(c[i] * c[j])
    H.append(d)

# check v^T H v = 2
for n in range(2 * N + 1):
    v = [2] * (n // 2 + 1)
    if n % 2 == 0:
        v[-1] = 1
    val = sum(v[i] * v[i] * H[n][i] for i in range(n // 2 + 1))
    assert val == 2, (n, val)
print("v'Hv = 2 for all n <= 2N: OK")

# check C_d >= 0 for all d: for the diagonal model C_d = diag(c_i c_{i+d}) (d>=1),
# C_0 = diag(c_i^2).  Verify the entry formula directly.
maxneg = 0.0
for d in range(2 * N + 1):
    m = N - d // 2 + (1 if d % 2 == 0 else 0)
    M = np.zeros((m, m))
    for i in range(m):
        for j in range(m):
            if d == 0:
                if i == j:
                    M[i, j] = float(H[2 * i][i] - c[i] * c[i])
            else:
                # entry H_{i+j+d}[min(i+d,j), min(j+d,i)]; diagonal model means
                # it is nonzero only when the two indices agree
                p = min(i + d, j)
                q = min(j + d, i)
                M[i, j] = float(H[i + j + d][p]) if p == q else 0.0
    e = np.linalg.eigvalsh(M)
    maxneg = min(maxneg, float(e.min()))
print("min eigenvalue over all C_d:", maxneg, "(>=0 expected)")

# trace bound sum s^n tr H_n <= 2/(1-s)
tr = sum(s**n * sum(H[n]) for n in range(2 * N + 1))
print("sum s^n tr H_n (truncated) =", float(tr), " <= 2/(1-s) =", float(2 / (1 - s)))

# cap arithmetic: largest a with (sqrt a - sqrt 2)^2 <= 2
print("(sqrt 8 - sqrt 2)^2 =", (math.sqrt(8) - math.sqrt(2)) ** 2)
print("(sqrt 9 - sqrt 2)^2 =", (math.sqrt(9) - math.sqrt(2)) ** 2)
