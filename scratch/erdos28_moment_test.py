"""Numerical test of the Taylor-moment identity for an explicit generating function.

Take A = {floor(k^2/2)} (so A(N) ~ sqrt(2N)), F(z) = sum_{a in A} z^a,
phi(z) = exp(-t(1+z)/(1-z)), f(z) = (2t)^{1/4}(1-z)^{-1/2} F(phi(z)).
Then a_i = (2t)^{1/4} sum_m g_m e^{i theta m} e^{-t m} p_i(2 t m), with
p_i(x) = [z^i](1-z)^{-1/2} exp(-x z/(1-z))
       = sum_{j=0}^i (-x)^j/j! * Gamma(i+1/2)/(Gamma(j+1/2)(i-j)!).

For the SDP the claim is: H_n[i,j] = E_theta[a_i a_{n-i} conj(a_j a_{n-j})]
satisfies v_n^T H_n v_n = k independent of n.  This script computes the
theta-averaged H_n numerically for small n and several t, and prints the ratio
to n=0.  If the ratio is far from 1, the claimed n-independence is in doubt.
"""
import math

import numpy as np

A = np.array([k * k // 2 for k in range(4000)], dtype=np.int64)
A = A[A < 20000]
g = np.zeros(A.max() + 1)
g[A] = 1.0


def p(i, x):
    """[z^i](1-z)^{-1/2} exp(-x z/(1-z))."""
    s = 0.0
    for j in range(i + 1):
        s += (-x) ** j / math.factorial(j) * math.gamma(i + 0.5) / (
            math.gamma(j + 0.5) * math.factorial(i - j)
        )
    return s


def moment_ratio(t, nmax=6):
    M = int(6.0 / t) + 1
    m = np.arange(M)
    gM = g[:M] if M <= len(g) else np.pad(g, (0, M - len(g)))
    e = np.exp(-t * m)
    u = []
    for i in range(nmax + 1):
        u.append(gM * e * np.array([p(i, 2 * t * mm) for mm in m]))
    c4 = (2 * t) ** 1.0  # ((2t)^{1/4})^4
    vals = []
    for n in range(nmax + 1):
        size = n // 2 + 1
        v = np.full(size, 2.0)
        if n % 2 == 0:
            v[-1] = 1.0
        # convolution vectors w_i = u_i * u_{n-i}
        ws = []
        for i in range(size):
            ws.append(np.convolve(u[i], u[n - i]))
        L = min(len(w) for w in ws)
        total = 0.0
        for M0 in range(L):
            s = sum(v[i] * ws[i][M0] for i in range(size))
            total += s * s
        vals.append(c4 * total)
    return vals


for t in [1e-2, 3e-3, 1e-3, 3e-4]:
    vals = moment_ratio(t)
    print("t=", t)
    print("  v'Hv:", ["%.6e" % x for x in vals])
    print("  ratio to n=0:", ["%.4f" % (x / vals[0]) for x in vals])
