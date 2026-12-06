"""Check the second-moment profile of the sampled generating function.

For f(z) = c (1-z)^{-1/2} F(phi(z)), phi(z) = exp(-t(1+z)/(1-z)),
  E_theta |f(z)|^2 = c^2 |1-z|^{-1} sum_n r(n) |phi(z)|^{2n},
  |phi(z)|^2 = exp(-2t (1-|z|^2)/|1-z|^2).
With c^2 = 2t/μ (normalising E|f(0)|^2 = 1), the Abel asymptotic
sum_n r(n) w^n ~ μ/(1-w) gives
  E|f(z)|^2 ~ |1-z| / (1-|z|^2).
The lead's note claims M/(1-|z|^2)^{1/2}.  Compare both with the exact sum.
"""
import numpy as np

# A = quadratic sequence, r = 1_A * 1_A (ordered)
Nmax = 40000
A = np.array([k * k // 2 for k in range(20000)], dtype=np.int64)
A = A[A < Nmax]
g = np.zeros(Nmax)
g[A] = 1.0
r = np.convolve(g, g)[:Nmax]

t = 1e-3


def M(z):
    z = complex(z)
    abs1mz2 = abs(1 - z) ** 2
    w = np.exp(-2 * t * (1 - abs(z) ** 2) / abs1mz2)
    S = np.sum(r * w ** np.arange(Nmax))
    return abs(1 - z) ** -1 * S


# normalise by M(0)
m0 = M(0.0)
print("M(0) raw =", m0)
for z in [0.3, 0.6, 0.9, 0.3j, 0.6j, 0.9j, -0.3, -0.6, -0.9]:
    z = complex(z)
    val = M(z) / m0
    r2 = abs(z) ** 2
    pred_A = abs(1 - z) / (1 - r2)      # exact Abel asymptotic
    pred_B = (1 - r2) ** -0.5           # lead's claimed profile
    print(f"z={z!s:>6}  M/M0={val:8.4f}  |1-z|/(1-r2)={pred_A:8.4f}  (1-r2)^-1/2={pred_B:8.4f}")
