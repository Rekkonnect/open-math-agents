"""Numerical check of the corrected Abel/Taylor profiles and the arc constant.

A = {floor(k^2/2)} (A(N) ~ sqrt(2N)), t small.
Checks:
  (1) E|f(z)|^2 / (M/sqrt(1-|z|^2)) -> 1 for several z;
  (2) full fourth / (K/(1-|z|^2)) -> 1;
  (3) <V,H> = mu_t, ||H||=1, ||V||^2 = nu_t;
  (4) arc contribution (2t)||V_arc||^2/(1-rho^2) >= mu_t^2 - o(1).
"""
import math

import numpy as np

K = 4000
A = np.array([k * k // 2 for k in range(K)], dtype=np.int64)
A = np.unique(A)


def F(w):
    return np.sum(w ** A.astype(float))


def check(t, nth=8192):
    rho = math.exp(-t)
    T = -math.log(t)
    D = math.exp(-0.75 * T)
    L = D
    one_minus = 1 - rho ** 2
    th = np.linspace(-math.pi, math.pi, nth, endpoint=False)
    z = rho * np.exp(1j * th)
    Fv = np.array([np.sum(zj ** A.astype(float)) for zj in z])
    mu_t = one_minus * F(rho ** 2) ** 2
    V = math.sqrt(one_minus) * Fv ** 2
    H = math.sqrt(one_minus) / (1 - rho * np.exp(1j * th))
    # trapezoid weights
    w = np.full(nth, 2 * math.pi / nth)
    normH2 = np.sum(np.abs(H) ** 2 * w) / (2 * math.pi)
    inner = np.sum(np.real(V * np.conj(H)) * w) / (2 * math.pi)
    normV2 = np.sum(np.abs(V) ** 2 * w) / (2 * math.pi)
    arc = np.abs(th) <= L
    normVarc2 = np.sum(np.abs(V[arc]) ** 2 * w[arc]) / (2 * math.pi)
    normHoff2 = np.sum(np.abs(H[~arc]) ** 2 * w[~arc]) / (2 * math.pi)
    arc_norm_fourth = (2 * t) / one_minus * normVarc2
    print(f"t={t:g} T={T:.2f} D={D:.5f} L={L:.5f} mu_t={mu_t:.6f}")
    print(f"  ||H||^2={normH2:.6f}  <V,H>={inner:.6f}  ||V||^2={normV2:.6f}")
    print(f"  ||V_arc||^2={normVarc2:.6f}  mu_t^2={mu_t**2:.6f}  "
          f"ratio={normVarc2/mu_t**2:.6f}")
    print(f"  arc fourth (norm)={arc_norm_fourth:.6f}  mu_t^2={mu_t**2:.6f}  "
          f"ratio={arc_norm_fourth/mu_t**2:.6f}")
    print(f"  ||H_off||^2={normHoff2:.6e}  (t/D={t/L:.3e})")

    # second and full fourth profiles at fixed z
    for zval in [0.0, 0.3, 0.6, 0.9, 0.6j, -0.6]:
        zz = complex(zval)
        w = (1 + zz) / (1 - zz)
        rw = w.real
        arg = -2 * t * rw
        F2 = F(math.exp(arg))
        mu_local = (1 - math.exp(-2 * t * rw)) * F2 ** 2
        second = math.sqrt(2 * t) * abs(1 - zz) ** (-1) * F2
        M = math.sqrt(mu_local)
        pred = M / math.sqrt(1 - abs(zz) ** 2)
        # full fourth at z
        # E|F|^4 = sum r(n)^2 e^{-2t rw n}; compute via FFT of A's indicator
        # use the theta average at radius exp(-t rw)
        rh = math.exp(-t * rw)
        th2 = np.linspace(-math.pi, math.pi, 2048, endpoint=False)
        vals = np.array([np.sum((rh * np.exp(1j * q)) ** A.astype(float)) for q in th2])
        EF4 = np.mean(np.abs(vals) ** 4)
        fourth = (2 * t) * abs(1 - zz) ** (-2) * EF4
        Kval = (1 - math.exp(-2 * t * rw)) * EF4  # nu(t Re w)
        pred4 = Kval / (1 - abs(zz) ** 2)
        print(f"  z={zval!s:>5}: 2nd={second:.6f} pred={pred:.6f} ratio={second/pred:.5f} | "
              f"4th={fourth:.6f} pred={pred4:.6f} ratio={fourth/pred4:.5f}")


for t in [3e-3, 1e-3, 3e-4]:
    check(t, 4096)
    print()
