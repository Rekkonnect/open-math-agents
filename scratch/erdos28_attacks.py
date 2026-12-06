"""Attack computations:
(A2) higher-moment scaling E|f(0)|^{2p} for p=2,3 (sixth diverges);
(A4) periodic lift: the corrected second profile diverges (positive density);
(A3) r(n) vs r(2n) correlation for finite interval covers.
"""
import math

import numpy as np

# ---- A2: moment scaling for A = {floor(k^2/2)} ----
K = 1500
A = np.array([k * k // 2 for k in range(K)], dtype=np.int64)


def F_of(w):
    return np.sum(w ** A.astype(float))


print("A2: moment scaling, A = {floor(k^2/2)}")
for t in [3e-3, 1e-3, 3e-4]:
    rho = math.exp(-t)
    th = np.linspace(-math.pi, math.pi, 4096, endpoint=False)
    vals = np.array([F_of(rho * np.exp(1j * q)) for q in th])
    E2 = math.sqrt(2 * t) * np.mean(np.abs(vals) ** 2)
    E4 = (2 * t) * np.mean(np.abs(vals) ** 4)
    E6 = (2 * t) ** 1.5 * np.mean(np.abs(vals) ** 6)
    print(f"  t={t:g}: E2={E2:.5f} E4={E4:.5f} E6={E6:.5f} "
          f"E4/E2^2={E4/E2**2:.5f} E6/E4^1.5={E6/E4**1.5:.5f}")

# ---- A4: periodic lift A = S + 7N ----
print("\nA4: periodic lift S={0,1,2,4} mod 7")
S = np.array([0, 1, 2, 4])
for t in [1e-3, 3e-4, 1e-4]:
    # F(e^{-2t}) = sum_{s in S} e^{-2ts} / (1 - e^{-14t})
    Fp = np.sum(np.exp(-2 * t * S)) / (1 - math.exp(-14 * t))
    E2 = math.sqrt(2 * t) * Fp
    print(f"  t={t:g}: F(e^-2t)={Fp:.6f} E2=(2t)^1/2 F={E2:.6f} "
          f"(grows like t^-1/2)")

# ---- A3: r(n) r(2n) for an interval cover ----
print("\nA3: correlation sum_n r(n) r(2n) for interval covers")
for L, S in [
    (120, [0, 1, 2, 3, 4, 5, 7, 9, 11, 13, 17, 21, 27, 32, 46, 47, 52, 61, 64,
           76, 85, 95, 100, 114, 120]),
    (345, [0, 1, 2, 3, 4, 5, 7, 9, 11, 13, 17, 21, 27, 32, 38, 45, 57, 62,
           77, 78, 92, 99, 100, 115, 124, 141, 154, 163, 167, 180, 193, 206,
           219, 232, 245, 258, 271, 279, 299, 309, 322, 337]),
]:
    r = [0] * (2 * L + 1)
    for a in S:
        for b in S:
            if a + b <= 2 * L:
                r[a + b] += 1
    k2 = len(S) ** 2
    C = sum(r[n] * r[2 * n] for n in range(L + 1))
    print(f"  L={L}: |S|={len(S)} k^2={k2} C={C} C/k^2={C/k2:.4f} "
          f"max r={max(r)} (upper a*k^2 with a=7: {7*k2})")
