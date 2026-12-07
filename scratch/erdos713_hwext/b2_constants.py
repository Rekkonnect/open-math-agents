"""B2-quant constants and the max(0,gap) convention.

Run: python scratch/erdos713_hwext/b2_constants.py
"""
import math, sys
sys.path.insert(0, r"scratch/erdos713_hwext")
from hwlib import complete_bipartite, stats

S3 = math.sqrt(3) / 2


def ratio(n, e, W):
    gap = S3 - e / n ** 1.5
    if gap <= 0:
        return float("inf"), gap
    return W / (gap ** 2 * n ** 2), gap


print("1. K_{9,M}: exact W=9*C(M,2), coefficient crossing")
for M in [10, 20, 40, 60, 70, 75, 77, 78, 80, 90, 100, 150, 200]:
    adj, n = complete_bipartite(9, M)
    s = stats(adj, n)
    r, gap = ratio(n, s["e"], s["W"])
    print(f"  M={M:3d} n={n:3d} e={s['e']:4d} coeff={s['coeff']:.4f} "
          f"W={s['W']:6d} gap={gap:+.4f} ratio={r:.3f}")
# exact crossing
lo, hi = 1.0, 1000.0
for _ in range(200):
    mid = (lo + hi) / 2
    if 9 * mid / (mid + 9) ** 1.5 > S3:
        lo = mid
    else:
        hi = mid
print(f"  crossing M ~ {lo:.4f}")

print("\n2. Bridge family P_Q -- K_{9,alpha N}: formula")
print("   W/m^2 -> (9/2) alpha^2/(1+alpha)^2, gap -> S3 - S3/(1+alpha)^{3/2}")
for alpha in [1.0, 0.5, 0.2, 0.1, 0.05, 0.01, 0.001]:
    Wn2 = 4.5 * alpha ** 2 / (1 + alpha) ** 2
    gap = S3 - S3 / (1 + alpha) ** 1.5
    r = Wn2 / gap ** 2 if gap > 0 else float("inf")
    print(f"  alpha={alpha:6.3f} W/m^2={Wn2:.4f} gap={gap:.5f} ratio={r:.3f}")

print("\n3. Ring R_3(M): W=27*C(M,2), n=3M+24, e=27M")
for M in [22, 50, 100, 1000]:
    n = 3 * M + 24
    e = 27 * M
    W = 27 * M * (M - 1) // 2
    r, gap = ratio(n, e, W)
    print(f"  M={M:4d} n={n:5d} e={e:6d} coeff={e/n**1.5:.4f} "
          f"W={W:8d} ratio={r:.3f}")

print("\n4. max(0,gap) necessity: K_{9,M} above the crossing")
for M in [60, 70, 77, 78, 80]:
    adj, n = complete_bipartite(9, M)
    s = stats(adj, n)
    gap = S3 - s["coeff"]
    print(f"  M={M} coeff={s['coeff']:.4f} gap={gap:+.4f} "
          f"gap^2*W bound negative? {s['W'] > 0 and gap < 0}")
