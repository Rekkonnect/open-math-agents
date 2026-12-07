"""Audit exact W / coefficient claims on the known families.

Corrections sought:
- K_a join I_M: is W Theta(M^2) as prior logs say, or only Theta(M)?
- exact K_{a,b} formula.
- ring and bridge trade-off.
"""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from c4lib import *


def formula_book(a, b):
    # pair in B is in M iff b>=4; pair in A is in M iff a>=4.
    w = 0
    if b >= 4:
        w += a * b * (b - 1) // 2
    if a >= 4:
        w += b * a * (a - 1) // 2
    return w


def main():
    print("== K_{a,b}: formula vs brute force ==")
    for a, b in [(2, 4), (3, 5), (4, 4), (9, 12), (5, 7), (11, 11)]:
        adj, n = complete_bipartite(a, b)
        s = stats(adj, n)
        f = formula_book(a, b)
        print(f"K_{a},{b}: n={n} e={s['e']} W={s['W']} formula={f} maxc={s['maxc']} "
              f"coeff={s['coeff']:.4f} W/n^2={s['W_over_n2']:.4f}")

    print("\n== K_9 join I_M ==")
    for m in [2, 4, 6, 8, 10, 12, 16, 20, 24, 32, 40]:
        adj, n = join_clique_independent(9, m)
        s = stats(adj, n)
        print(f"M={m:3d} n={n:3d} e={s['e']:4d} W={s['W']:7d} W/M={s['W']/m:8.2f} "
              f"W/n^2={s['W_over_n2']:.4f} maxc={s['maxc']}")
    # fit W = alpha M + beta
    ms = list(range(8, 41, 4))
    ws = []
    for m in ms:
        adj, n = join_clique_independent(9, m)
        ws.append(stats(adj, n)["W"])
    # least squares line
    import numpy as np
    A = np.vstack([ms, np.ones(len(ms))]).T
    coef, res, *_ = np.linalg.lstsq(A, np.array(ws, dtype=float), rcond=None)
    print(f"least squares W = {coef[0]:.4f} M + {coef[1]:.4f}")

    print("\n== K_{9,M} book ==")
    for m in [9, 20, 40, 60, 77, 78, 100, 200, 400]:
        adj, n = complete_bipartite(9, m)
        s = stats(adj, n)
        print(f"M={m:4d} n={n:4d} e={s['e']:5d} coeff={s['coeff']:.4f} "
              f"W={s['W']:9d} W/n^2={s['W_over_n2']:.4f} maxc={s['maxc']}")

    print("\n== ring R_3(M) ==")
    for m in [8, 12, 16, 20, 30, 50]:
        adj, n = ring_books(3, m)
        s = stats(adj, n)
        print(f"M={m:3d} n={n:3d} e={s['e']:5d} coeff={s['coeff']:.4f} "
              f"W={s['W']:8d} W/n^2={s['W_over_n2']:.4f} maxc={s['maxc']}")

    print("\n== K_{11,11} with degree-2 extensions ==")
    base, nb = complete_bipartite(11, 11)
    for t in [0, 1, 2, 5, 10, 20, 50]:
        adj = list(base) + [0] * t
        n = nb + t
        # each new vertex adjacent to vertices 0,1 of part A
        for k in range(t):
            u = nb + k
            add_edge(adj, u, 0)
            add_edge(adj, u, 1)
        s = stats(adj, n)
        print(f"t={t:3d} n={n:3d} e={s['e']:4d} coeff={s['coeff']:.4f} "
              f"W={s['W']:6d} W/n^2={s['W_over_n2']:.4f} maxc={s['maxc']}")


if __name__ == "__main__":
    main()
