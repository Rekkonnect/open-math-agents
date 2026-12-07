"""Exact W for complete bipartite K_{a,b}: verify the piecewise formula.

W = a*C(b,2) if b>=4  (pairs in the b-side: codegree a, completions b-2)
  + b*C(a,2) if a>=4  (pairs in the a-side: codegree b, completions a-2).

The indicator is because a pair needs at least two completions to lie in M.
"""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from c4lib import *


def formula(a, b):
    w = 0
    if a >= 2 and b >= 4:
        w += a * b * (b - 1) // 2
    if b >= 2 and a >= 4:
        w += b * a * (a - 1) // 2
    return w


def main():
    bad = 0
    for a in range(1, 13):
        for b in range(1, 13):
            adj, n = complete_bipartite(a, b)
            s = stats(adj, n)
            f = formula(a, b)
            if s["W"] != f:
                print(f"MISMATCH K_{a},{b}: brute={s['W']} formula={f}")
                bad += 1
    print(f"checked K_{{a,b}}, 1<=a,b<=12; mismatches={bad}")
    # table of a few
    for a, b in [(2, 4), (3, 5), (3, 6), (4, 4), (4, 5), (9, 12), (10, 10), (11, 11)]:
        adj, n = complete_bipartite(a, b)
        s = stats(adj, n)
        print(f"K_{a},{b}: n={n} e={s['e']} W={s['W']} formula={formula(a,b)} "
              f"W/n^2={s['W_over_n2']:.4f}")


if __name__ == "__main__":
    main()
