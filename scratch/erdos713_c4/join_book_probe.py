"""SAT boundary tests for the join-book theorem:

    K_t v K_{a,M} contains F  <=>  a + t >= 10   (M >= 12).

Predicted F-free: a+t = 9.  Predicted F: a+t = 10.
"""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from c4lib import *


def join_book(t, a, m):
    b, nb = complete_bipartite(a, m)
    n = nb + t
    adj = list(b) + [0] * t
    for u in range(nb, n):
        for v in range(nb):
            add_edge(adj, u, v)
    for u in range(nb, n):
        for v in range(u + 1, n):
            add_edge(adj, u, v)
    return adj, n


def run(t, a, m):
    adj, n = join_book(t, a, m)
    s = stats(adj, n)
    print(f"K_{t} v K_{a},{m}: n={n} e={s['e']} coeff={s['coeff']:.4f} "
          f"W={s['W']} W/n^2={s['W_over_n2']:.4f} maxc={s['maxc']}", flush=True)
    mapping = has_F_sat(adj, n)
    if mapping is None:
        print("   F: NO", flush=True)
    else:
        print(f"   F: YES verified={verify_F_mapping(adj, n, mapping)}", flush=True)


def main():
    cases = []
    if len(sys.argv) >= 4:
        cases = [(int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]))]
    else:
        # boundary and one below/above
        cases = [(1, 8, 12), (1, 9, 12),
                 (2, 7, 12), (2, 8, 12),
                 (3, 6, 12), (3, 7, 12),
                 (4, 5, 12), (4, 6, 12)]
    for t, a, m in cases:
        run(t, a, m)


if __name__ == "__main__":
    main()
