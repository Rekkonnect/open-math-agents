"""Join probes with non-book hosts: K_t v PG(2,3), K_t v (line book), etc.

If K_2 v H is F-free for a dense H, then the join route is a W-ext
counterexample candidate (W=Theta(M^2), e ~ e_H).  P_9 already fails
(K_2 v P_9 contains F).  This tests the PG incidence host and some controls.
"""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from c4lib import *


def join_host(t, g):
    adj, n = g
    N = n + t
    out = list(adj) + [0] * t
    for u in range(n, N):
        for v in range(n):
            add_edge(out, u, v)
    for u in range(n, N):
        for v in range(u + 1, N):
            add_edge(out, u, v)
    return out, N


def run(label, t, g):
    adj, n = join_host(t, g)
    s = stats(adj, n)
    print(f"{label}: n={n} e={s['e']} coeff={s['coeff']:.4f} W={s['W']} "
          f"W/n^2={s['W_over_n2']:.4f} maxc={s['maxc']}", flush=True)
    m = has_F_sat(adj, n)
    if m is None:
        print("   F: NO", flush=True)
    else:
        print(f"   F: YES verified={verify_F_mapping(adj, n, m)}", flush=True)


def main():
    which = sys.argv[1] if len(sys.argv) > 1 else "all"
    if which in ("all", "pg"):
        adj, n, _, _ = pg_incidence(3)
        run("K_2 v PG(2,3)", 2, (adj, n))
    if which in ("all", "pg1"):
        adj, n, _, _ = pg_incidence(3)
        run("K_1 v PG(2,3)", 1, (adj, n))
    if which in ("all", "k24"):
        run("K_2 v K_{2,20}", 2, complete_bipartite(2, 20))
    if which in ("all", "k33"):
        run("K_2 v K_{3,12}", 2, complete_bipartite(3, 12))


if __name__ == "__main__":
    main()
