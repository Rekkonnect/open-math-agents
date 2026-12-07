"""Quantitative join threshold probes around P_9.

K_2 v P_9 contains F (coeff 1.10); K_2 v PG(2,3) is F-free (coeff 0.709).
Delete edges/vertices from P_9 to lower its coefficient and find where the
join becomes F-free.  If the threshold is below sqrt(3)/2, this supports the
quantitative overlap lemma; if an F-free join above sqrt(3)/2 is found, W-ext
is refuted.
"""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from c4lib import *
from join_hosts import join_host


def p9_minus(edges=(), vertices=()):
    F, verts, idx, adj, loops = build_pq(2)
    n = len(adj)
    adj = list(adj)
    for u in vertices:
        # remove vertex by clearing its row; keep n (isolated vertex) to preserve labels
        for v in range(n):
            if (adj[v] >> u) & 1:
                adj[v] &= ~(1 << u)
        adj[u] = 0
    for u, v in edges:
        if (adj[u] >> v) & 1:
            adj[u] &= ~(1 << v)
            adj[v] &= ~(1 << u)
    return adj, n


def run(label, t, g):
    adj, n = join_host(t, g)
    s = stats(adj, n)
    print(f"{label}: n={n} e={s['e']} coeff={s['coeff']:.4f} W={s['W']} "
          f"W/n^2={s['W_over_n2']:.4f}", flush=True)
    m = has_F_sat(adj, n)
    if m is None:
        print("   F: NO", flush=True)
    else:
        print(f"   F: YES verified={verify_F_mapping(adj, n, m)}", flush=True)


def main():
    which = sys.argv[1] if len(sys.argv) > 1 else "all"
    if which in ("all", "e1"):
        run("K_2 v (P_9 - edge 0-4)", 2, p9_minus(edges=[(0, 4)]))
    if which in ("all", "e2"):
        run("K_2 v (P_9 - edges 0-4,0-7)", 2, p9_minus(edges=[(0, 4), (0, 7)]))
    if which in ("all", "v1"):
        run("K_2 v (P_9 - vertex 0)", 2, p9_minus(vertices=[0]))
    if which in ("all", "pg5"):
        adj, n, _, _ = pg_incidence(5)
        run("K_2 v PG(2,5)", 2, (adj, n))


if __name__ == "__main__":
    main()
