"""Delete k random edges from P_9, join K_2, and SAT-check F.

The full P_9 join contains F at coefficient 1.10.  As k grows the coefficient
falls; the largest k with an F-free join estimates the quantitative overlap
threshold.  If an F-free join appears above sqrt(3)/2, it is a finite
exception (and a scaling candidate for a W-ext counterexample).
"""

import random
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from c4lib import *
from join_hosts import join_host


def p9_minus_k(k, seed=1):
    F, verts, idx, adj, loops = build_pq(2)
    n = len(adj)
    adj = list(adj)
    es = edges_of(adj, n)
    rng = random.Random(seed)
    chosen = rng.sample(es, min(k, len(es)))
    for u, v in chosen:
        adj[u] &= ~(1 << v)
        adj[v] &= ~(1 << u)
    return adj, n, chosen


def run(k, seed=1):
    adj, n, chosen = p9_minus_k(k, seed)
    jadj, jn = join_host(2, (adj, n))
    s = stats(jadj, jn)
    print(f"K_2 v (P_9 - {k} edges, seed {seed}): n={jn} e={s['e']} "
          f"coeff={s['coeff']:.4f} W={s['W']} W/n^2={s['W_over_n2']:.4f}",
          flush=True)
    m = has_F_sat(jadj, jn)
    if m is None:
        print("   F: NO", flush=True)
    else:
        print(f"   F: YES verified={verify_F_mapping(jadj, jn, m)}", flush=True)


def main():
    k = int(sys.argv[1]) if len(sys.argv) > 1 else 20
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    run(k, seed)


if __name__ == "__main__":
    main()
