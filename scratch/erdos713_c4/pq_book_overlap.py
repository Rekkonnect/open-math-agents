"""Can a high-W book sit inside the extremal P_Q host without creating F?

Take P_Q, choose a set A of a core vertices and a disjoint set B of M core
vertices, and add all A-B edges (a book K_{a,M} supported on the core).
If the result is F-free with M = Theta(Q^2), then e ~ (sqrt3/2)N^{3/2} and
W ~ (a/2)M^2 = Theta(N^2): a counterexample to W-ext.

This probes the overlap of a book with the dense K_{2,4}-free core.
"""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from c4lib import *


def pq_plus_book(j, a, m, mode="random", seed=1):
    import random
    rng = random.Random(seed)
    F, verts, idx, adj, loops = build_pq(j)
    n = len(adj)
    allv = list(range(n))
    if mode == "same_column":
        # group by first coordinate X: vertices are ordered (X,c)
        cols = {}
        for i, (X, c) in enumerate(verts):
            cols.setdefault(X, []).append(i)
        col = list(cols.values())[rng.randrange(len(cols))]
        if len(col) < a + m:
            return None
        chosen = rng.sample(col, a + m)
        A, B = chosen[:a], chosen[a:a + m]
    elif mode == "first":
        A, B = allv[:a], allv[a:a + m]
    else:
        chosen = rng.sample(allv, a + m)
        A, B = chosen[:a], chosen[a:a + m]
    adj = list(adj)
    for u in A:
        for v in B:
            add_edge(adj, u, v)
    return adj, n, A, B


def run(j, a, m, mode, seed=1):
    out = pq_plus_book(j, a, m, mode, seed)
    if out is None:
        print(f"Q={3**j} a={a} M={m} mode={mode}: skipped (not enough vertices)")
        return
    adj, n, A, B = out
    s = stats(adj, n)
    print(f"Q={3**j} a={a} M={m} mode={mode} seed={seed}: n={n} e={s['e']} "
          f"coeff={s['coeff']:.4f} W={s['W']} W/n^2={s['W_over_n2']:.4f} "
          f"maxc={s['maxc']}", flush=True)
    mapping = has_F_sat(adj, n)
    if mapping is None:
        print("   F: NO", flush=True)
    else:
        print(f"   F: YES verified={verify_F_mapping(adj, n, mapping)}", flush=True)


def main():
    if len(sys.argv) >= 5:
        run(int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), sys.argv[4],
            int(sys.argv[5]) if len(sys.argv) > 5 else 1)
        return
    # Q=9: n=27.  Try books of increasing M.
    for a, m in [(7, 6), (7, 9), (7, 12), (7, 15), (7, 18),
                 (4, 12), (2, 18), (9, 9)]:
        run(2, a, m, "random", 1)


if __name__ == "__main__":
    main()
