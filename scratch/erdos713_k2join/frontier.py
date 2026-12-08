"""Consolidated evidence table for the K_2-join pass.

Prints, for each structured host H:
  n, e, e/n^{3/2}, max codegree, W(join), whether H contains a deletion
  (K_2 v H has F), and the join coefficient.
"""

import sys, time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from jlib import *
from furedi import furedi
from probe import twin, contains_any_deletion
from add_edges import add_random


def W_stats(adj, n):
    W = 0
    M = 0
    S = 0
    maxc = 0
    for u in range(n):
        au = adj[u]
        for v in range(u + 1, n):
            C = au & adj[v]
            c = C.bit_count()
            S += c
            maxc = max(maxc, c)
            if c < 2:
                continue
            ncomp = 0
            for z in range(n):
                if z == u or z == v:
                    continue
                if (adj[z] & C).bit_count() >= 2:
                    ncomp += 1
            if ncomp >= 2:
                M += 1
                W += c
    return dict(W=W, M=M, S=S, maxc=maxc)


def line(label, adj, n, check_join=False):
    e = edge_count(adj, n)
    jadj, jn = join_host(2, adj, n)
    js = W_stats(jadj, jn)
    je = edge_count(jadj, jn)
    print(f"{label}: n={n} e={e} coeffH={e / n ** 1.5:.4f} "
          f"maxcodeg={max(codeg_hist(adj, n))} | join: n={jn} e={je} "
          f"coeffJ={je / jn ** 1.5:.4f} W={js['W']} W/n^2={js['W'] / jn ** 2:.4f}",
          flush=True)
    if check_join:
        t0 = time.time()
        idx, pair, _ = contains_any_deletion(adj, n)
        ds = "NONE" if idx is None else ("UNKNOWN" if idx == "unknown" else str(idx))
        print(f"    deletion={ds}  ({time.time() - t0:.1f}s)", flush=True)
    return jadj, jn


def biplane():
    v = 11
    D = [1, 3, 4, 5, 9]
    blocks = [[(i + d) % v for d in D] for i in range(v)]
    adj = [0] * (2 * v)
    for j, B in enumerate(blocks):
        for p in B:
            add_edge(adj, p, v + j)
    return adj, 2 * v


if __name__ == "__main__":
    print("== deletion classes:", len(deletion_classes()), flush=True)
    adj, n = biplane()
    line("biplane 2-(11,5,2) incidence", adj, n, check_join=True)
    for q in (7, 13, 17):
        adj, n, _ = furedi(q, 2)
        line(f"Furedi K_2,3-free q={q}", adj, n, check_join=(q == 7))
    adj, n, _ = furedi(13, 3)
    line("Furedi K_2,4-free q=13", adj, n, check_join=False)
    adj, n, _ = furedi(7, 2)
    for k in (0, 1, 2):
        a2, n2 = twin(adj, n, list(range(k)))
        line(f"Furedi q=7 twin {k}", a2, n2, check_join=(k <= 1))
    for k in (1, 2):
        a2 = add_random(adj, n, k, 1)
        line(f"Furedi q=7 + {k} random edges", a2, n, check_join=(k <= 1))
