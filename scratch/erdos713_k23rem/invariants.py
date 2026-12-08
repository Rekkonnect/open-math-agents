"""Structural invariants of max-codegree-3 hosts (corrected).

For a 3-set S of vertices let c(S) be the number of common neighbours.
With max codegree 3, c(S) <= 3.
  * c(S)=2: the two common neighbours form a codegree-3 pair; contributes
    1 K_{2,3} (and one codegree-3 pair).
  * c(S)=3: each pair of the three common neighbours is a codegree-3 pair;
    contributes 3 K_{2,3}s.
So p3 = #codegree-3 pairs = N2 + 3*N3.
The edge multiplicity is the number of codegree-3 pairs whose K_{2,3}
contains a given edge.
"""

import sys
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent.parent / "erdos713_k2join"))
from jlib import *


def trio_counts(adj, n):
    triples = Counter()
    for w in range(n):
        nb = [v for v in range(n) if (adj[w] >> v) & 1]
        for i in range(len(nb)):
            for j in range(i + 1, len(nb)):
                for k in range(j + 1, len(nb)):
                    triples[(nb[i], nb[j], nb[k])] += 1
    return triples


def invariants(adj, n, label=""):
    triples = trio_counts(adj, n)
    N2 = sum(1 for t, c in triples.items() if c == 2)
    N3 = sum(1 for t, c in triples.items() if c == 3)
    p3 = N2 + 3 * N3
    em = Counter()
    for t, c in triples.items():
        if c < 2:
            continue
        common = None
        for p in t:
            common = adj[p] if common is None else (common & adj[p])
        wits = [v for v in range(n) if (common >> v) & 1]
        for a in range(len(wits)):
            for b in range(a + 1, len(wits)):
                for p in t:
                    for w in (wits[a], wits[b]):
                        em[tuple(sorted((p, w)))] += 1
    e = edge_count(adj, n)
    deg = degrees(adj, n)
    print(f"--- {label}: n={n} e={e} coeff={e/n**1.5:.4f} maxcodeg={max(codeg_hist(adj,n))}")
    print(f"    p3={p3} N2={N2} N3={N3} triples>=2={N2+N3} "
          f"max_edge_mult={max(em.values()) if em else 0} "
          f"avg_edge_mult={(sum(em.values())/len(em)) if em else 0:.2f} "
          f"edges_in_copies={len(em)}")
    print(f"    degree max={max(deg)} min={min(deg)} #deg3={sum(1 for d in deg if d==3)}")
    return dict(p3=p3, N2=N2, N3=N3, em=em, e=e)


if __name__ == "__main__":
    import json
    from bq_dirs import bq_dirs
    from triplane import pg32_triplane
    from triplane_search import develop_cyclic
    adj, n = bq_dirs(9, list(range(9)))
    invariants(adj, n, "B_Q Q=9")
    adj, n = bq_dirs(9, [0, 1])
    invariants(adj, n, "B_Q Q=9 D=2")
    adj, n = pg32_triplane()
    invariants(adj, n, "PG(3,2) triplane")
    D = [0, 2, 6, 7, 8, 10]
    adj, n = develop_cyclic(D, 11)
    invariants(adj, n, "(11,6,3) triplane")
    for f, lab in [("scratch/erdos713_joinex/saturate_bq9best_e202.json", "B_Q9 sat e=202"),
                   ("scratch/erdos713_joinex/saturate_bip_1.json", "B_Q9 bip sat e=165")]:
        d = json.load(open(f))
        adj = from_edges(d["n"], [tuple(e) for e in d["edges"]])
        invariants(adj, d["n"], lab)
