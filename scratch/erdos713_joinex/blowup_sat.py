"""Test blow-ups S[I_t] of a bipartite deletion-free host S.

If S is bipartite with parts A,B and n_S vertices, S[I_t] has t|A|+t|B|
vertices and t^2 e(S) edges; the normalized coefficient grows by sqrt(t).
A deletion-free blow-up at t >= 3 with coefficient > sqrt(2)/2 would refute
Join-ex outright (finite, not asymptotic, but a strong signal).
"""

import sys, json, time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from jexlib import *


def blowup(adj, n, t, part):
    a, b = part
    n2 = (len(a) + len(b)) * t
    out = [0] * n2
    # class index per original vertex
    cls = {}
    for i, v in enumerate(a):
        cls[v] = i
    for i, v in enumerate(b):
        cls[v] = len(a) + i
    for u, v in edges_of(adj, n):
        cu, cv = cls[u], cls[v]
        for x in range(t):
            for y in range(t):
                add_edge(out, cu * t + x, cv * t + y)
    return out, n2


if __name__ == "__main__":
    t = int(sys.argv[1]) if len(sys.argv) > 1 else 2
    data = json.load(open(HERE / "saturate_bip_1.json"))
    n = data["n"]
    adj = from_edges(n, [tuple(e) for e in data["edges"]])
    N = n // 2
    part = (list(range(N)), list(range(N, n)))
    badj, bn = blowup(adj, n, t, part)
    e = edge_count(badj, bn)
    print(f"S[I_{t}]: n={bn} e={e} coeff={e/bn**1.5:.4f}", flush=True)
    t0 = time.time()
    res = find_deletion(badj, bn)
    if res is None:
        print(f"deletion: NONE ({time.time()-t0:.1f}s)", flush=True)
    elif res[0] == "unknown":
        print(f"deletion: UNKNOWN {res[1]} ({time.time()-t0:.1f}s)", flush=True)
    else:
        print(f"deletion: class {res[0]} pair {res[1]} ({time.time()-t0:.1f}s)",
              flush=True)
