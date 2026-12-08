"""Independent verification of the Join-ex checker certificates.

* B_Q Q=9 greedy subgraph: 2-connected bipartite deletion-free, n=54, e=151.
* Furedi q=13 + 2 random edges: deletion mapping verified edge by edge.
* Furedi q=13 + private K_{2,3}: SAT UNSAT (deletion-free) on two solvers.
"""

import sys, json, time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "erdos713_k2join"))
from jlib import *
from furedi import furedi
from jexlib import find_deletion, mapped_edges, classes, pq_graph
from bq import build_bq
from add_edges import add_random
from private_k23 import add_private_k23


def rebuild_bq_best():
    adj, n = build_bq(2)
    data = json.load(open(HERE / "hitset_bq2_random_3.json"))
    cur = list(adj)
    for u, v in data["deaths"]:
        cur[u] &= ~(1 << v)
        cur[v] &= ~(1 << u)
    return cur, n, data


if __name__ == "__main__":
    # 1. B_Q Q=9 best: deletion-free on two solvers
    cur, n, data = rebuild_bq_best()
    e = edge_count(cur, n)
    print(f"[B_Q Q=9] n={n} e={e} coeff={e/n**1.5:.4f} deleted={len(data['deaths'])}",
          flush=True)
    for solver in ("cadical195", "glucose3"):
        t0 = time.time()
        res = find_deletion(cur, n, solver=solver)
        print(f"  deletion-free ({solver}): {res is None} ({time.time()-t0:.1f}s)",
              flush=True)

    # 2. Furedi q=13 + 2 random edges: verify the deletion mapping
    adj, n2, _ = furedi(13, 2)
    adj = add_random(adj, n2, 2, 1)
    print(f"[Furedi q=13 +2] n={n2} e={edge_count(adj,n2)} "
          f"coeff={edge_count(adj,n2)/n2**1.5:.4f}", flush=True)
    res = find_deletion(adj, n2)
    idx, pair, sol = res
    d, m, p = classes()[idx]
    ok = all(((adj[sol[u]] >> sol[v]) & 1) for u, v in edges_of(d, m))
    inj = len(set(sol.values())) == m
    print(f"  deletion class {idx} pair {pair}: injective={inj} edges_ok={ok}", flush=True)

    # 2b. B_Q Q=9 unrestricted saturation e=202 and bipartite saturation e=165
    for fn, label in (("saturate_bq9best_e202.json", "e202"),
                      ("saturate_bip_1.json", "bip165")):
        data = json.load(open(HERE / fn))
        nn = data["n"]
        aa = from_edges(nn, [tuple(e) for e in data["edges"]])
        print(f"[{label}] n={nn} e={edge_count(aa,nn)} "
              f"coeff={edge_count(aa,nn)/nn**1.5:.4f}", flush=True)
        for solver in ("cadical195", "glucose3"):
            t0 = time.time()
            rr = find_deletion(aa, nn, solver=solver)
            print(f"  deletion-free ({solver}): {rr is None} ({time.time()-t0:.1f}s)",
                  flush=True)

    # 3. Furedi q=13 + private K_{2,3}: deletion-free
    adj0, n0, _ = furedi(13, 2)
    # use the same first triple as private_k23.py (0,1,2)
    adjp, np_ = add_private_k23(adj0, n0, 0, 1, 2)
    print(f"[Furedi q=13 + private K23] n={np_} e={edge_count(adjp,np_)} "
          f"coeff={edge_count(adjp,np_)/np_**1.5:.4f}", flush=True)
    for solver in ("cadical195", "glucose3"):
        t0 = time.time()
        res = find_deletion(adjp, np_, solver=solver)
        print(f"  deletion-free ({solver}): {res is None} ({time.time()-t0:.1f}s)",
              flush=True)
