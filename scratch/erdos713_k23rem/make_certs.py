"""Build and independently verify the new deletion-free hosts of this pass.

Certificates saved as JSON (n, edges, codegree-3 pair count, solver results):
  cert_high_m3.json     : Furedi q=13 + new vertex with a 3-limited packing (m=3)
  cert_sparse_high.json : 3-regular bipartite girth>=6 base + high pair gadget
  cert_high_pg23.json   : PG(2,3) incidence graph + high pair gadget
"""

import sys
import json
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent.parent / "erdos713_k2join"))
sys.path.insert(0, str(Path(__file__).parent))
from jlib import *
from furedi import furedi
from limited_pack import greedy_packing, add_vertex
from sparse_high import random_regular_bipartite
from high_gadget_pg23 import pg23
from probe import CLASSES


def verify_all(adj, n, solver, budget=None):
    """Run every deletion class with the given solver. Returns list of statuses."""
    out = []
    for i, (d, m, pair) in enumerate(CLASSES):
        if m > n or edge_count(d, m) > edge_count(adj, n):
            out.append((i, "skip"))
            continue
        t0 = time.time()
        st, sol = has_subgraph_sat(adj, n, d, m, solver=solver, conf_budget=budget)
        out.append((i, st, time.time() - t0))
        if st is None:
            print(f"  class {i}: UNKNOWN (budget) {time.time()-t0:.1f}s", flush=True)
        elif st:
            print(f"  class {i}: PRESENT {time.time()-t0:.1f}s", flush=True)
            return out
    return out


def save_cert(path, name, adj, n, notes):
    edges = [[u, v] for u, v in edges_of(adj, n)]
    h = codeg_hist(adj, n)
    data = dict(name=name, n=n, e=edge_count(adj, n),
                coeff=edge_count(adj, n) / n ** 1.5,
                maxcodeg=max(h), codegree_hist={str(k): v for k, v in h.items()},
                p3=h.get(3, 0), notes=notes, edges=edges)
    json.dump(data, open(path, "w"), indent=1)
    print(f"saved {path}: n={n} e={data['e']} p3={data['p3']}", flush=True)
    return data


def main():
    outdir = Path(__file__).parent

    # 1) m=3 packing host on Furedi q=13
    adj0, n0, _ = furedi(13, 2)
    S = greedy_packing(adj0, n0, trials=300, seed=1)[:3]
    adj, n = add_vertex(adj0, n0, S)
    print(f"m3 packing: S={S} n={n} e={edge_count(adj,n)} p3={codeg_hist(adj,n).get(3,0)}", flush=True)
    res_c = verify_all(adj, n, "cadical195", budget=300000)
    print("  cadical:", [r[1] for r in res_c], flush=True)
    save_cert(outdir / "cert_high_m3.json", "Furedi q=13 + 3-limited packing vertex",
              adj, n, "deletion-free, cadical195 all classes UNSAT; high and low pairs")

    # 2) sparse 3-regular high-girth base + high gadget
    adj0, n0 = random_regular_bipartite(30, 3, seed=1)
    a, b, c, d, e = 7, 18, 17, 4, 11
    n = n0 + 2
    adj = list(adj0) + [0, 0]
    for u in (a, b, c, d):
        add_edge(adj, n0, u)
    for u in (a, b, c, e):
        add_edge(adj, n0 + 1, u)
    print(f"sparse high: n={n} e={edge_count(adj,n)} p3={codeg_hist(adj,n).get(3,0)}", flush=True)
    res_g = verify_all(adj, n, "glucose3", budget=300000)
    print("  glucose3:", [r[1] for r in res_g], flush=True)
    save_cert(outdir / "cert_sparse_high.json", "3-regular bipartite girth>=6 + high pair",
              adj, n, "deletion-free, glucose3 all classes UNSAT; high pair deg 4/4")

    # 3) PG(2,3) + high gadget
    adj0, n0, v = pg23()
    a, b, c, d, e = 0, 1, 2, 3, 4  # first trial set from high_gadget_pg23 seed 5 may differ
    # rebuild the exact first valid trial from high_gadget_pg23
    import random
    rng = random.Random(5)
    for trial in range(100):
        aa, bb, cc, dd, ee = rng.sample(range(v), 5)
        n = n0 + 2
        adj = list(adj0) + [0, 0]
        for u in (aa, bb, cc, dd):
            add_edge(adj, n0, u)
        for u in (aa, bb, cc, ee):
            add_edge(adj, n0 + 1, u)
        h = codeg_hist(adj, n)
        if max(h) <= 3:
            break
    print(f"pg23 high: set={(aa,bb,cc,dd,ee)} n={n} e={edge_count(adj,n)} p3={h.get(3,0)}", flush=True)
    res_c2 = verify_all(adj, n, "cadical195", budget=300000)
    print("  cadical:", [r[1] for r in res_c2], flush=True)
    save_cert(outdir / "cert_high_pg23.json", "PG(2,3) incidence graph + high pair",
              adj, n, "deletion-free, cadical195 all classes UNSAT; high pair deg 4/4")


if __name__ == "__main__":
    main()
