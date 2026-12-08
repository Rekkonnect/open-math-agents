"""Enumerate all copies of the 29 deletion classes in a small host (P_9).

Uses networkx VF2 subgraph isomorphism enumeration (non-induced).  For each
copy, records the set of host edges used, so a hitting-set solver can be built.
"""

import sys, time, json
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from jexlib import *
import networkx as nx


def to_nx(adj, n):
    g = nx.Graph()
    g.add_nodes_from(range(n))
    for u, v in edges_of(adj, n):
        g.add_edge(u, v)
    return g


def pattern_nx(d, m):
    g = nx.Graph()
    g.add_nodes_from(range(m))
    for u, v in edges_of(d, m):
        g.add_edge(u, v)
    return g


def enumerate_host(adj, n, classes_list=None, max_per_class=None):
    H = to_nx(adj, n)
    cs = classes_list if classes_list is not None else classes()
    out = []
    for i, (d, m, pair) in enumerate(cs):
        P = pattern_nx(d, m)
        # VF2 subgraph monomorphism: injective, edge-preserving
        gm = nx.algorithms.isomorphism.GraphMatcher(H, P)
        t0 = time.time()
        cnt = 0
        edgesets = set()
        examples = []
        for mp in gm.subgraph_monomorphisms_iter():
            # mp maps host -> pattern (non-induced subgraph of H is P)
            inv = {p: h for h, p in mp.items()}
            es = frozenset(tuple(sorted((inv[u], inv[v]))) for u, v in P.edges())
            edgesets.add(es)
            cnt += 1
            if len(examples) < 3:
                examples.append(inv)
            if max_per_class and cnt >= max_per_class:
                break
        out.append(dict(cls=i, pair=pair, m=m, count=cnt, distinct_edgesets=len(edgesets),
                        time=time.time() - t0, examples=examples,
                        edgesets=edgesets))
        print(f"class {i} pair {pair}: copies={cnt} distinct_edgesets={len(edgesets)} "
              f"({time.time()-t0:.1f}s)", flush=True)
    return out


if __name__ == "__main__":
    which = sys.argv[1] if len(sys.argv) > 1 else "pq9"
    if which == "pq9":
        adj, n = pq_graph(2)
    elif which.startswith("furedi"):
        _, t, q = which.split("-")
        sys.path.insert(0, str(HERE.parent / "erdos713_k2join"))
        from furedi import furedi
        adj, n, _ = furedi(int(q), int(t))
    else:
        raise SystemExit("unknown host")
    print(f"host {which}: n={n} e={edge_count(adj,n)}", flush=True)
    t0 = time.time()
    res = enumerate_host(adj, n)
    print(f"total time {time.time()-t0:.1f}s", flush=True)
    # save counts and edgesets as json (edgesets as lists)
    data = []
    for r in res:
        data.append(dict(cls=r["cls"], pair=list(r["pair"]), m=r["m"], count=r["count"],
                         distinct_edgesets=r["distinct_edgesets"],
                         edgesets=[sorted(list(es)) for es in r["edgesets"]]))
    out = HERE / f"copies_{which}.json"
    out.write_text(json.dumps(data), encoding="utf-8")
    print(f"saved {out}", flush=True)
