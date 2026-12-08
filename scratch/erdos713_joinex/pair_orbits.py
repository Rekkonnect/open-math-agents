"""Exhaustive 2-edge saturation check for the Furedi K_{2,3}-free graph.

Uses the actual automorphism group (networkx GraphMatcher; q=7 has 16
automorphisms), enumerates the orbits of unordered pairs of missing edges,
and checks one representative per orbit.  A fatal result is a certificate
that adding those two edges creates a deletion; if all orbits are fatal, every
two-edge addition is fatal.
"""

import sys, time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "erdos713_k2join"))
from jlib import *
from furedi import furedi
from jexlib import find_deletion
import networkx as nx


def automorphisms(adj, n):
    G = nx.Graph()
    G.add_nodes_from(range(n))
    G.add_edges_from(edges_of(adj, n))
    gm = nx.algorithms.isomorphism.GraphMatcher(G, G)
    return [dict(mp) for mp in gm.isomorphisms_iter()]


def pair_key(e1, e2):
    if e1 > e2:
        e1, e2 = e2, e1
    return (e1, e2)


def main(q=7, budget=3000, limit=None):
    adj, n, _ = furedi(q, 2)
    missing = [(u, v) for u in range(n) for v in range(u + 1, n)
               if not ((adj[u] >> v) & 1)]
    print(f"q={q} n={n} e={edge_count(adj,n)} missing={len(missing)}", flush=True)
    t0 = time.time()
    autos = automorphisms(adj, n)
    print(f"automorphisms: {len(autos)} ({time.time()-t0:.2f}s)", flush=True)
    pairs = [(a, b) for i, a in enumerate(missing) for b in missing[i + 1:]]
    idx = {pair_key(a, b): k for k, (a, b) in enumerate(pairs)}
    parent = list(range(len(pairs)))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    def union(x, y):
        x, y = find(x), find(y)
        if x != y:
            parent[y] = x

    t0 = time.time()
    for gi, perm in enumerate(autos):
        for k, (e1, e2) in enumerate(pairs):
            f1 = tuple(sorted((perm[e1[0]], perm[e1[1]])))
            f2 = tuple(sorted((perm[e2[0]], perm[e2[1]])))
            j = idx[pair_key(f1, f2)]
            union(k, j)
    roots = {}
    for k in range(len(pairs)):
        roots.setdefault(find(k), []).append(k)
    reps = [v[0] for v in roots.values()]
    print(f"orbits: {len(reps)} (from {len(pairs)} pairs) ({time.time()-t0:.1f}s)",
          flush=True)
    if limit:
        reps = reps[:limit]
    fatal = 0
    maybe = []
    t1 = time.time()
    for j, k in enumerate(reps):
        e1, e2 = pairs[k]
        a = list(adj)
        add_edge(a, *e1)
        add_edge(a, *e2)
        res = find_deletion(a, n, conf_budget=budget)
        if res is None:
            maybe.append((e1, e2, "SAFE"))
        elif res[0] == "unknown":
            maybe.append((e1, e2, "UNKNOWN"))
        else:
            fatal += 1
        if (j + 1) % 200 == 0:
            print(f"  checked {j+1}/{len(reps)} fatal={fatal} maybe={len(maybe)} "
                  f"({time.time()-t1:.1f}s)", flush=True)
    print(f"RESULT q={q} checked={len(reps)} fatal={fatal} maybe={len(maybe)}",
          flush=True)
    for x in maybe[:20]:
        print("  not fatal:", x, flush=True)


if __name__ == "__main__":
    q = int(sys.argv[1]) if len(sys.argv) > 1 else 7
    budget = int(sys.argv[2]) if len(sys.argv) > 2 else 3000
    limit = int(sys.argv[3]) if len(sys.argv) > 3 else None
    main(q, budget, limit)
