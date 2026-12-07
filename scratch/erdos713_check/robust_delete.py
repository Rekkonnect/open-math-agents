"""Robustness-to-deletions check for the saturation claim #1271130(1).

P_9 plus a missing edge, minus one (or a few) original edges, should still
contain F for small deletion sets (the asymptotic claim is o(Q) deletions).
"""

import sys
sys.path.insert(0, r"scratch\erdos713_check")
from pq import build_pq
from satF import solve_subgraph
import random


def build(j=2):
    F, verts, idx, adj, loops = build_pq(j)
    n = len(verts)
    adjS = [a & ~(1 << i) for i, a in enumerate(adj)]
    edges = [(i, k) for i in range(n) for k in range(i + 1, n) if (adjS[i] >> k) & 1]
    return F, verts, adjS, edges


if __name__ == "__main__":
    F, verts, adjS, edges = build(2)
    n = len(verts)
    # missing cross-column edge 0-4
    add = (0, 4)
    rng = random.Random(0)
    for k in range(8):
        deleted = rng.sample(edges, 1)
        nbr = [set(j for j in range(n) if (adjS[i] >> j) & 1) for i in range(n)]
        for u, v in deleted:
            nbr[u].discard(v)
            nbr[v].discard(u)
        u, v = add
        nbr[u].add(v)
        nbr[v].add(u)
        m = solve_subgraph(n, nbr)
        print(f"delete {deleted[0]}, add {add}: F={m is not None}")
