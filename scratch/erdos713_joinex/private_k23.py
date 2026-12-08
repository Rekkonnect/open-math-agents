"""Test whether a private K_{2,3} attached to a dense deletion-free host
creates a deletion.

A private K_{2,3}: two new vertices x,y adjacent exactly to three chosen host
vertices a,b,c.  The host is K_{2,3}-free (Furedi t=2) or the biplane.
"""

import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "erdos713_k2join"))
from jlib import *
from furedi import furedi
from probe import contains_any_deletion
from jexlib import pq_graph
from bq import build_bq


def add_private_k23(adj, n, a, b, c):
    out = list(adj) + [0, 0]
    x, y = n, n + 1
    for p in (a, b, c):
        add_edge(out, x, p)
        add_edge(out, y, p)
    return out, n + 2


if __name__ == "__main__":
    which = sys.argv[1] if len(sys.argv) > 1 else "furedi"
    if which == "furedi":
        q = int(sys.argv[2]) if len(sys.argv) > 2 else 7
        adj0, n0, _ = furedi(q, 2)
    elif which == "biplane":
        v = 11
        D = [1, 3, 4, 5, 9]
        blocks = [[(i + d) % v for d in D] for i in range(v)]
        adj0 = [0] * (2 * v)
        for j, B in enumerate(blocks):
            for p in B:
                add_edge(adj0, p, v + j)
        n0 = 2 * v
    elif which == "bq":
        j = int(sys.argv[2]) if len(sys.argv) > 2 else 2
        adj0, n0 = build_bq(j)
    elif which == "pq":
        j = int(sys.argv[2]) if len(sys.argv) > 2 else 2
        adj0, n0 = pq_graph(j)
    else:
        raise SystemExit("unknown")
    # choose a triple of pairwise non-adjacent vertices with at least one common
    # neighbour structure (any triple; we just need a private K23)
    tris = []
    for a in range(n0):
        for b in range(a + 1, n0):
            if (adj0[a] >> b) & 1:
                continue
            for c in range(b + 1, n0):
                if (adj0[a] >> c) & 1 or (adj0[b] >> c) & 1:
                    continue
                tris.append((a, b, c))
                if len(tris) >= 20:
                    break
            if len(tris) >= 20:
                break
        if len(tris) >= 20:
            break
    print(f"host {which}: n={n0} e={edge_count(adj0,n0)}; testing {len(tris)} triples",
          flush=True)
    for t in tris:
        adj, n = add_private_k23(adj0, n0, *t)
        res = contains_any_deletion(adj, n)
        idx = res[0]
        ds = "NONE" if idx is None else ("UNKNOWN" if idx == "unknown" else str(idx))
        print(f"  triple {t}: n={n} e={edge_count(adj,n)} deletion={ds}", flush=True)
        if idx not in (None, "unknown"):
            break
