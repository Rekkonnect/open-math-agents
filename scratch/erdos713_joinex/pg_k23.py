"""Projective-plane incidence graph PG(2,q) and 2-sums with a K_{2,3} gadget.

Points are normalized vectors in F_q^3; lines are dual normalized vectors;
incidence is dot product zero.  The graph is C4-free (girth 6), K_{2,3}-free,
and deletion-free.
"""

import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "erdos713_k2join"))
from jlib import *
from probe import contains_any_deletion


def pg_points(q):
    pts = []
    for a in range(q):
        for b in range(q):
            for c in range(q):
                if (a, b, c) == (0, 0, 0):
                    continue
                t = (a, b, c)
                inv = None
                for x in t:
                    if x % q:
                        inv = pow(x, -1, q)
                        break
                t = tuple((y * inv) % q for y in t)
                if t not in pts:
                    pts.append(t)
    return pts


def pg_incidence(q):
    pts = pg_points(q)
    # lines: same normalized vectors, but incidence dot=0; duplicate line labels
    # the point set and line set are both the normalized vectors.
    n = 2 * len(pts)
    adj = [0] * n
    for i, p in enumerate(pts):
        for j, L in enumerate(pts):
            if sum(p[k] * L[k] for k in range(3)) % q == 0:
                add_edge(adj, i, len(pts) + j)
    return adj, n


def two_sum_edge(g1, g2, e1, e2):
    """Identify edge e1 of g1 with edge e2 of g2 (both endpoints)."""
    adj1, n1 = g1
    adj2, n2 = g2
    a, b = e1
    c, d = e2
    remap = {c: a, d: b}
    nxt = n1
    for i in range(n2):
        if i not in remap:
            remap[i] = nxt
            nxt += 1
    n = nxt
    out = [0] * n
    for i in range(n1):
        for j in range(i + 1, n1):
            if (adj1[i] >> j) & 1:
                add_edge(out, i, j)
    for i in range(n2):
        for j in range(i + 1, n2):
            if (adj2[i] >> j) & 1:
                if remap[i] != remap[j]:
                    add_edge(out, remap[i], remap[j])
    return out, n


if __name__ == "__main__":
    q = int(sys.argv[1]) if len(sys.argv) > 1 else 3
    adj, n = pg_incidence(q)
    print(f"PG(2,{q}) incidence: n={n} e={edge_count(adj,n)} coeff={edge_count(adj,n)/n**1.5:.4f}",
          flush=True)
    # first host edge
    e1 = edges_of(adj, n)[0]
    # K_{2,3} gadget as a graph on 5 vertices: witnesses 0,1; points 2,3,4
    g2 = from_edges(5, [(i, 2 + j) for i in range(2) for j in range(3)]), 5
    # identify host edge e1 with gadget edge (0,2)
    g, m = two_sum_edge((adj, n), g2, e1, (0, 2))
    print(f"PG+K23 2-sum: n={m} e={edge_count(g,m)} coeff={edge_count(g,m)/m**1.5:.4f}",
          flush=True)
    idx, pair, _ = contains_any_deletion(g, m)
    print("deletion:", "NONE" if idx is None else idx, pair, flush=True)
