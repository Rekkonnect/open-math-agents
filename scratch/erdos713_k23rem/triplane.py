"""Erdos713.i K23-removal-D3 checker pass: design/triplane probes.

Builds max-codegree-3 hosts from symmetric lambda=3 designs and tests them
for the 29 deletion classes F - {u,v}.

PG(3,2) point-hyperplane incidence graph:
  points  = nonzero vectors of F_2^4 (15)
  blocks  = nonzero covectors (15), incidence x . y = 0
  each block has 7 points, each point on 7 blocks,
  any two points lie on 3 blocks, any two blocks meet in 3 points.
  n = 30, e = 105, max codegree 3, #codegree-3 pairs = 2*C(15,2) = 210.
"""

import sys
import time
from itertools import combinations
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent.parent / "erdos713_k2join"))
from jlib import *


def pg32_triplane():
    vecs = [x for x in range(1, 16)]  # nonzero vectors, vector = bitmask
    # orthogonality in F_2^4: dot(x,y) = parity of bitwise AND
    def dot(x, y):
        return (x & y).bit_count() & 1

    n = 2 * len(vecs)
    adj = [0] * n
    for j, b in enumerate(vecs):
        for i, p in enumerate(vecs):
            if dot(p, b) == 0:
                add_edge(adj, i, 15 + j)
    return adj, n


def codeg3_pairs(adj, n):
    """All pairs with codegree exactly 3, with their common-neighbour triple."""
    out = []
    for u in range(n):
        au = adj[u]
        for v in range(u + 1, n):
            c = au & adj[v]
            if c.bit_count() == 3:
                out.append((u, v, c))
    return out


def main():
    adj, n = pg32_triplane()
    e = edge_count(adj, n)
    deg = degrees(adj, n)
    print(f"PG(3,2) triplane: n={n} e={e} coeff={e/n**1.5:.4f}")
    print(f"degrees: {sorted(set(deg))}, max codegree histogram: {codeg_hist(adj, n)}")
    tri = codeg3_pairs(adj, n)
    print(f"#codegree-3 pairs = {len(tri)}   n^1.5 = {n**1.5:.1f}   ratio = {len(tri)/n**1.5:.3f}")
    print(f"bipartition: {[len(s) for s in bipartition(adj,n)]}", flush=True)
    # exact deletion search
    t0 = time.time()
    from probe import contains_any_deletion
    idx, pair, sol = contains_any_deletion(adj, n, conf_budget=200000)
    dt = time.time() - t0
    if idx is None:
        print(f"deletion: NONE (UNSAT all 29 classes) in {dt:.1f}s")
    elif idx == "unknown":
        print(f"deletion: UNKNOWN budget out on {pair} in {dt:.1f}s")
    else:
        print(f"deletion: PRESENT class {idx} pair {pair} in {dt:.1f}s")
        print(f"verified={verify_F_mapping(adj, n, sol) if sol else None}")


if __name__ == "__main__":
    main()
