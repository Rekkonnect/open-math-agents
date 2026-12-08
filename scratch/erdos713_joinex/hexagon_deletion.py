"""Is the 4-fold Tutte 12-cage / split Cayley hexagon H(2) deletion-free?

The 1-fold Tutte 12-cage is the incidence graph of H(2): 63 points, 63 lines,
each line of size 3, girth 12.  The 4-fold graph replaces each line by 4
identical copies (no edges among copies), keeping the point set.
n = 63 + 4*63 = 315, e = 4*189 = 756, coefficient 0.135.
"""

import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from jexlib import *

sys.path.insert(0, str(HERE.parent / "erdos713_check"))
from classify_tutte12 import tutte12_lcf


def build_4fold():
    adj_sets = tutte12_lcf()
    n0 = len(adj_sets)
    # bipartition
    color = [-1] * n0
    from collections import deque
    for s in range(n0):
        if color[s] != -1:
            continue
        color[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            for v in adj_sets[u]:
                if color[v] == -1:
                    color[v] = color[u] ^ 1
                    q.append(v)
    pts = [i for i in range(n0) if color[i] == 0]
    lines = [i for i in range(n0) if color[i] == 1]
    assert len(pts) == len(lines) == 63
    pidx = {p: i for i, p in enumerate(pts)}
    t = 4
    n = len(pts) + t * len(lines)
    adj = [0] * n
    for j, L in enumerate(lines):
        for c in range(t):
            w = len(pts) + j * t + c
            for p in adj_sets[L]:
                add_edge(adj, pidx[p], w)
    return adj, n


if __name__ == "__main__":
    adj, n = build_4fold()
    print(f"4-fold H(2): n={n} e={edge_count(adj,n)} coeff={edge_count(adj,n)/n**1.5:.5f}",
          flush=True)
    print("codeg hist", codeg_hist(adj, n), flush=True)
    res = find_deletion(adj, n, conf_budget=20000)
    if res is None:
        print("deletion: NONE (or all UNSAT within budget)", flush=True)
    elif res[0] == "unknown":
        print("deletion: UNKNOWN (budget)", res[1], flush=True)
    else:
        print(f"deletion: class {res[0]} pair {res[1]}", flush=True)
