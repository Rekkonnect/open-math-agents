"""High gadget on the PG(2,3) incidence graph (4-regular, girth 6, e=O(n)).

Tests whether a high pair with extra neighbours of degree 4 forces a deletion
even when the base is sparse (e=3n).
"""

import sys
import random
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent.parent / "erdos713_k2join"))
sys.path.insert(0, str(Path(__file__).parent))
from jlib import *
from probe import contains_any_deletion


def pg23():
    q = 3
    def norm(v):
        for c in v:
            if c % q:
                inv = pow(c, -1, q)
                return tuple((x * inv) % q for x in v)
        raise ValueError
    pts = sorted({norm([a, b, c]) for a in range(q) for b in range(q) for c in range(q)
                  if (a, b, c) != (0, 0, 0)})
    lines = pts
    n = len(pts) + len(lines)
    adj = [0] * n
    for j, L in enumerate(lines):
        for i, P in enumerate(pts):
            if sum(L[k] * P[k] for k in range(3)) % q == 0:
                add_edge(adj, i, len(pts) + j)
    return adj, n, len(pts)


def main():
    adj0, n0, v = pg23()
    print(f"PG(2,3): n={n0} e={edge_count(adj0,n0)} maxcodeg={max(codeg_hist(adj0,n0))}", flush=True)
    rng = random.Random(5)
    for trial in range(100):
        # points are 0..v-1
        a, b, c, d, e = rng.sample(range(v), 5)
        n = n0 + 2
        adj = list(adj0) + [0, 0]
        x, y = n0, n0 + 1
        for u in (a, b, c, d):
            add_edge(adj, x, u)
        for u in (a, b, c, e):
            add_edge(adj, y, u)
        h = codeg_hist(adj, n)
        if max(h) > 3:
            continue
        print(f"trial {trial}: n={n} e={edge_count(adj,n)} p3={h.get(3,0)} maxc={max(h)}",
              flush=True)
        t0 = time.time()
        idx, pair, sol = contains_any_deletion(adj, n, conf_budget=300000)
        print(f"   deletion={idx} {pair} ({time.time()-t0:.1f}s)", flush=True)
        return


if __name__ == "__main__":
    main()
