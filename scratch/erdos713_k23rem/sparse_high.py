"""High pair attached to a sparse (3-regular, girth >= 6) bipartite base.

Base: random 3-regular bipartite graph on 2m vertices with no 4-cycles
(girth >= 6), so max codegree 1 and no K_{2,3}.  Add x ~ {a,b,c,d},
y ~ {a,b,c,e} with a,b,c,d,e in one bipartition side.  Then
  {x,y} has common triple {a,b,c}  (high: deg x = deg y = 4),
  every pair has codegree <= 3,
  the base has no K_{2,3}, and all new K_{2,3}s are few.
Question: deletion-free?
"""

import sys
import random
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent.parent / "erdos713_k2join"))
sys.path.insert(0, str(Path(__file__).parent))
from jlib import *
from probe import contains_any_deletion


def random_regular_bipartite(m, d=3, seed=1, tries=20000):
    rng = random.Random(seed)
    for _ in range(tries):
        # configuration model
        left = [i for i in range(m) for _ in range(d)]
        right = [m + j for j in range(m) for _ in range(d)]
        rng.shuffle(right)
        edges = set()
        ok = True
        for u, v in zip(left, right):
            e = (u, v)
            if e in edges:
                ok = False
                break
            edges.add(e)
        if not ok:
            continue
        adj = [0] * (2 * m)
        for u, v in edges:
            add_edge(adj, u, v)
        # no 4-cycles / girth >= 6: check no pair of left vertices shares 2 rights
        good = True
        for i in range(m):
            for j in range(i + 1, m):
                if (adj[i] & adj[j]).bit_count() >= 2:
                    good = False
                    break
            if not good:
                break
        if not good:
            continue
        return adj, 2 * m
    raise RuntimeError("no suitable random graph")


def main():
    m = int(sys.argv[1]) if len(sys.argv) > 1 else 30
    d = 3
    adj0, n0 = random_regular_bipartite(m, d, seed=1)
    print(f"base: n={n0} e={edge_count(adj0,n0)} maxcodeg={max(codeg_hist(adj0,n0))}", flush=True)
    rng = random.Random(3)
    for trial in range(50):
        a, b, c, d, e = rng.sample(range(m), 5)  # left side 0..m-1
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
        print(f"trial {trial}: (a,b,c,d,e)=({a},{b},{c},{d},{e}) n={n} "
              f"e={edge_count(adj,n)} p3={h.get(3,0)} maxc={max(h)}", flush=True)
        t0 = time.time()
        idx, pair, sol = contains_any_deletion(adj, n, conf_budget=300000)
        print(f"   deletion={idx} {pair} ({time.time()-t0:.1f}s)", flush=True)
        return


if __name__ == "__main__":
    main()
