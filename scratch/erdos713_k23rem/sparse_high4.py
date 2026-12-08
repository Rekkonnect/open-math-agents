"""High gadget on a 4-regular bipartite high-girth base (e=O(n)).

Same construction as sparse_high.py but degree 4, to test whether an extra
neighbour of degree >=4 alone (not the density of the base) forces a deletion.
"""

import sys
import random
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent.parent / "erdos713_k2join"))
sys.path.insert(0, str(Path(__file__).parent))
from jlib import *
from probe import contains_any_deletion


def random_regular_bipartite(m, d=4, seed=1, tries=20000):
    rng = random.Random(seed)
    for _ in range(tries):
        left = [i for i in range(m) for _ in range(d)]
        right = [m + j for j in range(m) for _ in range(d)]
        rng.shuffle(right)
        edges = set()
        ok = True
        for u, v in zip(left, right):
            if (u, v) in edges:
                ok = False
                break
            edges.add((u, v))
        if not ok:
            continue
        adj = [0] * (2 * m)
        for u, v in edges:
            add_edge(adj, u, v)
        # girth >= 6: no two left vertices share two right neighbours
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
    m = int(sys.argv[1]) if len(sys.argv) > 1 else 20
    d = 4
    adj0, n0 = random_regular_bipartite(m, d, seed=5)
    print(f"base: n={n0} e={edge_count(adj0,n0)} maxcodeg={max(codeg_hist(adj0,n0))}", flush=True)
    rng = random.Random(11)
    for trial in range(100):
        a, b, c, e1, e2 = rng.sample(range(m), 5)
        n = n0 + 2
        adj = list(adj0) + [0, 0]
        x, y = n0, n0 + 1
        for u in (a, b, c, e1):
            add_edge(adj, x, u)
        for u in (a, b, c, e2):
            add_edge(adj, y, u)
        h = codeg_hist(adj, n)
        if max(h) > 3:
            continue
        print(f"trial {trial}: n={n} e={edge_count(adj,n)} p3={h.get(3,0)} "
              f"maxc={max(h)}", flush=True)
        t0 = time.time()
        idx, pair, sol = contains_any_deletion(adj, n, conf_budget=300000)
        print(f"   deletion={idx} {pair} ({time.time()-t0:.1f}s)", flush=True)
        return


if __name__ == "__main__":
    main()
