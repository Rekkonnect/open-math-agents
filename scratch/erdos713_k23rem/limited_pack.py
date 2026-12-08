"""3-limited packings in a Furedi K_{2,3}-free base and deletion tests of the
host obtained by adding one vertex adjacent to the packing.

A set S with |S cap N(w)| <= 3 for every vertex w keeps max codegree <=3 when
a new vertex x is joined to all of S: pairs {x,w} have codegree
|S cap N(w)| <= 3, base pairs gain at most x.  (The pair {x,w} for w in S also
satisfies this because w is not its own neighbour.)

This script finds large 3-limited packings by randomized greedy, adds the new
vertex, and SAT-tests deletion-freeness.
"""

import sys
import random
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent.parent / "erdos713_k2join"))
from jlib import *
from furedi import furedi
from probe import contains_any_deletion


def greedy_packing(adj, n, trials=200, seed=1):
    rng = random.Random(seed)
    best = []
    for _ in range(trials):
        order = list(range(n))
        rng.shuffle(order)
        sd = [0] * n  # number of S-neighbours of each vertex
        S = []
        for v in order:
            nb = [u for u in range(n) if (adj[v] >> u) & 1]
            if all(sd[u] < 3 for u in nb):
                S.append(v)
                for u in nb:
                    sd[u] += 1
        if len(S) > len(best):
            best = S
    return best


def add_vertex(adj, n, S):
    out = list(adj) + [0]
    for u in S:
        add_edge(out, n, u)
    return out, n + 1


def check_maxcodeg(adj, n):
    h = codeg_hist(adj, n)
    return max(h), h


def main():
    q = int(sys.argv[1]) if len(sys.argv) > 1 else 13
    trials = int(sys.argv[2]) if len(sys.argv) > 2 else 200
    adj0, n0, _ = furedi(q, 2)
    print(f"base Furedi q={q}: n={n0} e={edge_count(adj0,n0)}", flush=True)
    t0 = time.time()
    S = greedy_packing(adj0, n0, trials=trials, seed=1)
    print(f"greedy 3-limited packing: |S|={len(S)} in {time.time()-t0:.1f}s", flush=True)
    # verify
    sd = [0] * n0
    for v in S:
        for u in range(n0):
            if (adj0[v] >> u) & 1:
                sd[u] += 1
    print(f"max S-degree = {max(sd)}", flush=True)
    adj, n = add_vertex(adj0, n0, S)
    e = edge_count(adj, n)
    h = codeg_hist(adj, n)
    print(f"host: n={n} e={e} coeff={e/n**1.5:.4f} maxcodeg={max(h)}", flush=True)
    print(f"codegree histogram: {h}", flush=True)
    c3 = h.get(3, 0)
    print(f"#codegree-3 pairs = {c3}  n^1.5={n**1.5:.1f}  ratio={c3/n**1.5:.3f}", flush=True)
    t0 = time.time()
    idx, pair, sol = contains_any_deletion(adj, n, conf_budget=300000)
    dt = time.time() - t0
    if idx is None:
        print(f"deletion: NONE (UNSAT all 29) in {dt:.1f}s")
    elif idx == "unknown":
        print(f"deletion: UNKNOWN on {pair} in {dt:.1f}s")
    else:
        print(f"deletion: PRESENT class {idx} pair {pair} in {dt:.1f}s")


if __name__ == "__main__":
    main()
