"""Greedy vertex hitting of deletions in a host.

Repeatedly find a deletion (any of the 29 classes), remove one host vertex of
it, and re-test.  If a small hitting set makes the host deletion-free while e
stays superlinear, the host is a counterexample candidate to K23-removal-D3.

The deletion finder returns a pattern-local mapping (pattern index -> host
vertex).  We remove one of the used host vertices (try each in turn with a
short budget, preferring a high-degree or a low-degree one).
"""

import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent.parent / "erdos713_k2join"))
from jlib import *
from probe import contains_any_deletion, CLASSES
from bq_dirs import bq_dirs


def induce(adj, n, keep):
    keep = sorted(keep)
    pos = {v: i for i, v in enumerate(keep)}
    m = len(keep)
    out = [0] * m
    for i, u in enumerate(keep):
        au = adj[u]
        for v in keep:
            if (au >> v) & 1:
                out[i] |= 1 << pos[v]
    return out, m


def greedy_vertex(adj, n, max_steps=60, budget=100000):
    removed = []
    for step in range(max_steps):
        t0 = time.time()
        idx, pair, sol = contains_any_deletion(adj, n, conf_budget=budget)
        dt = time.time() - t0
        e = edge_count(adj, n)
        print(f"step {step}: n={n} e={e} coeff={e/n**1.5:.4f} deletion={idx} {pair} ({dt:.1f}s)",
              flush=True)
        if idx is None:
            print(f"DELETION-FREE after {len(removed)} vertex removals: {removed}")
            return adj, n, removed
        if idx == "unknown":
            print("budget exhausted")
            return adj, n, removed
        used = sorted(set(sol.values()))
        # remove the highest-degree used vertex (destroys most K_{2,3}s)
        v = max(used, key=lambda u: (adj[u].bit_count(), -u))
        keep = [u for u in range(n) if u != v]
        adj, n = induce(adj, n, keep)
        removed.append(v)
    print("max steps reached without deletion-free")
    return adj, n, removed


def main():
    Q = int(sys.argv[1]) if len(sys.argv) > 1 else 9
    k = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    dirs = list(range(Q - k))
    adj, n = bq_dirs(Q, dirs)
    print(f"start B_Q Q={Q} dirs={len(dirs)}: n={n} e={edge_count(adj,n)}", flush=True)
    greedy_vertex(adj, n)


if __name__ == "__main__":
    main()
