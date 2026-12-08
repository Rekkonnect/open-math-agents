"""Join-ex probes: does K_t v H0 contain a deletion, for K_{2,3}-free H0?"""

import sys, time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent.parent / "erdos713_k2join"))
from jlib import *
from furedi import furedi
from probe import contains_any_deletion, twin, fan

if __name__ == "__main__":
    which = sys.argv[1] if len(sys.argv) > 1 else "furedi"
    if which == "furedi":
        q = int(sys.argv[2]) if len(sys.argv) > 2 else 7
        tmax = int(sys.argv[3]) if len(sys.argv) > 3 else 6
        adj0, n0, _ = furedi(q, 2)
        print(f"H0 Furedi K23-free q={q}: n={n0} e={edge_count(adj0,n0)}", flush=True)
        for t in range(1, tmax + 1):
            adj, n = join_host(t, adj0, n0)
            e = edge_count(adj, n)
            print(f"K_{t} v H0: n={n} e={e} coeff={e/n**1.5:.4f}", flush=True)
            t0 = time.time()
            idx, pair, sol = contains_any_deletion(adj, n)
            ds = "NONE" if idx is None else ("UNKNOWN" if idx == "unknown" else str(idx))
            print(f"   deletion={ds} ({time.time()-t0:.1f}s)", flush=True)
            if idx not in (None, "unknown"):
                print(f"   pair={pair}", flush=True)
    elif which == "biplane":
        # biplane 2-(11,5,2) incidence graph
        v = 11
        D = [1, 3, 4, 5, 9]
        blocks = [[(i + d) % v for d in D] for i in range(v)]
        adj0 = [0] * (2 * v)
        for j, B in enumerate(blocks):
            for p in B:
                add_edge(adj0, p, v + j)
        n0 = 2 * v
        print(f"H0 biplane: n={n0} e={edge_count(adj0,n0)}", flush=True)
        for t in range(1, 5):
            adj, n = join_host(t, adj0, n0)
            e = edge_count(adj, n)
            print(f"K_{t} v biplane: n={n} e={e} coeff={e/n**1.5:.4f}", flush=True)
            t0 = time.time()
            idx, pair, sol = contains_any_deletion(adj, n)
            ds = "NONE" if idx is None else ("UNKNOWN" if idx == "unknown" else str(idx))
            print(f"   deletion={ds} ({time.time()-t0:.1f}s)", flush=True)
