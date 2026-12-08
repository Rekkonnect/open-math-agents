"""Test random star pairs (two missing edges sharing a vertex) on the Furedi
K_{2,3}-free host.  The safe pairs of the exhaustive q=7 check all have this
shape; at q=13 the sampled star pairs are all fatal (class 1).
"""

import sys, random, time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "erdos713_k2join"))
from jlib import *
from furedi import furedi
from jexlib import find_deletion

if __name__ == "__main__":
    q = int(sys.argv[1]) if len(sys.argv) > 1 else 13
    trials = int(sys.argv[2]) if len(sys.argv) > 2 else 30
    budget = int(sys.argv[3]) if len(sys.argv) > 3 else 3000
    adj0, n, _ = furedi(q, 2)
    rng = random.Random(3)
    by_v = [[] for _ in range(n)]
    for u in range(n):
        for v in range(u + 1, n):
            if not ((adj0[u] >> v) & 1):
                by_v[u].append((u, v))
                by_v[v].append((u, v))
    safe = 0
    for trial in range(trials):
        v = rng.randrange(n)
        if len(by_v[v]) < 2:
            continue
        e1, e2 = rng.sample(by_v[v], 2)
        adj = list(adj0)
        add_edge(adj, *e1)
        add_edge(adj, *e2)
        t0 = time.time()
        res = find_deletion(adj, n, conf_budget=budget)
        tag = "SAFE" if res is None else ("UNKNOWN" if res[0] == "unknown" else f"fatal {res[0]}")
        print(f"{v}: {e1} {e2} e={edge_count(adj,n)} {tag} ({time.time()-t0:.1f}s)",
              flush=True)
        if res is None:
            safe += 1
    print(f"safe star pairs: {safe}/{trials}")
