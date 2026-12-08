"""Search for a finite deletion-free edge set above sqrt(2)/2 on the Furedi host.

For k added edges, try many random sets with a small SAT conflict budget.  A
set is "possibly safe" if no class finds a deletion within the budget; then a
full (unlimited) check can confirm.  This is a fast filter, not a proof of
safety by itself.
"""

import sys, random, time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "erdos713_k2join"))
from jlib import *
from furedi import furedi
from add_edges import add_random
from jexlib import find_deletion


if __name__ == "__main__":
    q = int(sys.argv[1]) if len(sys.argv) > 1 else 13
    k = int(sys.argv[2]) if len(sys.argv) > 2 else 2
    trials = int(sys.argv[3]) if len(sys.argv) > 3 else 20
    budget = int(sys.argv[4]) if len(sys.argv) > 4 else 5000
    adj0, n, _ = furedi(q, 2)
    print(f"Furedi q={q}: n={n} e={edge_count(adj0,n)} coeff={edge_count(adj0,n)/n**1.5:.4f}",
          flush=True)
    for seed in range(1, trials + 1):
        adj = add_random(adj0, n, k, seed)
        e = edge_count(adj, n)
        t0 = time.time()
        res = find_deletion(adj, n, conf_budget=budget)
        if res is None:
            tag = "SAFE"
        elif res[0] == "unknown":
            tag = f"maybe (unknown {res[1][:2]})"
        else:
            tag = f"fatal class {res[0]} pair {res[1]}"
        print(f"  seed {seed}: e={e} coeff={e/n**1.5:.4f} {tag} "
              f"({time.time()-t0:.1f}s)", flush=True)
