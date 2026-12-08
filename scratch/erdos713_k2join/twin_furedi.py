"""Twin vertices of Furedi's K_{2,3}-free graph, creating codegree-3 books,
and test whether the K_2-join acquires F.  Probes whether the join threshold
is exactly sqrt(2)/2 or higher.
"""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from jlib import *
from furedi import furedi
from probe import twin, contains_any_deletion

if __name__ == "__main__":
    q = int(sys.argv[1]) if len(sys.argv) > 1 else 7
    ks = [int(x) for x in sys.argv[2:]] or [0, 1, 2, 3]
    adj0, n0, _ = furedi(q, 2)
    for k in ks:
        adj, n = twin(adj0, n0, list(range(k)))
        e = edge_count(adj, n)
        idx, pair, _ = contains_any_deletion(adj, n)
        ds = "NONE" if idx is None else ("UNKNOWN" if idx == "unknown" else str(idx))
        print(f"Furedi t=2 q={q} twin {k}: n={n} e={e} coeff={e/n**1.5:.4f} "
              f"deletion={ds}", flush=True)
