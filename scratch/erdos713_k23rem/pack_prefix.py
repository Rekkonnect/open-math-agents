"""Test prefixes of a 3-limited packing in the Furedi q=13 base."""

import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent.parent / "erdos713_k2join"))
sys.path.insert(0, str(Path(__file__).parent))
from jlib import *
from furedi import furedi
from limited_pack import greedy_packing, add_vertex
from probe import contains_any_deletion

adj0, n0, _ = furedi(13, 2)
S = greedy_packing(adj0, n0, trials=300, seed=1)
print("packing", len(S), flush=True)
for m in range(3, len(S) + 1):
    T = S[:m]
    adj, n = add_vertex(adj0, n0, T)
    h = codeg_hist(adj, n)
    e = edge_count(adj, n)
    t0 = time.time()
    idx, pair, sol = contains_any_deletion(adj, n, conf_budget=150000)
    print(f"m={m} n={n} e={e} p3={h.get(3,0)} maxc={max(h)} "
          f"deletion={idx} {pair} {time.time()-t0:.1f}s", flush=True)
