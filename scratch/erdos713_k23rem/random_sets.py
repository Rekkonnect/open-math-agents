"""Random 3-sets and 4-sets in the Furedi q=13 base, with one new vertex.

A 4-set S is admissible if no base vertex is adjacent to all four (so the pair
{x,w} has codegree <=3).  A 3-set is always admissible.  Test deletion-freeness.
"""

import sys
import random
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent.parent / "erdos713_k2join"))
sys.path.insert(0, str(Path(__file__).parent))
from jlib import *
from furedi import furedi
from probe import contains_any_deletion


def admissible(adj0, n0, S):
    common = None
    for p in S:
        common = adj0[p] if common is None else (common & adj0[p])
    # common = vertices adjacent to all of S; need codegree of {x,w} <=3 for
    # every w, i.e. |S cap N(w)| <= 3.  For |S|<=3 automatic; for |S|=4 need
    # no w adjacent to all 4, i.e. common (as a set of w) empty.
    if len(S) <= 3:
        return True
    return common.bit_count() == 0


def main():
    q = int(sys.argv[1]) if len(sys.argv) > 1 else 13
    trials = int(sys.argv[2]) if len(sys.argv) > 2 else 20
    adj0, n0, _ = furedi(q, 2)
    print(f"base q={q}: n={n0}", flush=True)
    rng = random.Random(123)
    for size in (3, 4):
        stats = []
        for t in range(trials):
            while True:
                S = rng.sample(range(n0), size)
                if admissible(adj0, n0, S):
                    break
            n = n0 + 1
            adj = list(adj0) + [0]
            for u in S:
                add_edge(adj, n0, u)
            h = codeg_hist(adj, n)
            t0 = time.time()
            idx, pair, sol = contains_any_deletion(adj, n, conf_budget=150000)
            dt = time.time() - t0
            stats.append((idx, pair, dt, h.get(3, 0)))
            print(f"size={size} trial={t} S={S} p3={h.get(3,0)} deletion={idx} {pair} ({dt:.1f}s)",
                  flush=True)
        fatal = sum(1 for s in stats if s[0] not in (None, "unknown"))
        print(f"size={size}: {fatal}/{trials} fatal", flush=True)


if __name__ == "__main__":
    main()
