"""Two-vertex high gadget on a Furedi base.

Choose five base vertices a,b,c,d,e and add x ~ {a,b,c,d}, y ~ {a,b,c,e}.
Then {x,y} is a codegree-3 pair with common triple {a,b,c}; both x,y have
degree 4, so it is a high pair.  Search for choices keeping max codegree <=3
and test deletion-freeness.  If such a host is deletion-free for unbounded
bases, a high pair does not force a deletion; if every choice is fatal, it
supports the high-pair/bounded-block dichotomy.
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


def build(adj0, n0, a, b, c, d, e):
    n = n0 + 2
    adj = list(adj0) + [0, 0]
    x, y = n0, n0 + 1
    for u in (a, b, c, d):
        add_edge(adj, x, u)
    for u in (a, b, c, e):
        add_edge(adj, y, u)
    return adj, n


def valid(adj, n):
    return max(codeg_hist(adj, n)) <= 3


def main():
    q = int(sys.argv[1]) if len(sys.argv) > 1 else 13
    tries = int(sys.argv[2]) if len(sys.argv) > 2 else 200
    adj0, n0, _ = furedi(q, 2)
    print(f"base q={q}: n={n0} e={edge_count(adj0,n0)}", flush=True)
    rng = random.Random(7)
    found = 0
    for t in range(tries):
        a, b, c, d, e = rng.sample(range(n0), 5)
        adj, n = build(adj0, n0, a, b, c, d, e)
        if not valid(adj, n):
            continue
        found += 1
        h = codeg_hist(adj, n)
        print(f"trial {t}: valid 5-set {(a,b,c,d,e)} n={n} e={edge_count(adj,n)} "
              f"p3={h.get(3,0)} maxc={max(h)}", flush=True)
        t0 = time.time()
        idx, pair, sol = contains_any_deletion(adj, n, conf_budget=200000)
        dt = time.time() - t0
        print(f"   deletion={idx} {pair} ({dt:.1f}s)", flush=True)
        if found >= 4:
            break
    print(f"valid sets found: {found}")


if __name__ == "__main__":
    main()
