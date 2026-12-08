"""Add high-degree vertices to a Furedi K_{2,3}-free base.

If S is a set of base vertices with |S cap N(w)| <= 3 for every base vertex w,
then adding a new vertex x adjacent to S keeps max codegree <= 3 (pairs {x,w}
have codegree |S cap N(w)| <= 3; base pairs gain at most x).

Natural choice: S = N(v).  Since the base is K_{2,3}-free, |N(v) cap N(w)| =
codegree(v,w) <= 2, so this is valid.  The new pairs {x, w} have codegree
codegree(v,w) <= 2, so no new high pair from those; but pairs inside N(v) with
base codegree 2 become codegree 3 (adding x).  Those are C4-pairs through v.

This script tests one or several such additions for deletion-freeness and
counts the codegree-3 pairs.  If a deletion-free family with Theta(n^{3/2})
pairs exists, K23-removal-D3 (as stated) is false.
"""

import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent.parent / "erdos713_k2join"))
from jlib import *
from furedi import furedi
from probe import contains_any_deletion


def add_vertices(adj, n, sets):
    """Add one new vertex per set, adjacent to the base vertices in the set."""
    out = list(adj) + [0] * len(sets)
    for i, S in enumerate(sets):
        x = n + i
        for u in S:
            add_edge(out, x, u)
    return out, n + len(sets)


def codeg3_count(adj, n):
    h = codeg_hist(adj, n)
    return h.get(3, 0), h


def main():
    q = int(sys.argv[1]) if len(sys.argv) > 1 else 13
    mode = sys.argv[2] if len(sys.argv) > 2 else "one"
    adj0, n0, classes = furedi(q, 2)
    e0 = edge_count(adj0, n0)
    print(f"base Furedi q={q}: n={n0} e={e0} coeff={e0/n0**1.5:.4f} "
          f"codeg={codeg_hist(adj0,n0)}", flush=True)
    if mode == "one":
        v = int(sys.argv[3]) if len(sys.argv) > 3 else 0
        S = [u for u in range(n0) if (adj0[v] >> u) & 1]
        print(f"v={v} degree={len(S)}", flush=True)
        adj, n = add_vertices(adj0, n0, [S])
    elif mode == "many":
        k = int(sys.argv[3]) if len(sys.argv) > 3 else 3
        # choose k vertices v_i with pairwise disjoint-ish neighbourhoods
        # greedy: pick v_i maximizing the number of new base vertices covered
        covered = set()
        vs = []
        for _ in range(k):
            best = None
            for v in range(n0):
                if v in covered:
                    continue
                S = {u for u in range(n0) if (adj0[v] >> u) & 1}
                gain = len(S - covered)
                if best is None or gain > best[0]:
                    best = (gain, v, S)
            _, v, S = best
            vs.append(v)
            covered |= S
        sets = [sorted({u for u in range(n0) if (adj0[v] >> u) & 1}) for v in vs]
        print(f"chosen v={vs} degrees={[len(s) for s in sets]}", flush=True)
        adj, n = add_vertices(adj0, n0, sets)
    else:
        raise SystemExit("mode one|many")

    e = edge_count(adj, n)
    c3, h = codeg3_count(adj, n)
    print(f"host: n={n} e={e} coeff={e/n**1.5:.4f} maxcodeg={max(h)}", flush=True)
    print(f"codegree histogram: {h}", flush=True)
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
