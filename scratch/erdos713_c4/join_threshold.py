"""Sharp join-book threshold.

For the join K_t v K_{a,M}, an F copy can use t' <= t clique vertices as any
t' F vertices S.  The remaining F-S must embed in K_{a,M}: each component of
F-S is bipartite and can be flipped independently, so the minimum number of
A-side slots needed is

    mu(S) = sum over components C of F-S of min(|C cap P|, |C cap W|),

where P/W are the F bipartition classes.  The join is F-free iff

    min_{|S| <= t} mu(S) > a.

This script computes the exact table.
"""

import sys
from itertools import combinations
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from c4lib import *

F_P = set(F_POINTS)
F_W = set(F_WITS)


def components_after(removed):
    keep = [v for v in F_VERTS if v not in removed]
    idx = {v: i for i, v in enumerate(keep)}
    adj = {v: set() for v in keep}
    for u, v in F_EDGES:
        if u in adj and v in adj:
            adj[u].add(v)
            adj[v].add(u)
    seen = set()
    comps = []
    for s in keep:
        if s in seen:
            continue
        stack = [s]
        seen.add(s)
        comp = []
        while stack:
            x = stack.pop()
            comp.append(x)
            for y in adj[x]:
                if y not in seen:
                    seen.add(y)
                    stack.append(y)
        comps.append(comp)
    return comps


def mu(removed):
    total = 0
    for comp in components_after(removed):
        p = sum(1 for v in comp if v in F_P)
        w = len(comp) - p
        total += min(p, w)
    return total


def table(max_t=8):
    best = {}
    for t in range(0, max_t + 1):
        best[t] = 10 ** 9
        arg = None
        for S in combinations(F_VERTS, t):
            m = mu(set(S))
            if m < best[t]:
                best[t] = m
                arg = S
        print(f"t={t}: min mu = {best[t]}  argmin = {arg}", flush=True)
    return best


def main():
    table(int(sys.argv[1]) if len(sys.argv) > 1 else 8)


if __name__ == "__main__":
    main()
