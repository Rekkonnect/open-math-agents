"""All 2-cuts of F (the Wang-Zhao 22-vertex graph) and their component sizes.

A 2-sum of an F-free high-W book with an F-free dense core can contain F only
if F splits across the shared pair, i.e. the pair is a 2-cut of F.  We list
every 2-cut and the sizes of the components after removing it.
"""

import itertools, sys
sys.path.insert(0, r"scratch\erdos713_check")
from satF import build_F


def build_adj():
    verts, edges, triples, pts, witnesses = build_F()
    idx = {v: i for i, v in enumerate(verts)}
    n = len(verts)
    adj = [set() for _ in range(n)]
    for u, v in edges:
        a, b = idx[u], idx[v]
        adj[a].add(b)
        adj[b].add(a)
    return verts, adj


def components(adj, removed):
    n = len(adj)
    seen = set()
    comps = []
    for s in range(n):
        if s in removed or s in seen:
            continue
        stack = [s]
        seen.add(s)
        comp = []
        while stack:
            u = stack.pop()
            comp.append(u)
            for v in adj[u]:
                if v not in removed and v not in seen:
                    seen.add(v)
                    stack.append(v)
        comps.append(comp)
    return comps


def main():
    verts, adj = build_adj()
    n = len(adj)
    cuts = []
    for u, v in itertools.combinations(range(n), 2):
        comps = components(adj, {u, v})
        if len(comps) > 1:
            cuts.append((u, v, sorted(len(c) for c in comps), comps))
    print(f"n={n} e={sum(len(s) for s in adj)//2} 2-cuts={len(cuts)}")
    for u, v, sizes, comps in cuts:
        print(f"  cut ({verts[u]},{verts[v]}) component sizes {sizes}")
        for c in comps:
            print("    ", sorted(verts[x] for x in c))


if __name__ == "__main__":
    main()
