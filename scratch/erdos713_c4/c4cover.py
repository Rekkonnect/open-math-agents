"""C4 structure of F: enumerate all 4-cycles and the minimum vertex cover of
the C4 hypergraph.  If the cover is >=3, then F minus any two vertices still
contains a C4, so K_2 v (C4-free host) is F-free.
"""

import sys
from itertools import combinations
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from c4lib import *


def four_cycles():
    # A C4 in a bipartite graph: two points with two common witnesses.
    out = set()
    nbrs_w = {p: set() for p in F_POINTS}
    nbrs_p = {w: set() for w in F_WITS}
    for u, v in F_EDGES:
        if u in nbrs_w:
            nbrs_w[u].add(v)
            nbrs_p[v].add(u)
        else:
            nbrs_w[v].add(u)
            nbrs_p[u].add(v)
    for p1, p2 in combinations(F_POINTS, 2):
        common = nbrs_w[p1] & nbrs_w[p2]
        for w1, w2 in combinations(sorted(common), 2):
            out.add(frozenset([p1, p2, w1, w2]))
    return out, nbrs_w, nbrs_p


def min_cover(c4s, verts):
    for k in range(0, 9):
        for S in combinations(verts, k):
            S = set(S)
            if all(S & c for c in c4s):
                return S
    return None


def main():
    c4s, _, _ = four_cycles()
    print(f"number of C4s: {len(c4s)}")
    S = min_cover(c4s, F_VERTS)
    print(f"minimum vertex cover of the C4 hypergraph: size {len(S)}: {sorted(S)}")
    # Check F minus any pair still has a C4
    bad = []
    for pair in combinations(F_VERTS, 2):
        if all(set(pair) & c for c in c4s):
            bad.append(pair)
    print(f"pairs hitting all C4s: {len(bad)}")
    if bad[:10]:
        print("examples:", bad[:10])


if __name__ == "__main__":
    main()
