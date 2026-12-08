"""Local profile of doubled triples inside the 29 deletion classes.

For each class, for every triple T = {a,b,c} with >= 2 common witnesses, list
the 5-subset vertices (2 witnesses + 3 points), the external degree of each of
the five (neighbours outside the K_{2,3}), and the boundary edges.
"""

import sys
from itertools import combinations
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from jexlib import *


def profile(d, m):
    edges = edges_of(d, m)
    out = []
    for tri in combinations(range(m), 3):
        common = [w for w in range(m) if w not in tri and
                  all((d[w] >> p) & 1 for p in tri)]
        if len(common) < 2:
            continue
        for x, y in combinations(common, 2):
            T = set(tri) | {x, y}
            ext = {}
            for v in sorted(T):
                nb = [u for u in range(m) if u not in T and ((d[v] >> u) & 1)]
                ext[v] = nb
            out.append(dict(tri=tri, wit=(x, y), T=sorted(T),
                            extdeg={v: len(ext[v]) for v in sorted(T)},
                            ext=ext))
    return out


if __name__ == "__main__":
    cs = classes()
    for i, (d, m, pair) in enumerate(cs):
        prof = profile(d, m)
        print(f"=== class {i} pair {pair} e={edge_count(d,m)} doubled={len(prof)}")
        # summarize the multiset of external-degree profiles
        from collections import Counter
        cnt = Counter(tuple(sorted(p["extdeg"].values())) for p in prof)
        print("   ext-degree profile counts:", dict(cnt))
        for p in prof[:4]:
            print("    tri", p["tri"], "wit", p["wit"], "extdeg", p["extdeg"])
            print("      ext", p["ext"])
        print()
