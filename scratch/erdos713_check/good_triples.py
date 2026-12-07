"""Enumerate triples of points in P_Q with at least two common witnesses,
and classify them by the zero-sum condition and by loops."""

import sys
from itertools import combinations
from pq import build_pq, GF


def label_add(F, v):
    # v = (X, c); label in G = F_Q x F_Q/F_3
    return (v[0], v[1])


def label_zero_sum(F, vs):
    # componentwise sum in F_Q and in F_Q/F_3 is zero
    Xs = [v[0] for v in vs]
    cs = [v[1] for v in vs]
    Xsum = F.zero()
    for X in Xs:
        Xsum = F.add(Xsum, X)
    csum = tuple(sum(c[k] for c in cs) % 3 for k in range(len(cs[0])))
    return F.is_zero(Xsum) and all(x == 0 for x in csum)


def good_triples(j, max_report=20):
    F, verts, idx, adj, loops = build_pq(j)
    n = len(verts)
    adjS = [a & ~(1 << i) for i, a in enumerate(adj)]
    loopset = set(loops)
    good = []
    for tri in combinations(range(n), 3):
        C = adjS[tri[0]] & adjS[tri[1]] & adjS[tri[2]]
        wits = [k for k in range(n) if (C >> k) & 1]
        if len(wits) >= 2:
            zs = label_zero_sum(F, [verts[i] for i in tri])
            hasloop = any(i in loopset for i in tri)
            good.append((tri, wits, zs, hasloop))
    print(f"Q={F.q} n={n}: good triples={len(good)}")
    from collections import Counter
    cnt = Counter((g[2], g[3]) for g in good)
    print("  (zero_sum, has_loop) counts:", dict(cnt))
    if max_report:
        shown = 0
        for tri, wits, zs, hasloop in good:
            if not zs:
                print("  NON-ZERO-SUM triple:", [verts[i] for i in tri],
                      "wits", [verts[k] for k in wits], "loop", hasloop)
                shown += 1
                if shown >= max_report:
                    break
    return F, verts, adjS, good, loopset


if __name__ == "__main__":
    for j in (2, 3):
        good_triples(j)
