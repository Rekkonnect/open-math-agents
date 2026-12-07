"""Probe C: interface and cross-outside.  Single-vertex column confinement,
the 4-lemma's exact role, and the cross-outside constant.

Columns are fixed first coordinate X (size Q/3).  Run:
python scratch/erdos713_hwext/probe_C.py
"""

import sys, time
sys.path.insert(0, r"scratch/erdos713_hwext")
sys.path.insert(0, r"scratch/erdos713_check")
from hwlib import has_F_sat, nbrs_from_adj, verify_F_mapping, stats, fmt_stats


def build_P(j):
    from pq import build_pq
    F, verts, idx, adj, loops = build_pq(j)
    n = len(verts)
    adjS = [a & ~(1 << i) for i, a in enumerate(adj)]
    return F, verts, idx, adjS, n


def with_outside(adjS, n, sets):
    newn = n + len(sets)
    adj = list(adjS) + [0] * len(sets)
    for k, S in enumerate(sets):
        w = n + k
        for u in S:
            adj[w] |= 1 << u
            adj[u] |= 1 << w
    return adj, newn


def main():
    for j in (2, 3):
        F, verts, idx, adjS, n = build_P(j)
        Q = F.q
        bycol = {}
        for i in range(n):
            bycol.setdefault(verts[i][0], []).append(i)
        cols = sorted(bycol)
        c0, c1 = bycol[cols[0]], bycol[cols[1]]
        print("=" * 78)
        print(f"P_{Q}: n={n} columns={len(cols)} size={len(c0)}")
        print("=" * 78)
        tests = {}
        tests["one column, all"] = [c0[:]]
        tests["one column, 3 points"] = [c0[:3]]
        if len(c0) >= 6:
            tests["one column, 6 points"] = [c0[:6]]
        tests["two columns 3+3"] = [c0[:3] + c1[:3]]
        tests["two columns 2+2"] = [c0[:2] + c1[:2]]
        if len(cols) >= 3:
            tests["three columns 2+2+2"] = [c0[:2] + c1[:2] + bycol[cols[2]][:2]]
            tests["three columns 1+1+1"] = [c0[:1] + c1[:1] + bycol[cols[2]][:1]]
        tests["six columns 1 each"] = [[bycol[c][0] for c in cols[:6]]]
        for name, sets in tests.items():
            adj, newn = with_outside(adjS, n, sets)
            t0 = time.time()
            mp = has_F_sat(adj, newn)
            ok = verify_F_mapping(nbrs_from_adj(adj, newn), mp) if mp else None
            print(f"  single outside: {name:28s} F={str(mp is not None):5s} "
                  f"{time.time()-t0:6.1f}s verified={ok}")

        print(f"P_{Q}: two outside vertices sharing S")
        for s in (3, 4, 5):
            S = c0[:s]
            adj, newn = with_outside(adjS, n, [S, S])
            t0 = time.time()
            mp = has_F_sat(adj, newn)
            print(f"  |S|={s} one column: F={str(mp is not None):5s} "
                  f"{time.time()-t0:6.1f}s")
        for s, S in [(4, c0[:2] + c1[:2]),
                     (4, c0[:1] + c1[:1] + bycol[cols[2]][:1] + bycol[cols[3]][:1]
                      if len(cols) >= 4 else c0[:4]),
                     (5, c0[:3] + c1[:2]), (6, c0[:3] + c1[:3])]:
            adj, newn = with_outside(adjS, n, [S, S])
            t0 = time.time()
            mp = has_F_sat(adj, newn)
            print(f"  |S|={s} spread: F={str(mp is not None):5s} "
                  f"{time.time()-t0:6.1f}s")
        print()


if __name__ == "__main__":
    main()
