"""Is the Q=27 4-lemma really 'bounded-radius local'?

The HWEXT log says all 20 core vertices used by each of the 24 SAT
certificates lie at distance <= 3 from the 4-set T.  If P_27 has diameter 3,
that statement is vacuous: every vertex is within distance 3 of any nonempty
T.  This script computes the diameter of P_27 and the radius balls around each
of the 24 certificate 4-sets.

Run: python scratch/erdos713_stab/local_radius.py
"""
import json
import sys
from collections import deque

sys.path.insert(0, "scratch/erdos713_stab")
sys.path.insert(0, "scratch/erdos713_check")
from pq import build_pq


def distances(nbr, S):
    d = {u: 0 for u in S}
    q = deque(S)
    while q:
        u = q.popleft()
        for v in nbr[u]:
            if v not in d:
                d[v] = d[u] + 1
                q.append(v)
    return d


def main():
    F, verts, idx, adj, loops = build_pq(3)
    N = len(verts)
    nbr = [set(k for k in range(N) if k != i and ((adj[i] >> k) & 1)) for i in range(N)]
    # diameter
    diam = 0
    for s in range(N):
        d = distances(nbr, [s])
        diam = max(diam, max(d.values()))
    print(f"P_27: N={N} diameter={diam}")
    # ball sizes around one vertex
    for s in [0, 100]:
        d = distances(nbr, [s])
        hist = {}
        for v in d.values():
            hist[v] = hist.get(v, 0) + 1
        print(f"  ball around {s}: size histogram by distance {dict(sorted(hist.items()))}")
    mp = json.load(open(r"scratch\erdos713_check\q27_4lemma_unresolved_sat_mappings.json"))
    print(f"certificates: {len(mp)}")
    out = [f"P_27 diameter={diam}"]
    for item in mp:
        T = item["T"]
        d = distances(nbr, T)
        mx = max(d.values())
        hist = {}
        for v in d.values():
            hist[v] = hist.get(v, 0) + 1
        out.append(f"T={T}: maxdist={mx} hist={dict(sorted(hist.items()))}")
        print(out[-1])
    open("scratch/erdos713_stab/local_radius.out", "w", encoding="utf-8").write("\n".join(out) + "\n")


if __name__ == "__main__":
    main()
