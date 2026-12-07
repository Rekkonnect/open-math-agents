"""Analyze the 24 Q=27 4-lemma SAT certificates: which roles do the outside
vertices play, and how far from the 4-set are the core vertices used?

Run: python scratch/erdos713_hwext/analyze_4lemma.py
"""
import sys, json
from collections import deque
sys.path.insert(0, r"scratch/erdos713_check")
from pq import build_pq

F, verts, idx, adj, loops = build_pq(3)
N = len(verts)
adjS = [a & ~(1 << i) for i, a in enumerate(adj)]
nbr = [set(k for k in range(N) if (adjS[i] >> k) & 1) for i in range(N)]


def dist_from_set(S):
    d = {u: 0 for u in S}
    q = deque(S)
    while q:
        u = q.popleft()
        for v in nbr[u]:
            if v not in d:
                d[v] = d[u] + 1
                q.append(v)
    return d


mp = json.load(open(r"scratch\erdos713_check\q27_4lemma_unresolved_sat_mappings.json"))
roles = {}
radii = []
sizes = []
for item in mp:
    T = set(item["T"])
    mapping = item["mapping"]
    out_roles = [k for k, v in mapping.items() if v >= N]
    core_used = {v for v in mapping.values() if v < N}
    d = dist_from_set(T)
    r = max(d[v] for v in core_used)
    radii.append(r)
    sizes.append(len(core_used))
    roles[tuple(sorted(out_roles))] = roles.get(tuple(sorted(out_roles)), 0) + 1
print("outside-vertex roles (F vertex names):", roles)
print("core vertices used per certificate:", sorted(set(sizes)))
print("max distance from T over used core vertices:", sorted(set(radii)))
print("mean distance:", sum(max(0, d[v]) for item in mp for v in item["mapping"].values() if v < N) / sum(sizes))

# full triples/role structure of the F copy in one example
T0 = mp[0]["T"]
m = mp[0]["mapping"]
print("\nexample T =", T0)
for k, v in m.items():
    print(f"  {k:4s} -> {v:3d}" + (" (outside)" if v >= N else ""))
print("\ntriples of F and their witness roles:")
triples = ["abp", "epq", "qcf", "bcr", "ers", "ast"]
for ti, t in enumerate(triples):
    ws = [f"w{ti}{s}" for s in range(2)]
    print(f"  {t}: points {[m[p] for p in t]}, witnesses {[m[w] for w in ws]}")
