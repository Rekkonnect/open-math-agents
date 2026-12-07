"""One SAT F-test for a single outside vertex attached to P_Q.

Usage: python sat_one.py <Q-exponent j> <spec>
spec: "col:k,t" means t points from each of the first k columns;
      "spread:k" means one point from each of the first k columns.
"""
import sys, time
sys.path.insert(0, r"scratch/erdos713_hwext")
sys.path.insert(0, r"scratch/erdos713_check")
from hwlib import has_F_sat
from pq import build_pq

j = int(sys.argv[1])
spec = sys.argv[2]
F, verts, idx, adj, loops = build_pq(j)
n = len(verts)
adjS = [a & ~(1 << i) for i, a in enumerate(adj)]
bycol = {}
for i in range(n):
    bycol.setdefault(verts[i][0], []).append(i)
cols = sorted(bycol)
if spec.startswith("col:"):
    k, t = spec[4:].split(",")
    S = []
    for c in cols[:int(k)]:
        S.extend(bycol[c][:int(t)])
elif spec.startswith("spread:"):
    k = int(spec[7:])
    S = [bycol[c][0] for c in cols[:k]]
else:
    raise SystemExit("bad spec")
newn = n + 1
adj2 = list(adjS) + [0]
w = n
for u in S:
    adj2[w] |= 1 << u
    adj2[u] |= 1 << w
t0 = time.time()
mp = has_F_sat(adj2, newn)
print(f"j={j} Q={F.q} spec={spec} |S|={len(S)} n={newn} "
      f"F={mp is not None} time={time.time()-t0:.1f}", flush=True)
