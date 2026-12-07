"""Re-verify the prior certificates relevant to the W-ext frontier.

Run: python scratch/erdos713_hwext/verify_prior.py
"""
import sys, json, hashlib, subprocess, time
sys.path.insert(0, r"scratch/erdos713_check")
sys.path.insert(0, r"scratch/erdos713_hwext")
from pq import build_pq
from hwlib import stats, fmt_stats, has_F_sat, verify_F_mapping, nbrs_from_adj

print("1. P_Q Q=9,27 exact statistics")
for j in (2, 3):
    F, verts, idx, adjq, loops = build_pq(j)
    n = len(verts)
    adj = [a & ~(1 << i) for i, a in enumerate(adjq)]
    s = stats(adj, n, do_completions=True)
    print(f"  P_{F.q}: {fmt_stats(s)}")

print("2. Q=27 4-lemma certificate hash and 24/24 mappings")
try:
    h = hashlib.sha256(open(r"scratch\erdos713_check\q27_4lemma_certificate.json", "rb").read()).hexdigest()
    cert = json.load(open(r"scratch\erdos713_check\q27_4lemma_certificate.json"))
    print("  cert keys:", sorted(cert.keys())[:12])
    for key in ("orbit_hash", "hash", "sha256"):
        if key in cert:
            print(f"  {key}: {cert[key]}")
    print("  file sha256:", h)
    mp = json.load(open(r"scratch\erdos713_check\q27_4lemma_unresolved_sat_mappings.json"))
    print("  unresolved SAT mappings:", len(mp))
except Exception as e:
    print("  certificate load error:", e)
out = subprocess.run([sys.executable, r"scratch\erdos713_check\verify_q27_4lemma_sat.py"],
                     capture_output=True, text=True)
print("  verify_q27 output:", out.stdout.strip(), out.stderr.strip()[:200])

print("3. Q=27 4-lemma spot check: two outside vertices on one-column 4-set")
from pq import build_pq
F, verts, idx, adjq, loops = build_pq(3)
n = len(verts)
adjS = [a & ~(1 << i) for i, a in enumerate(adjq)]
bycol = {}
for i in range(n):
    bycol.setdefault(verts[i][0], []).append(i)
c0 = bycol[sorted(bycol)[0]]
T = c0[:4]
newadj = list(adjS) + [0, 0]
for w in (n, n + 1):
    for u in T:
        newadj[w] |= 1 << u
        newadj[u] |= 1 << w
t0 = time.time()
mp = has_F_sat(newadj, n + 2)
print(f"  T={T} F={mp is not None} {time.time()-t0:.1f}s "
      f"verified={verify_F_mapping(nbrs_from_adj(newadj, n+2), mp) if mp else None}")
