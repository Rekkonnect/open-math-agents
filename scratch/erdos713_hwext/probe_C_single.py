"""Targeted single-vertex column-confinement tests at P_27, with timeouts."""
import sys, time, threading
sys.path.insert(0, r"scratch/erdos713_hwext")
sys.path.insert(0, r"scratch/erdos713_check")
from hwlib import nbrs_from_adj, verify_F_mapping, build_F
from pq import build_pq
from pysat.solvers import Solver

F, verts, idx, adj, loops = build_pq(3)
n = len(verts)
adjS = [a & ~(1 << i) for i, a in enumerate(adj)]
bycol = {}
for i in range(n):
    bycol.setdefault(verts[i][0], []).append(i)
cols = sorted(bycol)
print("Q=27 n", n, "columns", len(cols), "size", len(bycol[cols[0]]), flush=True)


def build_clauses(adj, n):
    vertsF, edges, triples, pts, wits = build_F()
    fv = {v: i for i, v in enumerate(vertsF)}
    nbr = nbrs_from_adj(adj, n)
    def var(f, v): return 1 + fv[f] * n + v
    clauses = []
    for f in vertsF:
        clauses.append([var(f, v) for v in range(n)])
        for v in range(n):
            for w in range(v + 1, n):
                clauses.append([-var(f, v), -var(f, w)])
    for v in range(n):
        for i, f in enumerate(vertsF):
            for g in vertsF[i + 1:]:
                clauses.append([-var(f, v), -var(g, v)])
    for f, g in edges:
        for u in range(n):
            clauses.append([-var(f, u)] + [var(g, w) for w in nbr[u]])
            clauses.append([-var(g, u)] + [var(f, w) for w in nbr[u]])
    return clauses, var


def solve_with_timeout(clauses, timeout):
    s = Solver(name="cadical195", bootstrap_with=clauses)
    result = {}
    def run():
        result["ok"] = s.solve()
    th = threading.Thread(target=run, daemon=True)
    th.start()
    th.join(timeout)
    if th.is_alive():
        s.interrupt()
        th.join(5)
        s.delete()
        return "timeout"
    s.delete()
    return result.get("ok", None)


def test(name, S):
    newn = n + 1
    adj = list(adjS) + [0]
    w = n
    for u in S:
        adj[w] |= 1 << u
        adj[u] |= 1 << w
    clauses, _ = build_clauses(adj, newn)
    t0 = time.time()
    ok = solve_with_timeout(clauses, 180)
    print(f"{name:40s} F={ok} {time.time()-t0:.1f}s", flush=True)


c0, c1 = bycol[cols[0]], bycol[cols[1]]
test("one column all 9", c0[:])
test("one column 3", c0[:3])
test("one column 6", c0[:6])
test("two columns 3+3", c0[:3] + c1[:3])
test("two columns 6+3", c0[:6] + c1[:3])
test("six columns 1 each", [bycol[c][0] for c in cols[:6]])
test("all columns 1 each (9)", [bycol[c][0] for c in cols])
test("two outside share full column", None)  # placeholder
