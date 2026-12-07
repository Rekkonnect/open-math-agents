"""Test whether the lexicographic blow-up P_Q[K_t] (each vertex replaced by an
independent set of t twins, complete bipartite between fibres of adjacent
vertices) contains the 22-vertex F.  Also report the normalized edge count."""

import sys
from itertools import combinations
from pysat.solvers import Solver
from pq import build_pq
from satF import build_F


def blowup(j, t):
    F, verts, idx, adj, loops = build_pq(j)
    N = len(verts)
    n = N * t
    nbr = [set() for _ in range(n)]

    def vid(v, s):
        return v * t + s

    for v in range(N):
        a = adj[v] & ~(1 << v)
        for w in range(N):
            if (a >> w) & 1 and v < w:
                for s in range(t):
                    for r in range(t):
                        nbr[vid(v, s)].add(vid(w, r))
                        nbr[vid(w, r)].add(vid(v, s))
    return n, nbr


def solve_subgraph(n, nbr, use_solver="cadical195"):
    verts, edges, triples, pts, witnesses = build_F()
    fv = {v: i for i, v in enumerate(verts)}

    def var(f, v):
        return 1 + fv[f] * n + v

    clauses = []
    for f in verts:
        clauses.append([var(f, v) for v in range(n)])
    for f in verts:
        for v in range(n):
            for w in range(v + 1, n):
                clauses.append([-var(f, v), -var(f, w)])
    for v in range(n):
        for f in verts:
            for g in verts:
                if f < g:
                    clauses.append([-var(f, v), -var(g, v)])
    for f, g in edges:
        for u in range(n):
            clauses.append([-var(f, u)] + [var(g, w) for w in nbr[u]])
            clauses.append([-var(g, u)] + [var(f, w) for w in nbr[u]])
    with Solver(name=use_solver, bootstrap_with=clauses) as s:
        ok = s.solve()
        model = s.get_model() if ok else None
    if not ok:
        return None
    mapping = {}
    for f in verts:
        for v in range(n):
            if model[var(f, v) - 1] > 0:
                mapping[f] = v
    return mapping


if __name__ == "__main__":
    j = int(sys.argv[1]) if len(sys.argv) > 1 else 2
    t = int(sys.argv[2]) if len(sys.argv) > 2 else 2
    n, nbr = blowup(j, t)
    E = sum(len(s) for s in nbr) // 2
    print(f"P_{3**j}[K_{t}]: n={n} e={E} coeff={E/n**1.5:.6f} (sqrt3/2={3**0.5/2:.6f})")
    m = solve_subgraph(n, nbr)
    print("  F present:", m is not None)
    if m:
        print("  mapping:", m)
