"""SAT search for the 22-vertex Wang-Zhao graph F inside P_Q and variants."""

import sys
from pysat.solvers import Solver
from pq import build_pq


def build_F():
    triples = ["abp", "epq", "qcf", "bcr", "ers", "ast"]
    pts = sorted(set("".join(triples)))
    edges = set()
    witnesses = []
    for k, t in enumerate(triples):
        for s in range(2):
            w = f"w{k}{s}"
            witnesses.append(w)
            for p in t:
                edges.add((w, p))
    verts = pts + witnesses
    return verts, edges, triples, pts, witnesses


def host_graph(j, extra_edges=()):
    Fq, verts, idx, adj, loops = build_pq(j)
    n = len(verts)
    adj = [a & ~(1 << i) for i, a in enumerate(adj)]
    nbr = [set(k for k in range(n) if (adj[i] >> k) & 1) for i in range(n)]
    for u, v in extra_edges:
        nbr[u].add(v)
        nbr[v].add(u)
    return n, nbr


def solve_subgraph(n, nbr, use_solver="cadical195", timeout=None):
    verts, edges, triples, pts, witnesses = build_F()
    fv = {v: i for i, v in enumerate(verts)}
    # variable x[f,v] = 1 + f*n + v
    def var(f, v):
        return 1 + fv[f] * n + v

    clauses = []
    # at least one host vertex per F vertex
    for f in verts:
        clauses.append([var(f, v) for v in range(n)])
    # at most one host vertex per F vertex
    for f in verts:
        for v in range(n):
            for w in range(v + 1, n):
                clauses.append([-var(f, v), -var(f, w)])
    # injectivity: at most one F vertex per host vertex
    for v in range(n):
        for f in verts:
            for g in verts:
                if f < g:
                    clauses.append([-var(f, v), -var(g, v)])
    # edge preservation: for each F edge (f,g), if f->u then g must be in N(u)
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
    for j in (2, 3):
        n, nbr = host_graph(j)
        print(f"Q={3**j} n={n}")
        m = solve_subgraph(n, nbr)
        print("  F present:", m is not None)
        if m:
            print("  mapping:", m)
