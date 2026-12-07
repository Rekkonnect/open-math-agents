"""The K_2-join reduction.

For any graph H, the join K_2 v H contains F  <=>  H contains F_2, where
F_2 = F - {a,s} is the 20-vertex graph left by deleting the F 2-cut {a,s}.
The two universal vertices play a and s; all other F vertices must lie in H.

If some F-free H with e_H = Theta(M^{3/2}) avoids F_2, then K_2 v H is an
F-free graph with e ~ e_H, W = Theta(M^2), i.e. a counterexample to W-ext.
Conversely, if every dense F-free H contains F_2, the join route is dead.
"""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from c4lib import *

# Build F_2: delete a and s from F.
CUT = {"a", "s"}
F2_VERTS = [v for v in F_VERTS if v not in CUT]
F2_INDEX = {v: i for i, v in enumerate(F2_VERTS)}
F2_EDGES = [(u, v) for u, v in F_EDGES if u not in CUT and v not in CUT]


def has_pattern_sat(adj, n, pat_verts, pat_edges, solver="cadical195"):
    from pysat.solvers import Solver
    idx = {v: i for i, v in enumerate(pat_verts)}

    def var(f, v):
        return 1 + idx[f] * n + v

    clauses = []
    for f in pat_verts:
        clauses.append([var(f, v) for v in range(n)])
        for v in range(n):
            for w in range(v + 1, n):
                clauses.append([-var(f, v), -var(f, w)])
    for v in range(n):
        for i, f in enumerate(pat_verts):
            for g in pat_verts[i + 1:]:
                clauses.append([-var(f, v), -var(g, v)])
    for f, g in pat_edges:
        for u in range(n):
            clause = [-var(f, u)]
            au = adj[u]
            for w in range(n):
                if (au >> w) & 1:
                    clause.append(var(g, w))
            clauses.append(clause)
            clause = [-var(g, u)]
            for w in range(n):
                if (au >> w) & 1:
                    clause.append(var(f, w))
            clauses.append(clause)
    with Solver(name=solver, bootstrap_with=clauses) as s:
        ok = s.solve()
        model = s.get_model() if ok else None
    if not ok:
        return None
    return {f: next(v for v in range(n) if model[var(f, v) - 1] > 0) for f in pat_verts}


def verify_pattern(adj, mapping, pat_edges):
    if len(set(mapping.values())) != len(mapping):
        return False
    for f, g in pat_edges:
        u, v = mapping[f], mapping[g]
        if not ((adj[u] >> v) & 1):
            return False
    return True


def f2_in(adj, n, label=""):
    s = stats(adj, n)
    print(f"{label}: n={n} e={s['e']} coeff={s['coeff']:.4f} "
          f"W={s['W']} maxc={s['maxc']}", flush=True)
    m = has_pattern_sat(adj, n, F2_VERTS, F2_EDGES)
    if m is None:
        print("   F_2: NO", flush=True)
    else:
        print(f"   F_2: YES verified={verify_pattern(adj, m, F2_EDGES)}", flush=True)
    return m


def main():
    which = sys.argv[1] if len(sys.argv) > 1 else "all"
    if which in ("all", "pq"):
        for j in (2, 3):
            F, verts, idx, adj, loops = build_pq(j)
            f2_in(adj, len(adj), f"P_{F.q}")
    if which in ("all", "pg"):
        adj, n, _, _ = pg_incidence(3)
        f2_in(adj, n, "PG(2,3)")
    if which in ("all", "books"):
        for a, m in [(2, 20), (9, 12), (9, 20), (11, 11)]:
            adj, n = complete_bipartite(a, m)
            f2_in(adj, n, f"K_{a},{m}")
    if which in ("all", "join"):
        # K_2 v P_9 and K_2 v PG(2,3): check F directly, and F_2 in the host.
        F, verts, idx, adj, loops = build_pq(2)
        n = len(adj)
        jn = n + 2
        jadj = [0] * jn
        for i in range(n):
            for j in range(n):
                if (adj[i] >> j) & 1:
                    add_edge(jadj, i, j)
        for u in (n, n + 1):
            for v in range(n):
                add_edge(jadj, u, v)
        add_edge(jadj, n, n + 1)
        s = stats(jadj, jn)
        print(f"K_2 v P_9: n={jn} e={s['e']} coeff={s['coeff']:.4f} W={s['W']}", flush=True)
        m = has_F_sat(jadj, jn)
        print("   F:", "NO" if m is None else f"YES verified={verify_F_mapping(jadj, jn, m)}", flush=True)


if __name__ == "__main__":
    main()
