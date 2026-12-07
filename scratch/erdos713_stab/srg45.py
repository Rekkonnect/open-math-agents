"""Analyse the 78 strongly regular (45,12,3,3) graphs.

These are exactly the constant-codegree-3 graphs on 45 vertices: every pair of
distinct vertices has exactly 3 common neighbours.  Downloaded from
E. Spence's page (https://www.maths.gla.ac.uk/~es/SRGs/45-12-3-3), whose 78
matrices match the Coolsaet-Degraer-Spence classification.

For each graph:
  * verify srg(45,12,3,3);
  * compute the completion profile:
      - a completion of a pair {x,y} is a vertex z outside the pair with at
        least two common neighbours with {x,y};
      - M = pairs with at least two completions, W = sum_{p in M} c(p);
  * search for F as a (not necessarily induced) subgraph with a SAT solver.

Output: srg45.out
"""
import itertools
import json
import re
import sys
import time

from pysat.solvers import Cadical153

RAW = "scratch/erdos713_stab/srg45_raw.html"
OUT = "scratch/erdos713_stab/srg45.out"

# F: points 0..9 (a,b,c,e,p,q,r,s,f,t) and 2 witnesses per triple.
# triples from Wang-Zhao:
#   abp, epq, qcf, bcr, ers, ast
POINTS = "abce pqrsft".replace(" ", "")
TRIPLES = [
    ("a", "b", "p"),
    ("e", "p", "q"),
    ("q", "c", "f"),
    ("b", "c", "r"),
    ("e", "r", "s"),
    ("a", "s", "t"),
]
IDX = {ch: i for i, ch in enumerate(POINTS)}
# sanity: ten distinct names
assert len(IDX) == 10, POINTS

F_EDGES = []
for ti, tri in enumerate(TRIPLES):
    pidx = [IDX[ch] for ch in tri]
    w1 = 10 + 2 * ti
    w2 = 11 + 2 * ti
    for p in pidx:
        F_EDGES.append((p, w1))
        F_EDGES.append((p, w2))
F_EDGES = [tuple(sorted(e)) for e in F_EDGES]
assert len(set(F_EDGES)) == 36


def parse_graphs(path):
    text = open(path, encoding="utf-8", errors="replace").read()
    rows = [ln.strip() for ln in text.splitlines() if re.fullmatch(r"[01]{45}", ln.strip())]
    assert len(rows) % 45 == 0
    graphs = []
    for g in range(len(rows) // 45):
        block = rows[45 * g:45 * (g + 1)]
        adj = [[c == "1" for c in row] for row in block]
        graphs.append(adj)
    return graphs


def check_srg(adj, n=45, k=12, lam=3):
    for i in range(n):
        assert not adj[i][i]
        assert sum(adj[i]) == k, (i, sum(adj[i]))
        for j in range(i + 1, n):
            assert adj[i][j] == adj[j][i]
            common = sum(1 for z in range(n) if adj[i][z] and adj[j][z])
            assert common == lam, (i, j, common)
    return True


def completion_profile(adj, n=45):
    codeg = {}
    comps = {}
    for i in range(n):
        Ni = [z for z in range(n) if adj[i][z]]
        for j in range(i + 1, n):
            Nj = [z for z in range(n) if adj[j][z]]
            common = [z for z in Ni if adj[j][z]]
            c = len(common)
            codeg[c] = codeg.get(c, 0) + 1
            # completions: z outside {i,j}, adjacent to >=2 of common
            cnt = 0
            for z in range(n):
                if z == i or z == j:
                    continue
                if sum(1 for w in common if adj[z][w]) >= 2:
                    cnt += 1
            comps[(i, j)] = cnt
    profile = {}
    for cnt in comps.values():
        profile[cnt] = profile.get(cnt, 0) + 1
    M = [p for p, cnt in comps.items() if cnt >= 2]
    W = sum(codeg_of(adj, p) for p in M)
    return codeg, profile, len(M), W, comps


def codeg_of(adj, pair):
    i, j = pair
    return sum(1 for z in range(len(adj)) if adj[i][z] and adj[j][z])


def find_F_sat(adj, n=45, timeout=None):
    """Return a mapping F-vertex -> host vertex, or None if UNSAT."""
    # var x[v][h] with v in 0..21, h in 0..n-1: vix = v*n+h+1
    def vix(v, h):
        return v * n + h + 1

    clauses = []
    # each F vertex maps to exactly one host vertex
    for v in range(22):
        clauses.append([vix(v, h) for h in range(n)])
        for h1 in range(n):
            for h2 in range(h1 + 1, n):
                clauses.append([-vix(v, h1), -vix(v, h2)])
    # injective: no two F vertices map to the same host vertex
    for h in range(n):
        for v1 in range(22):
            for v2 in range(v1 + 1, 22):
                clauses.append([-vix(v1, h), -vix(v2, h)])
    # edge preserving: non-adjacent host pair cannot host an F edge
    for (u, v) in F_EDGES:
        for h1 in range(n):
            for h2 in range(n):
                if h1 == h2 or not adj[h1][h2]:
                    clauses.append([-vix(u, h1), -vix(v, h2)])
    t0 = time.time()
    solver = Cadical153(bootstrap_with=clauses)
    if timeout is not None:
        solver.set_phases([vix(v, v) for v in range(22)])  # irrelevant hint
    sat = solver.solve_limited(expect_interrupt=True)
    elapsed = time.time() - t0
    mapping = None
    if sat:
        model = solver.get_model()
        mapping = {}
        for v in range(22):
            for h in range(n):
                if model[vix(v, h) - 1] > 0:
                    mapping[v] = h
                    break
            assert v in mapping
    solver.delete()
    return sat, mapping, elapsed


def verify_mapping(adj, mapping):
    inv = {}
    for v, h in mapping.items():
        assert h not in inv, "not injective"
        inv[h] = v
    for (u, v) in F_EDGES:
        assert adj[mapping[u]][mapping[v]], (u, v)
    return True


def main():
    graphs = parse_graphs(RAW)
    out = []
    out.append(f"graphs parsed: {len(graphs)}")
    total_w = 0
    ffree = []
    for gi, adj in enumerate(graphs):
        check_srg(adj)
        codeg, profile, nM, W, comps = completion_profile(adj)
        sat, mapping, elapsed = find_F_sat(adj)
        if sat:
            verify_mapping(adj, mapping)
        else:
            ffree.append(gi)
        line = (f"graph {gi:2d}: codeg={dict(sorted(codeg.items()))} "
                f"completion_profile={dict(sorted(profile.items()))} "
                f"|M|={nM} W={W} F={'YES' if sat else 'NO'} ({elapsed:.2f}s)")
        out.append(line)
        total_w += W
        print(line, flush=True)
        if sat:
            # a compact witness: F point/witness images
            out.append("  witness: " + json.dumps({str(k): v for k, v in sorted(mapping.items())}))
    out.append(f"F-free graphs: {ffree}")
    out.append(f"sum W over all 78: {total_w}")
    open(OUT, "w", encoding="utf-8").write("\n".join(out) + "\n")
    print("wrote", OUT)


if __name__ == "__main__":
    main()
