"""SAT search for a general G : Fin d -> Fin d -> Bool such that the LCA
colouring on 2^d vertices has no monochromatic k-set.

Variables: G[u][v] for u != v (d*(d-1) variables, two per unordered pair).
For every k-subset S of vertices and colour b, add a clause forbidding S
from being b-monochromatic: at least one triple of S has colour != b.
"""
import itertools
import sys
import time
from pysat.formula import CNF
from pysat.solvers import Glucose3


def var(u, v, d):
    # ordered pair (u,v), u != v
    return u * (d - 1) + (v if v < u else v - 1) + 1


def build(d, k):
    N = 1 << d
    lev = [[0] * N for _ in range(N)]
    for x in range(N):
        for y in range(x + 1, N):
            lev[x][y] = (x ^ y).bit_length() - 1
    cnf = CNF()
    nclauses = 0
    t0 = time.time()
    for S in itertools.combinations(range(N), k):
        triples = []
        for a in range(k):
            x = S[a]
            for b in range(a + 1, k):
                y = S[b]
                u = lev[x][y]
                for c in range(b + 1, k):
                    z = S[c]
                    triples.append((u, lev[y][z]))
        for colour in (0, 1):
            # if colour == 0: literal G[u][v] is true means colour 0;
            # forbid all triples being colour 0 -> OR over triples of (G[u][v] == 1).
            # if colour == 1: OR over triples of (G[u][v] == 0).
            lits = []
            seen = set()
            for (u, v) in triples:
                key = (u, v)
                if key in seen:
                    continue
                seen.add(key)
                lits.append(-var(u, v, d) if colour == 0 else var(u, v, d))
            cnf.append(lits)
            nclauses += 1
        if nclauses % 200000 == 0:
            print(f"  {nclauses} clauses, {time.time()-t0:.1f}s", flush=True)
    return cnf, nclauses


if __name__ == "__main__":
    d = int(sys.argv[1]) if len(sys.argv) > 1 else 5
    k = int(sys.argv[2]) if len(sys.argv) > 2 else 6
    print(f"d={d} k={k}")
    cnf, nclauses = build(d, k)
    print(f"built {nclauses} clauses, {cnf.nv} vars")
    with Glucose3(bootstrap_with=cnf.clauses) as solver:
        t0 = time.time()
        sat = solver.solve()
        print("SAT" if sat else "UNSAT", "in", time.time() - t0, "s")
        if sat:
            model = solver.get_model()
            G = [[0] * d for _ in range(d)]
            for u in range(d):
                for v in range(d):
                    if u != v:
                        G[u][v] = 1 if model[var(u, v, d) - 1] > 0 else 0
            print("G =", G)
            # verify no mono k-set
            ok = True
            for S in itertools.combinations(range(1 << d), k):
                cols = set()
                for a in range(k):
                    x = S[a]
                    for b in range(a + 1, k):
                        y = S[b]
                        u = (x ^ y).bit_length() - 1
                        for c in range(b + 1, k):
                            z = S[c]
                            cols.add(G[u][(y ^ z).bit_length() - 1])
                if len(cols) == 1:
                    ok = False
                    print("violation", S, cols)
                    break
            print("verified no mono", k, "-set:", ok)
