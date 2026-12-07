"""CEGIS search for a general G on d levels whose LCA colouring on 2^d vertices
has no monochromatic k-set.

Outer SAT: variables G[u][v] for ordered pairs u != v.  Clauses are added
lazily, one for each monochromatic k-set found for a candidate G.
Inner SAT: for a fixed G, find a k-set all of whose triples have colour b.
The colouring is invariant under XOR translation of vertices, so we may fix
vertex 0 in the inner search.
"""
import itertools
import random
import sys
import time
from pysat.card import CardEnc, EncType
from pysat.formula import CNF
from pysat.solvers import Glucose3


def var(u, v, d):
    return u * (d - 1) + (v if v < u else v - 1) + 1


def decode(model, d):
    mdict = {abs(l): l > 0 for l in model}
    G = [[0] * d for _ in range(d)]
    for u in range(d):
        for v in range(d):
            if u != v:
                G[u][v] = 1 if mdict.get(var(u, v, d), False) else 0
    return G


def find_mono_set(d, G, k, b, timeout_conflicts=None):
    N = 1 << d
    lev = [[0] * N for _ in range(N)]
    for x in range(N):
        for y in range(x + 1, N):
            lev[x][y] = (x ^ y).bit_length() - 1
    cnf = CNF()
    # fix vertex 0
    cnf.append([1])
    for x in range(N):
        for y in range(x + 1, N):
            u = lev[x][y]
            for z in range(y + 1, N):
                if G[u][lev[y][z]] != b:
                    cnf.append([-(x + 1), -(y + 1), -(z + 1)])
    card = CardEnc.atleast(lits=list(range(1, N + 1)), bound=k, top_id=N,
                           encoding=EncType.seqcounter)
    cnf.extend(card.clauses)
    with Glucose3(bootstrap_with=cnf.clauses) as solver:
        if timeout_conflicts is not None:
            solver.set_phases([])
        if solver.solve():
            model = solver.get_model()
            S = [v - 1 for v in model if 1 <= v <= N and model[v - 1] > 0]
            return S
    return None


def blocking_clause(d, G, S, k, b):
    """Clause: at least one triple of S must change away from colour b."""
    lits = set()
    for a in range(k):
        x = S[a]
        for bb in range(a + 1, k):
            y = S[bb]
            u = (x ^ y).bit_length() - 1
            for c in range(bb + 1, k):
                z = S[c]
                v = (y ^ z).bit_length() - 1
                # G[u][v] should become 1-b; for b=0 this is the positive
                # literal, for b=1 the negative literal.
                lits.add(var(u, v, d) if b == 0 else -var(u, v, d))
    return sorted(lits)


if __name__ == "__main__":
    d = int(sys.argv[1]) if len(sys.argv) > 1 else 7
    k = int(sys.argv[2]) if len(sys.argv) > 2 else 6
    limit = float(sys.argv[3]) if len(sys.argv) > 3 else 300.0
    seed = int(sys.argv[4]) if len(sys.argv) > 4 else 0
    print(f"CEGIS d={d} k={k} limit={limit}s seed={seed}")
    outer = CNF()
    for v in range(1, d * (d - 1) + 1):
        outer.append([v, -v])
    # start with the universal-vertex construction shifted? just random/false
    with Glucose3(bootstrap_with=outer.clauses) as solver:
        if seed:
            rng = random.Random(seed)
            solver.set_phases([v if rng.random() < 0.5 else -v
                               for v in range(1, d * (d - 1) + 1)])
        sets_path = f"cegis_sets_d{d}_k{k}_seed{seed}.txt"
        sets_out = open(sets_path, "w", encoding="utf-8")
        t0 = time.time()
        for it in range(10000):
            if not solver.solve():
                cert = CNF()
                for cl in outer.clauses:
                    cert.append(cl)
                path = f"cegis_unsat_d{d}_k{k}_seed{seed}.cnf"
                cert.to_file(path)
                print("outer UNSAT after", it,
                      "iterations; necessary-clause certificate saved to", path)
                break
            G = decode(solver.get_model(), d)
            found = False
            for b in (0, 1):
                S = find_mono_set(d, G, k, b)
                if S is not None:
                    found = True
                    T = sorted(S)[:k]
                    if it % 500 == 0:
                        print(f"iter {it}: mono {k}-set colour {b}: {T}")
                    sets_out.write(f"{int(b)} " + " ".join(map(str, T)) + "\n")
                    sets_out.flush()
                    cl = blocking_clause(d, G, T, k, b)
                    outer.append(cl)
                    solver.add_clause(cl)
                    break
            if not found:
                print("FOUND GOOD G after", it, "iterations")
                print("G =", G)
                break
            if it % 100 == 0:
                print(f"  {it} iterations, {time.time()-t0:.1f}s, "
                      f"{len(outer.clauses)} clauses", flush=True)
            if time.time() - t0 > limit:
                print("no result within limit")
                break
