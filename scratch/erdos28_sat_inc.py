"""Incremental SAT search for the cap-7 interval threshold.

Builds the L=330 instance, solves it (SAT), then adds the clauses for
n=331, 332, ... one at a time and re-solves, reusing Cadical's learned
clauses.  The first UNSAT n is the threshold (monotonicity).
"""
import sys
import time

from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Cadical195

LMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 340
L0 = int(sys.argv[2]) if len(sys.argv) > 2 else 330


def main():
    t0 = time.time()
    pool = IDPool()
    x = {a: pool.id(("x", a)) for a in range(LMAX + 1)}
    pairs = {}
    for a in range(LMAX + 1):
        for b in range(a + 1, LMAX + 1):
            if a + b > LMAX:
                break
            pairs.setdefault(a + b, []).append((a, b, pool.id(("y", a, b))))

    clauses_by_n = {n: [] for n in range(LMAX + 1)}
    clauses_by_n[0].append([x[0]])
    for n, lst in pairs.items():
        for a, b, var in lst:
            clauses_by_n[n].append([-var, x[a]])
            clauses_by_n[n].append([-var, x[b]])
            clauses_by_n[n].append([-x[a], -x[b], var])

    top = pool.top
    for n, lst in pairs.items():
        lits = [var for _, _, var in lst]
        if len(lits) > 3:
            cnf = CardEnc.atmost(lits=lits, bound=3, top_id=top, encoding=EncType.seqcounter)
            clauses_by_n[n].extend(cnf.clauses)
            top = max(top, cnf.nv)

    for n in range(LMAX + 1):
        clause = []
        if n % 2 == 0:
            clause.append(x[n // 2])
        for a, b, var in pairs.get(n, []):
            clause.append(var)
        clauses_by_n[n].append(clause)

    s = Cadical195()
    for n in range(L0 + 1):
        for c in clauses_by_n[n]:
            s.add_clause(c)
    r = s.solve()
    print(f"L={L0}: {'SAT' if r else 'UNSAT'} ({time.time()-t0:.1f}s)", flush=True)
    if not r:
        return
    for L in range(L0 + 1, LMAX + 1):
        for c in clauses_by_n[L]:
            s.add_clause(c)
        t = time.time()
        r = s.solve()
        print(f"L={L}: {'SAT' if r else 'UNSAT'} ({time.time()-t:.1f}s, total {time.time()-t0:.1f}s)", flush=True)
        if not r:
            print("THRESHOLD: first UNSAT at", L, flush=True)
            break
        # print a witness for the record
        m = s.get_model()
        S = [a for a in range(L + 1) if m[x[a] - 1] > 0]
        print(f"  size {len(S)}: {S}", flush=True)
    s.delete()


if __name__ == "__main__":
    main()
