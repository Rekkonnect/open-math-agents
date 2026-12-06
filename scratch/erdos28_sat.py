"""SAT encoding of the finite cap-7 interval-cover problem.

Variables x_a: a in S.  Variables y_{a,b} for a<b, a+b<=L:
y <-> x_a and x_b.  For each n<=L, at most 3 off-diagonal unordered pairs
sum to n (4 would give 8 ordered representations > 7); the diagonal (n/2,n/2)
adds 1 and is allowed.  Coverage: for each n, either the diagonal x_{n/2}
(n even) or at least one off-diagonal pair is true.

Usage: python erdos28_sat.py L [timeout_seconds]
"""
import sys
import threading
import time

from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Cadical195, Glucose4


def build(L):
    pool = IDPool()
    x = {a: pool.id(("x", a)) for a in range(L + 1)}
    pairs = {}  # n -> list of (a,b,var)
    for a in range(L + 1):
        for b in range(a + 1, L + 1):
            if a + b > L:
                break
            var = pool.id(("y", a, b))
            pairs.setdefault(a + b, []).append((a, b, var))

    clauses = []
    clauses.append([x[0]])
    for n, lst in pairs.items():
        for a, b, var in lst:
            clauses.append([-var, x[a]])
            clauses.append([-var, x[b]])
            clauses.append([-x[a], -x[b], var])

    # cardinality at most 3 per n over the off-diagonal y variables
    top = pool.top
    for n, lst in pairs.items():
        lits = [var for _, _, var in lst]
        if len(lits) <= 3:
            continue
        cnf = CardEnc.atmost(lits=lits, bound=3, top_id=top, encoding=EncType.seqcounter)
        clauses.extend(cnf.clauses)
        top = max(top, cnf.nv)

    # coverage
    for n in range(L + 1):
        clause = []
        if n % 2 == 0 and n // 2 <= L:
            clause.append(x[n // 2])
        for a, b, var in pairs.get(n, []):
            clause.append(var)
        clauses.append(clause)

    return pool, x, pairs, clauses, top


def solve(L, timeout=1800, solver_name="cadical"):
    t0 = time.time()
    pool, x, pairs, clauses, top = build(L)
    print(f"L={L}: vars={top} pairs={sum(len(v) for v in pairs.values())} clauses={len(clauses)} "
          f"build={time.time()-t0:.1f}s", flush=True)
    Solver = Cadical195 if solver_name == "cadical" else Glucose4
    with Solver(bootstrap_with=clauses) as s:
        timer = threading.Timer(max(1, timeout), s.interrupt)
        timer.daemon = True
        timer.start()
        try:
            ok = s.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
        dt = time.time() - t0
        if ok is None:
            print(f"L={L}: TIMEOUT after {dt:.1f}s", flush=True)
            return None
        if not ok:
            print(f"L={L}: UNSAT ({dt:.1f}s)", flush=True)
            return False
        model = s.get_model()
        S = [a for a in range(L + 1) if model[x[a] - 1] > 0]
        print(f"L={L}: SAT size={len(S)} ({dt:.1f}s)", flush=True)
        print("S =", S, flush=True)
        return S


if __name__ == "__main__":
    L = int(sys.argv[1])
    timeout = int(sys.argv[2]) if len(sys.argv) > 2 else 1800
    solve(L, timeout)
