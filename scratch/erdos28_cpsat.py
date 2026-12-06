"""CP-SAT (OR-Tools) model of the cap-7 interval cover.

x_a in S; y_ab = x_a AND x_b for a<b, a+b<=L.  Coverage: for each n, either
the diagonal x_{n/2} or one off-diagonal pair; cap: at most 3 off-diagonal
pairs per n.  Feasibility only.

Usage: python erdos28_cpsat.py L [time_limit] [workers]
"""
import sys
import time

from ortools.sat.python import cp_model


def solve(L, time_limit=900, workers=8):
    t0 = time.time()
    model = cp_model.CpModel()
    x = [model.NewBoolVar(f"x{a}") for a in range(L + 1)]
    pairs = {}
    for a in range(L + 1):
        for b in range(a + 1, L + 1):
            if a + b > L:
                break
            y = model.NewBoolVar(f"y{a}_{b}")
            model.AddMultiplicationEquality(y, [x[a], x[b]])
            pairs.setdefault(a + b, []).append(y)
    model.Add(x[0] == 1)
    for n in range(L + 1):
        lits = list(pairs.get(n, []))
        if n % 2 == 0:
            lits.append(x[n // 2])
        model.AddBoolOr(lits)
        if len(pairs.get(n, [])) > 3:
            model.Add(sum(pairs[n]) <= 3)
    print(f"L={L}: vars={len(model.Proto().variables)} build={time.time()-t0:.1f}s", flush=True)
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = workers
    status = solver.Solve(model)
    dt = time.time() - t0
    print("status", solver.StatusName(status), f"({dt:.1f}s)", flush=True)
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        S = [a for a in range(L + 1) if solver.Value(x[a])]
        print("witness size", len(S), "last", S[-5:], flush=True)
    return status


if __name__ == "__main__":
    L = int(sys.argv[1])
    tl = int(sys.argv[2]) if len(sys.argv) > 2 else 900
    wk = int(sys.argv[3]) if len(sys.argv) > 3 else 8
    solve(L, tl, wk)
