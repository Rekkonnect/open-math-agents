"""Cap-8 interval covers with an extreme Abel-mean constraint (F7).

Variables x_a (a in S), y_ab = x_a AND x_b for a<b, a+b<=L.
Cap 8:  2*sum_{a<b,a+b=n} y + x_{n/2}[n even] <= 8.
Cover:  sum y + x_{n/2}[n even] >= 1.
Mean:   mu_L = (1-e^{-2/L}) * sum_{n<=L} e^{-2n/L} r(n),
        with r(n)=2*sum y + x_{n/2}[n even].
Low branch:  mu_L <= 2.49.
High branch: mu_L >= 6.43.

The weights are scaled to integers; the thresholds use a small margin so the
rounding is safe for exploration.

Usage: python erdos28_cpsat_mean.py L low|high [time_limit] [workers]
"""
import math
import sys
import time

from ortools.sat.python import cp_model


def solve(L, branch, time_limit=600, workers=16, scale=10**9):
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

    # integer weights for the Abel mean
    norm = 1 - math.exp(-2 / L)
    w = [int(round(scale * norm * math.exp(-2 * n / L))) for n in range(L + 1)]

    mean_terms = []
    for n in range(L + 1):
        diag = x[n // 2] if n % 2 == 0 else None
        # coverage
        if diag is None:
            model.AddBoolOr(pairs.get(n, []))
            model.Add(2 * sum(pairs.get(n, [])) <= 8)
        else:
            model.AddBoolOr([diag] + pairs.get(n, []))
            model.Add(2 * sum(pairs.get(n, [])) + diag <= 8)
        # mean contribution w_n * r(n)
        terms = [w[n] * 2 * yv for yv in pairs.get(n, [])]
        if diag is not None:
            terms.append(w[n] * diag)
        mean_terms.extend(terms)

    total = sum(mean_terms)
    if branch == "low":
        model.Add(total <= int(2.49 * scale))
    else:
        model.Add(total >= int(6.43 * scale))

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = workers
    status = solver.Solve(model)
    dt = time.time() - t0
    name = solver.StatusName(status)
    print(f"L={L} branch={branch}: vars={len(model.Proto().variables)} "
          f"status={name} ({dt:.1f}s)", flush=True)
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        S = [a for a in range(L + 1) if solver.Value(x[a])]
        r = [0] * (L + 1)
        for a in S:
            for b in S:
                if a + b <= L:
                    r[a + b] += 1
        mu = (1 - math.exp(-2 / L)) * sum(r[n] * math.exp(-2 * n / L)
                                           for n in range(L + 1))
        print(f"  witness size={len(S)} mu={mu:.4f} maxr={max(r)} "
              f"last={S[-3:]}", flush=True)
        return S
    return None


if __name__ == "__main__":
    L = int(sys.argv[1])
    branch = sys.argv[2]
    tl = int(sys.argv[3]) if len(sys.argv) > 3 else 600
    wk = int(sys.argv[4]) if len(sys.argv) > 4 else 16
    solve(L, branch, tl, wk)
