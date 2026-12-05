import sys
from z3 import Bool, If, And, Optimize, PbLe, Sum, sat

def max_sidon(N):
    opt = Optimize()
    x = [None] + [Bool(f"x{i}") for i in range(1, N+1)]
    # For every sum s, at most one unordered pair {a,b}, a<=b, with a+b=s,
    # may be fully selected.
    pairs_by_sum = {}
    for a in range(1, N+1):
        for b in range(a, N+1):
            s = a + b
            if s > 2*N:
                continue
            pairs_by_sum.setdefault(s, []).append((a,b))
    for s, pairs in pairs_by_sum.items():
        terms = []
        for a,b in pairs:
            if a == b:
                terms.append((1, x[a]))
            else:
                terms.append((1, And(x[a], x[b])))
        opt.add(PbLe(terms, 1))
    opt.maximize(Sum([If(x[i], 1, 0) for i in range(1, N+1)]))
    if opt.check() != sat:
        raise RuntimeError("unexpected")
    m = opt.model()
    A = [i for i in range(1, N+1) if m.evaluate(x[i], model_completion=True)]
    return len(A), A

if __name__ == "__main__":
    limit = int(sys.argv[1]) if len(sys.argv) > 1 else 100
    for N in range(1, limit+1):
        k, A = max_sidon(N)
        import math
        sq = math.isqrt(N)
        if N == sq*sq:
            print(f"N={N:4d} h={k:3d} floor_sqrt={sq:3d} h-sqrt={k-sq:3d}  A={A}", flush=True)
