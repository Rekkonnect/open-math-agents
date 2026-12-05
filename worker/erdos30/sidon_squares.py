import sys, time
from z3 import Bool, If, And, Optimize, PbLe, Sum, sat

def max_sidon(N, timeout_ms=10000):
    opt = Optimize()
    opt.set("timeout", timeout_ms)
    x = [None] + [Bool(f"x{i}") for i in range(1, N+1)]
    pairs_by_sum = {}
    for a in range(1, N+1):
        for b in range(a, N+1):
            pairs_by_sum.setdefault(a+b, []).append((a,b))
    for s, pairs in pairs_by_sum.items():
        terms = []
        for a,b in pairs:
            terms.append((1, x[a]) if a == b else (1, And(x[a], x[b])))
        opt.add(PbLe(terms, 1))
    opt.maximize(Sum([If(x[i], 1, 0) for i in range(1, N+1)]))
    r = opt.check()
    if r != sat:
        return None, []
    m = opt.model()
    A = [i for i in range(1, N+1) if m.evaluate(x[i], model_completion=True)]
    return len(A), A

if __name__ == "__main__":
    lo = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    hi = int(sys.argv[2]) if len(sys.argv) > 2 else 12
    for m in range(lo, hi+1):
        N = m*m
        t = time.time()
        k, A = max_sidon(N)
        print(f"m={m:3d} N={N:5d} h={k} h-m={None if k is None else k-m} time={time.time()-t:.2f}s A={A}", flush=True)
