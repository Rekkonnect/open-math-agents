"""Search for overlap<=C full-coverage configurations for C=2,3,4 at larger K.

If a fixed C works for all K, a diagonal compactness argument (normalized
offsets in a compact box) gives an infinite configuration with overlap <=C.
"""
import sys, math, random
import numpy as np


def evaluate(x, M, N, C):
    diff = np.zeros(N + 3, dtype=np.int32)
    K = len(x)
    for i in range(K):
        Mi = M[i]
        for j in range(i, K):
            L = 2 * min(Mi, M[j])
            a = x[i] + x[j]
            if a > N:
                continue
            b = a + L
            a2 = max(a, 0); b2 = min(b, N)
            if b2 >= a2:
                diff[a2] += 1
                diff[b2 + 1] -= 1
    cov = np.cumsum(diff[:N + 1])
    unc = int(np.count_nonzero(cov == 0))
    over = int(np.sum(np.maximum(cov - C, 0)))
    return unc, over, cov


def coordinate_descent(M, N, C, seed=0, max_rounds=120, x0=None):
    rng = random.Random(seed)
    K = len(M)
    if x0 is None:
        x = [0] + [rng.randrange(0, N // 2) for _ in range(K - 1)]
    else:
        x = list(x0)
        while len(x) < K:
            x.append(rng.randrange(0, N // 2))
    cur = evaluate(x, M, N, C)
    for rnd in range(max_rounds):
        improved = False
        for i in range(1, K):
            base = x[i]
            best_i = (cur[0], cur[1])
            best_val = base
            for step in [max(1, N // 50), max(1, N // 200), max(1, N // 1000), 10, 3, 1]:
                for delta in range(-5, 6):
                    if delta == 0:
                        continue
                    val = base + delta * step
                    if val < 0 or val > N:
                        continue
                    x[i] = val
                    s = evaluate(x, M, N, C)
                    if (s[0], s[1]) < best_i:
                        best_i = (s[0], s[1])
                        best_val = val
            x[i] = best_val
            if best_val != base:
                improved = True
            cur = evaluate(x, M, N, C)
            if cur[0] == 0 and cur[1] == 0:
                return x, cur
        if not improved:
            break
    return x, cur


if __name__ == "__main__":
    for C in [3, 4]:
        print(f"########## C={C}", flush=True)
        for K in [9, 10, 11, 12, 14]:
            M = [10 * (2 ** i) for i in range(K)]
            N = int(2.5 * M[-1])
            print(f"=== K={K} M_max={M[-1]} N={N}", flush=True)
            best = None
            for seed in range(10):
                x, s = coordinate_descent(M, N, C, seed=seed, max_rounds=100)
                key = (s[0], s[1])
                if best is None or key < (best[1][0], best[1][1]):
                    best = (x, s)
                print(f"  seed={seed} unc={s[0]} over={s[1]}", flush=True)
                if s[0] == 0 and s[1] == 0:
                    break
            print(f"BEST K={K} unc={best[1][0]} over={best[1][1]} x={best[0]}", flush=True)
