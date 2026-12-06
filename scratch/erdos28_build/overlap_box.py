"""Constrained overlap search: offsets x_i must lie in [0, c*M_i].

If no full-coverage overlap-C configuration exists with c fixed, the offsets
must grow with the largest scale -- a precise obstruction to a nested
self-similar tiling.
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


def search_box(M, N, C, c, seed=0, max_rounds=80):
    rng = random.Random(seed)
    K = len(M)
    x = [0] + [rng.randrange(0, max(1, int(c * M[i]))) for i in range(1, K)]
    cur = evaluate(x, M, N, C)
    for rnd in range(max_rounds):
        improved = False
        for i in range(1, K):
            hi = int(c * M[i])
            base = x[i]
            best_i = (cur[0], cur[1])
            best_val = base
            for step in [max(1, hi // 20), max(1, hi // 100), 10, 3, 1]:
                for delta in range(-3, 4):
                    if delta == 0:
                        continue
                    val = base + delta * step
                    if val < 0 or val > hi:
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
    for C in [3]:
        for c in [1.5, 2.0, 4.0, 8.0]:
            print(f"##### C={C} box c={c}")
            for K in [6, 8, 10]:
                M = [10 * (2 ** i) for i in range(K)]
                N = int(2.5 * M[-1])
                best = None
                for seed in range(6):
                    x, s = search_box(M, N, C, c, seed=seed)
                    if best is None or (s[0], s[1]) < (best[1][0], best[1][1]):
                        best = (x, s)
                print(f"K={K} best unc={best[1][0]} over={best[1][1]} x={best[0]}", flush=True)
