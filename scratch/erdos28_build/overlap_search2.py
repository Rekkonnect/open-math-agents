"""Stronger search for overlap<=2 full-coverage packet configurations.

Coordinate descent over offsets, with exhaustive window moves and random
restarts.  We report the best (uncovered, overflow) for K=4..9.
"""
import sys, math, random
import numpy as np


def make_intervals(x, M):
    out = []
    K = len(M)
    for i in range(K):
        for j in range(i, K):
            L = 2 * min(M[i], M[j])
            a = x[i] + x[j]
            out.append((a, a + L))
    return out


def evaluate(x, M, N, C):
    diff = np.zeros(N + 3, dtype=np.int32)
    for a, b in make_intervals(x, M):
        if b < 0 or a > N:
            continue
        a2 = max(a, 0); b2 = min(b, N)
        if b2 >= a2:
            diff[a2] += 1
            diff[b2 + 1] -= 1
    cov = np.cumsum(diff[:N + 1])
    unc = int(np.count_nonzero(cov == 0))
    over = int(np.sum(np.maximum(cov - C, 0)))
    over2 = int(np.sum(np.maximum(cov - C, 0) ** 2))
    return unc, over, over2, cov


def coordinate_descent(M, N, C=2, seed=0, restarts=1, max_rounds=200):
    rng = random.Random(seed)
    K = len(M)
    best = None
    for r in range(restarts):
        if r == 0:
            x = [0] + [rng.randrange(0, N // 2) for _ in range(K - 1)]
        else:
            x = [0] + [rng.randrange(0, N // 2) for _ in range(K - 1)]
        cur = evaluate(x, M, N, C)
        for rnd in range(max_rounds):
            improved = False
            for i in range(1, K):
                base = x[i]
                best_i = (cur[0], cur[1], cur[2])
                best_val = base
                # window search, coarse then fine
                for step in [50, 20, 10, 5, 2, 1]:
                    for delta in range(-5, 6):
                        if delta == 0:
                            continue
                        val = base + delta * step
                        if val < 0 or val > N:
                            continue
                        x[i] = val
                        s = evaluate(x, M, N, C)
                        if (s[0], s[1], s[2]) < best_i:
                            best_i = (s[0], s[1], s[2])
                            best_val = val
                x[i] = best_val
                if best_val != base:
                    improved = True
                cur = evaluate(x, M, N, C)
                if cur[0] == 0 and cur[1] == 0:
                    return x, cur
            if not improved:
                break
        if best is None or (cur[0], cur[1], cur[2]) < (best[1][0], best[1][1], best[1][2]):
            best = (x, cur)
    return best


if __name__ == "__main__":
    random.seed(2)
    for K in range(4, 10):
        M = [10 * (2 ** i) for i in range(K)]
        N = int(2.5 * M[-1])
        print(f"=== K={K} M={M} N={N}", flush=True)
        bx = None; bs = None
        for seed in range(12):
            x, s = coordinate_descent(M, N, C=2, seed=seed, restarts=1, max_rounds=80)
            if bs is None or (s[0], s[1], s[2]) < (bs[0], bs[1], bs[2]):
                bx, bs = x, s
            print(f" seed={seed} unc={s[0]} over={s[1]} over2={s[2]} x={x}", flush=True)
            if s[0] == 0 and s[1] == 0:
                break
        print("BEST", bs[:3], "x", bx, flush=True)
