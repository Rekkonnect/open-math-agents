"""Correct finite-configuration search.

Coverage: self middle intervals [2x_i+m_i, 2x_i+2M_i-m_i] must cover [0,N].
Overlap: all cross supports [x_i+x_j, x_i+x_j+M_i+M_j] must have overlap <= C.
Offsets constrained to x_i <= c*M_i.
"""
import sys, math, random
import numpy as np


def evaluate(x, M, N, C, k):
    K = len(x)
    # coverage from self middle intervals
    dcov = np.zeros(N + 3, dtype=np.int32)
    # overlap from all cross supports
    dov = np.zeros(N + 3, dtype=np.int32)
    for i in range(K):
        mi = M[i] // k
        a = 2 * x[i] + mi
        b = 2 * x[i] + 2 * M[i] - mi
        if not (b < 0 or a > N):
            a2 = max(a, 0); b2 = min(b, N)
            if b2 >= a2:
                dcov[a2] += 1
                dcov[b2 + 1] -= 1
        for j in range(i, K):
            L = M[i] + M[j]
            a = x[i] + x[j]
            b = a + L
            if b < 0 or a > N:
                continue
            a2 = max(a, 0); b2 = min(b, N)
            if b2 >= a2:
                dov[a2] += 1
                dov[b2 + 1] -= 1
    cov = np.cumsum(dcov[:N + 1])
    ov = np.cumsum(dov[:N + 1])
    unc = int(np.count_nonzero(cov == 0))
    over = int(np.sum(np.maximum(ov - C, 0)))
    return unc, over, cov, ov


def search(M, N, C, c, k, seed=0, max_rounds=120):
    rng = random.Random(seed)
    K = len(M)
    x = [0] + [rng.randrange(0, max(1, int(c * M[i]))) for i in range(1, K)]
    cur = evaluate(x, M, N, C, k)
    for rnd in range(max_rounds):
        improved = False
        for i in range(1, K):
            hi = int(c * M[i])
            base = x[i]
            bestkey = (cur[0], cur[1])
            bestv = base
            for step in [max(1, hi // 20), max(1, hi // 100), 10, 3, 1]:
                for d in range(-3, 4):
                    if d == 0:
                        continue
                    val = base + d * step
                    if val < 0 or val > hi:
                        continue
                    x[i] = val
                    s = evaluate(x, M, N, C, k)
                    if (s[0], s[1]) < bestkey:
                        bestkey = (s[0], s[1]); bestv = val
            x[i] = bestv
            if bestv != base:
                improved = True
            cur = evaluate(x, M, N, C, k)
            if cur[0] == 0 and cur[1] == 0:
                return x, cur
        if not improved:
            break
    return x, cur


if __name__ == "__main__":
    k = 4
    for C in [20, 30, 50]:
        for c in [2, 4]:
            print(f"##### C={C} c={c}")
            for K in [8, 10, 12, 14]:
                M = [10 * (2 ** i) for i in range(K)]
                N = int(2.5 * M[-1])
                best = None
                for seed in range(8):
                    x, s = search(M, N, C, c, k, seed=seed, max_rounds=100)
                    if best is None or (s[0], s[1]) < (best[1][0], best[1][1]):
                        best = (x, s)
                    if s[0] == 0 and s[1] == 0:
                        break
                print(f"K={K} unc={best[1][0]} over={best[1][1]} x={best[0]}", flush=True)
