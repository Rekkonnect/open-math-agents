"""Search for packet offsets x_i such that the pair intervals
   I_{ij} = [x_i+x_j, x_i+x_j + 2*M_i]  (i<=j, M_i<=M_j)
cover [0,N] with global overlap at most C.

Uses simulated annealing on integer offsets.  If a configuration is found,
we record it and test scaling.
"""
import sys, math, random
import numpy as np


def intervals(x, M):
    out = []
    K = len(M)
    for i in range(K):
        for j in range(i, K):
            L = 2 * min(M[i], M[j])
            a = x[i] + x[j]
            out.append((a, a + L))
    return out


def score(x, M, N, C):
    diff = np.zeros(N + 2, dtype=np.int32)
    for a, b in intervals(x, M):
        if b < 0 or a > N:
            continue
        a = max(a, 0); b = min(b, N)
        if b >= a:
            diff[a] += 1
            diff[b + 1] -= 1
    cov = np.cumsum(diff[:N + 1])
    unc = int(np.count_nonzero(cov == 0))
    over = int(np.sum(np.maximum(cov - C, 0) ** 2))
    # penalty for exceeding C
    return unc * 100 + over, unc, over, cov


def anneal(M, N, C=2, steps=200000, seed=0, x0=None):
    rng = random.Random(seed)
    K = len(M)
    if x0 is None:
        x = [rng.randrange(0, N // 2) for _ in range(K)]
        x[0] = 0
    else:
        x = list(x0)
    best = score(x, M, N, C)
    bx = list(x)
    T = 5.0
    for t in range(steps):
        i = rng.randrange(K)
        if i == 0:
            continue
        step = rng.choice([-1, 1, -2, 2, -5, 5, -10, 10, -25, 25])
        old = x[i]
        x[i] = max(0, min(N, old + step))
        s = score(x, M, N, C)
        if s[0] <= best[0] or rng.random() < math.exp(-(s[0] - best[0]) / max(T, 1e-9)):
            if s[0] < best[0]:
                best = s
                bx = list(x)
                if best[0] == 0:
                    return bx, best
        else:
            x[i] = old
        T *= 0.99995
        if T < 0.05:
            T = 0.05
    return bx, best


if __name__ == "__main__":
    random.seed(1)
    configs = [
        ([10, 20, 40, 80], 400),
        ([10, 20, 40, 80, 160], 800),
        ([10, 20, 40, 80, 160, 320], 1600),
        ([10, 20, 40, 80, 160, 320, 640], 3200),
    ]
    for M, N in configs:
        print(f"=== M={M} N={N} C=2", flush=True)
        best_global = None
        for seed in range(8):
            x, s = anneal(M, N, C=2, steps=60000, seed=seed)
            if best_global is None or s[0] < best_global[1][0]:
                best_global = (x, s)
            print(f" seed={seed} score={s[0]} unc={s[1]} over={s[2]} x={x}", flush=True)
            if s[0] == 0:
                break
        print("BEST", best_global[1][:3], "x", best_global[0], flush=True)
