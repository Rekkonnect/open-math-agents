"""Decreasing-scale greedy: place the largest packet first, then fill gaps with
smaller packets.  Target [0,N] with overlap <=2.

If this succeeds for many scales, the limit gives a fixed-range multiscale
tiling; repeating at increasing N is the remaining gluing step.
"""
import sys, math, random
import numpy as np


def evaluate(x, M, N, C=2):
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


def greedy_decreasing(N, K, C=2, seed=0):
    # scales descending: N/2, N/4, ..., N/2^K
    M = [max(1, N // (2 ** (i + 1))) for i in range(K)]
    rng = random.Random(seed)
    x = []
    for idx, Mi in enumerate(M):
        # candidate offsets
        cands = list(range(0, N + 1, max(1, N // 300)))
        cands += [rng.randrange(0, N + 1) for _ in range(300)]
        best = None
        for xv in cands:
            x.append(xv)
            s = evaluate(x, M, N, C)
            x.pop()
            key = (s[0], s[1])
            if best is None or key < best[0]:
                best = (key, xv)
        x.append(best[1])
        s = evaluate(x, M, N, C)
        print(f"idx={idx} M={Mi} x={best[1]} unc={s[0]} over={s[1]}", flush=True)
        if s[0] != 0 or s[1] != 0:
            # local refine the new offset and the previous few
            for rnd in range(20):
                improved = False
                for ii in range(max(0, idx - 2), idx + 1):
                    base = x[ii]
                    bestv = base
                    bestkey = (s[0], s[1])
                    for step in [N // 100, N // 400, 10, 3, 1]:
                        for d in range(-4, 5):
                            if d == 0:
                                continue
                            val = base + d * step
                            if val < 0 or val > N:
                                continue
                            x[ii] = val
                            ss = evaluate(x, M, N, C)
                            if (ss[0], ss[1]) < bestkey:
                                bestkey = (ss[0], ss[1]); bestv = val
                    x[ii] = bestv
                    s = evaluate(x, M, N, C)
                    if bestv != base:
                        improved = True
                if not improved:
                    break
            print(f"   refined unc={s[0]} over={s[1]}", flush=True)
    return M, x, evaluate(x, M, N, C)


if __name__ == "__main__":
    for N in [1600, 3200, 6400]:
        for seed in range(2):
            print(f"=== N={N} seed={seed}", flush=True)
            M, x, s = greedy_decreasing(N, 10, C=2, seed=seed)
            print("FINAL", N, s[0], s[1], "M", M, "x", x, flush=True)
