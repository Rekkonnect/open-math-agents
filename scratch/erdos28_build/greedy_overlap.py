"""Greedy nested extension of the overlap<=2 interval configuration.

We fix offsets for scales 0..K-1 and choose offsets for the new scale(s) to
cover [0, N_K] with overlap <=2.  If this succeeds for K up to 15+, the limit
gives an infinite support-cover with overlap <=2.
"""
import sys, math, random
import numpy as np


def evaluate(x, M, N, C=2):
    diff = np.zeros(N + 3, dtype=np.int32)
    K = len(M)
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


def greedy(Kmax, base=10, ratio=2, nmul=2.5, C=2, seed=0):
    rng = random.Random(seed)
    M = [base]
    x = [0]
    for K in range(1, Kmax):
        M.append(M[-1] * ratio)
        N = int(nmul * M[-1])
        # candidate offsets for the new packet, plus optional previous tweaks
        best = None
        # coarse grid + random
        cands = list(range(0, N + 1, max(1, N // 200)))
        cands += [rng.randrange(0, N + 1) for _ in range(300)]
        for xk in cands:
            x.append(xk)
            s = evaluate(x, M, N, C)
            x.pop()
            key = (s[0], s[1])
            if best is None or key < best[0]:
                best = (key, xk)
            if key == (0, 0):
                break
        x.append(best[1])
        s = evaluate(x, M, N, C)
        print(f"K={K} M={M[-1]} N={N} xnew={best[1]} unc={s[0]} over={s[1]}", flush=True)
        if s[0] != 0 or s[1] != 0:
            # try a local 2D refinement of the last two offsets
            improved = True
            rounds = 0
            while improved and rounds < 30:
                improved = False
                rounds += 1
                for idx in [K, K - 1]:
                    baseval = x[idx]
                    bestv = baseval
                    bestkey = (s[0], s[1])
                    for step in [max(1, N // 100), max(1, N // 400), 10, 3, 1]:
                        for d in range(-4, 5):
                            if d == 0:
                                continue
                            val = baseval + d * step
                            if val < 0 or val > N:
                                continue
                            x[idx] = val
                            ss = evaluate(x, M, N, C)
                            if (ss[0], ss[1]) < bestkey:
                                bestkey = (ss[0], ss[1])
                                bestv = val
                    x[idx] = bestv
                    s = evaluate(x, M, N, C)
                    if bestv != baseval:
                        improved = True
            print(f"   refined unc={s[0]} over={s[1]}", flush=True)
        if s[0] != 0 or s[1] != 0:
            print("   FAILED at K", K, "x", x, flush=True)
            return M, x, False
    return M, x, True


if __name__ == "__main__":
    for seed in range(3):
        print("SEED", seed, flush=True)
        M, x, ok = greedy(14, seed=seed)
        print("ok", ok, "x", x, flush=True)
