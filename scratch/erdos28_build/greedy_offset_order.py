"""Nested greedy in offset order: keep all previous offsets fixed, add a new
packet with an adaptively chosen scale M_new and offset x_new > previous max,
covering [0, 2.5*M_new] with overlap <= C.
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


def try_extend(M, x, C=3, ratio_max=2.5, seed=0, trials=2000):
    rng = random.Random(seed)
    Mmax = M[-1]
    xmax = max(x)
    best = None
    # scan new scale and offset
    for scale in [1.25, 1.5, 1.75, 2.0, 2.25, 2.5]:
        Mnew = int(Mmax * scale)
        N = int(ratio_max * Mnew)
        # candidate offsets: near the old frontier and random
        cands = list(range(max(0, xmax - Mnew // 2), N + 1, max(1, N // 150)))
        cands += [rng.randrange(max(0, xmax - Mnew // 2), N + 1) for _ in range(150)]
        for xnew in cands:
            Mn = M + [Mnew]; xn = x + [xnew]
            s = evaluate(xn, Mn, N, C)
            key = (s[0], s[1])
            if best is None or key < best[0]:
                best = (key, Mnew, xnew, N)
            if key == (0, 0):
                return Mn, xn, N, s
    return None


if __name__ == "__main__":
    for C in [2, 3]:
        print(f"###### C={C}")
        M = [10]; x = [0]
        N = 25
        print(f"start M={M} x={x} N={N}")
        ok = True
        for step in range(1, 11):
            res = try_extend(M, x, C=C, seed=step)
            if res is None:
                print(f"step {step}: FAILED")
                ok = False
                break
            Mn, xn, Nn, s = res
            M, x, N = Mn, xn, Nn
            print(f"step {step}: M_new={M[-1]} x_new={x[-1]} N={N} unc={s[0]} over={s[1]}", flush=True)
            if s[0] != 0 or s[1] != 0:
                print("  not perfect, stopping")
                ok = False
                break
        print("OK" if ok else "STOP", "M", M, "x", x)
