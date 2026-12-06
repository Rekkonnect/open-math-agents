"""Minimal achievable cross-support overlap for the correct finite
configuration, as a function of K.

Coverage: self middle intervals on [2,N].
Overlap: all cross supports [x_i+x_j, x_i+x_j+M_i+M_j].
Offsets: 0 <= x_i <= 2 M_i.
Objective: lexicographic (uncovered length, max overlap).
"""
import sys, math, random
from overlap_event import sweep


def evaluate(x, M, N, k, lo=2):
    K = len(x)
    covints = []
    ovints = []
    for i in range(K):
        mi = M[i] // k
        covints.append((2 * x[i] + mi, 2 * x[i] + 2 * M[i] - mi))
        for j in range(i, K):
            a = x[i] + x[j]
            ovints.append((a, a + M[i] + M[j]))
    unc, _, _ = sweep(covints, lo, N)
    # max overlap via events
    ev = []
    for a, b in ovints:
        if b < lo or a > N:
            continue
        a2 = max(a, lo); b2 = min(b, N)
        if b2 >= a2:
            ev.append((a2, 1)); ev.append((b2 + 1, -1))
    ev.sort()
    cur = 0; prev = lo; mx = 0; i = 0
    while i < len(ev):
        xx = ev[i][0]
        if xx > prev:
            mx = max(mx, cur)
        while i < len(ev) and ev[i][0] == xx:
            cur += ev[i][1]; i += 1
        prev = xx
    return unc, mx


def search(M, N, k, seed=0, max_rounds=120, c=2.0, lo=2):
    rng = random.Random(seed)
    K = len(M)
    x = [0] + [rng.randrange(0, max(1, int(c * M[i]))) for i in range(1, K)]
    cur = evaluate(x, M, N, k, lo)
    for rnd in range(max_rounds):
        improved = False
        for i in range(1, K):
            hi = int(c * M[i])
            base = x[i]
            bestkey = cur
            bestv = base
            for step in [max(1, hi // 20), max(1, hi // 100), 10, 3, 1]:
                for d in range(-3, 4):
                    if d == 0:
                        continue
                    val = base + d * step
                    if val < 0 or val > hi:
                        continue
                    x[i] = val
                    s = evaluate(x, M, N, k, lo)
                    if s < bestkey:
                        bestkey = s; bestv = val
            x[i] = bestv
            if bestv != base:
                improved = True
            cur = evaluate(x, M, N, k, lo)
        if not improved:
            break
    return x, cur


if __name__ == "__main__":
    k = 4
    for K in [14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 36, 40]:
        M = [10 * (2 ** i) for i in range(K)]
        N = int(2.5 * M[-1])
        best = None
        for seed in range(6):
            x, s = search(M, N, k, seed=seed, max_rounds=80)
            if best is None or s < best[1]:
                best = (x, s)
        print(f"K={K} unc={best[1][0]} min_max_overlap={best[1][1]}", flush=True)
        print(f"  x={best[0]}", flush=True)
