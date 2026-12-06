"""Cross-term coverage escape.

Coverage and overlap are both measured on the full cross supports
J_{ij} = [x_i+x_j, x_i+x_j+M_i+M_j].  No self-interval coverage is required.
If full coverage with bounded max overlap is possible for large K, the
self-coverage obstruction is bypassed.
"""
import sys, math, random
from overlap_event import sweep


def evaluate(x, M, N, lo=2):
    K = len(x)
    ints = []
    for i in range(K):
        for j in range(i, K):
            a = x[i] + x[j]
            ints.append((a, a + M[i] + M[j]))
    unc, _, _ = sweep(ints, lo, N)
    ev = []
    for a, b in ints:
        if b < lo or a > N:
            continue
        a2 = max(a, lo); b2 = min(b, N)
        if b2 >= a2:
            ev.append((a2, 1)); ev.append((b2 + 1, -1))
    ev.sort()
    cur = 0; prev = lo; mx = 0; integ = 0; i = 0
    while i < len(ev):
        xx = ev[i][0]
        if xx > prev:
            mx = max(mx, cur)
            integ += cur * (xx - prev)
        while i < len(ev) and ev[i][0] == xx:
            cur += ev[i][1]; i += 1
        prev = xx
    return unc, mx, integ / max(1, N - lo + 1)


def search(M, N, seed=0, max_rounds=100, c=2.0, lo=2):
    rng = random.Random(seed)
    K = len(M)
    x = [0] + [rng.randrange(0, max(1, int(c * M[i]))) for i in range(1, K)]
    cur = evaluate(x, M, N, lo)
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
                    s = evaluate(x, M, N, lo)
                    if s < bestkey:
                        bestkey = s; bestv = val
            x[i] = bestv
            if bestv != base:
                improved = True
            cur = evaluate(x, M, N, lo)
        if not improved:
            break
    return x, cur


if __name__ == "__main__":
    for c in [1.0, 2.0, 4.0]:
        print(f"##### c={c}")
        for K in [8, 10, 12, 14, 16, 20]:
            M = [10 * (2 ** i) for i in range(K)]
            N = int(2.5 * M[-1])
            best = None
            for seed in range(6):
                x, s = search(M, N, seed=seed, max_rounds=80, c=c)
                if best is None or s < best[1]:
                    best = (x, s)
            print(f"K={K} Mmax={M[-1]} unc={best[1][0]:8d} maxov={best[1][1]:4d} "
                  f"avgov={best[1][2]:6.2f}", flush=True)
