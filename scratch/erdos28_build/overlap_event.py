"""Event-sweep search for the correct finite configurations.

Coverage: self middle intervals [2x_i+m_i, 2x_i+2M_i-m_i] on [2,N].
Overlap: all cross supports [x_i+x_j, x_i+x_j+M_i+M_j], max <= C.
Offsets: 0 <= x_i <= c*M_i.

The event sweep is O(K^2 log K), independent of N, so K up to 30 is fast.
"""
import sys, math, random


def sweep(intervals, lo, hi):
    """Return (uncovered_length, max_overlap, overflow_length_above_C, C) for
    intervals clipped to [lo,hi].  intervals is a list of (a,b)."""
    ev = []
    for a, b in intervals:
        if b < lo or a > hi:
            continue
        a2 = max(a, lo); b2 = min(b, hi)
        if b2 >= a2:
            ev.append((a2, 1)); ev.append((b2 + 1, -1))
    if not ev:
        return hi - lo + 1, 0, 0
    ev.sort()
    cur = 0
    prev = lo
    unc = 0
    mx = 0
    over_len = 0
    i = 0
    # handle events at the same coordinate
    while i < len(ev):
        x = ev[i][0]
        if x > prev:
            if cur == 0:
                unc += x - prev
            mx = max(mx, cur)
        while i < len(ev) and ev[i][0] == x:
            cur += ev[i][1]
            i += 1
        prev = x
    return unc, mx, 0


def evaluate(x, M, N, C, k, lo=2):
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
    # overlap sweep with max and overflow length
    ev = []
    for a, b in ovints:
        if b < lo or a > N:
            continue
        a2 = max(a, lo); b2 = min(b, N)
        if b2 >= a2:
            ev.append((a2, 1)); ev.append((b2 + 1, -1))
    ev.sort()
    cur = 0; prev = lo; mx = 0; over = 0; i = 0
    while i < len(ev):
        xx = ev[i][0]
        if xx > prev:
            mx = max(mx, cur)
            if cur > C:
                over += (xx - prev) * (cur - C)
        while i < len(ev) and ev[i][0] == xx:
            cur += ev[i][1]; i += 1
        prev = xx
    return unc, mx, over


def search(M, N, C, c, k, seed=0, max_rounds=150, lo=2):
    rng = random.Random(seed)
    K = len(M)
    x = [0] + [rng.randrange(0, max(1, int(c * M[i]))) for i in range(1, K)]
    cur = evaluate(x, M, N, C, k, lo)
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
                    s = evaluate(x, M, N, C, k, lo)
                    if s < bestkey:
                        bestkey = s; bestv = val
            x[i] = bestv
            if bestv != base:
                improved = True
            cur = evaluate(x, M, N, C, k, lo)
            if cur[0] == 0 and cur[2] == 0:
                return x, cur
        if not improved:
            break
    return x, cur


if __name__ == "__main__":
    k = 4
    for C in [30, 50, 80]:
        for c in [2.0]:
            print(f"##### C={C} c={c}", flush=True)
            for K in [14, 16, 18, 20, 24, 28]:
                M = [10 * (2 ** i) for i in range(K)]
                N = int(2.5 * M[-1])
                best = None
                for seed in range(10):
                    x, s = search(M, N, C, c, k, seed=seed, max_rounds=80)
                    if best is None or s < best[1]:
                        best = (x, s)
                    if s[0] == 0 and s[2] == 0:
                        break
                print(f"K={K} unc={best[1][0]} maxov={best[1][1]} overlen={best[1][2]}", flush=True)
                print(f"  x={best[0]}", flush=True)
