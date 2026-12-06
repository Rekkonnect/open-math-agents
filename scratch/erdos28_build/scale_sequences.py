"""Door A: non-geometric scale sequences.

For a given scale list M and range N, search offsets x_i in [0,2M_i] to
minimize (uncovered self-middle length, max cross-support overlap).
Sequences tested: geometric ratios, super-exponential, quadratic, Beatty,
clustered/duplicated scales, and jittered geometric.
"""
import sys, math, random
from overlap_event import sweep


def evaluate(x, M, N, k=4, lo=2):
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
    ev = []
    for a, b in ovints:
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
    avg = integ / max(1, N - lo + 1)
    return unc, mx, avg


def search(M, N, k=4, seed=0, max_rounds=100, c=2.0, lo=2):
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


def sequences(K):
    out = {}
    out["geom1.1"] = [int(10 * 1.1 ** i) for i in range(K)]
    out["geom1.2"] = [int(10 * 1.2 ** i) for i in range(K)]
    out["geom1.5"] = [int(10 * 1.5 ** i) for i in range(K)]
    out["geom1.9"] = [int(10 * 1.9 ** i) for i in range(K)]
    out["quadratic"] = [10 * (i + 1) ** 2 for i in range(K)]
    out["beatty_phi"] = [int(10 * ((1 + 5 ** 0.5) / 2) ** i) for i in range(K)]
    out["clustered"] = [10 * (2 ** (i // 2)) for i in range(K)]
    out["superexp"] = [2 ** (2 ** i) for i in range(1, K + 1)]
    rng = random.Random(7)
    out["jitter1.5"] = [max(1, int(10 * 1.5 ** i * rng.uniform(0.8, 1.2))) for i in range(K)]
    return out


if __name__ == "__main__":
    for K in [8, 10, 12]:
        print(f"########## K={K}")
        seqs = sequences(K)
        for name, M in seqs.items():
            # strict increasing for the event sweep? duplicates are fine
            M = sorted(M)
            N = int(2.5 * M[-1])
            best = None
            for seed in range(6):
                x, s = search(M, N, seed=seed, max_rounds=70)
                if best is None or s < best[1]:
                    best = (x, s)
            print(f"{name:12s} M_max={M[-1]:12d} unc={best[1][0]:8d} "
                  f"minmaxov={best[1][1]:4d} avgov={best[1][2]:.2f}", flush=True)
