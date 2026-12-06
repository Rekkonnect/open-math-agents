"""Full-range exact (FFT) representation and coverage for the scale-tiling construction."""
import sys, math, gc
sys.path.insert(0, "scratch/erdos28_build")
import numpy as np
from scipy.signal import fftconvolve
from bhalla_block import bhalla_block, is_prime


def packet(p, k):
    A, _ = bhalla_block(p)
    m = 2 * p * p
    Q = np.array(sorted({a + j * m for j in range(k) for a in A}), dtype=np.int64)
    return Q, m


def next_prime_ratio(p, target):
    q = int(math.ceil(target * p))
    while not is_prime(q):
        q += 1
    return q


def full_reps(k, primes, J):
    packs = []
    Ms = []
    for p in primes[:J + 1]:
        Q, m = packet(p, k)
        M = k * m
        packs.append((Q, M))
        Ms.append(M)
    N = 4 * Ms[J]
    r = np.zeros(N + 1, dtype=np.int64)
    for i in range(J + 1):
        for j in range(i, J + 1):
            A, MA = packs[i]
            B, MB = packs[j]
            a = np.zeros(MA + 1, dtype=np.float64)
            b = np.zeros(MB + 1, dtype=np.float64)
            a[A] = 1.0
            b[B] = 1.0
            c = fftconvolve(a, b)
            c = np.rint(c).astype(np.int64)
            off = MA + MB
            hi = min(len(c) - 1, N - off)
            mult = 1 if i == j else 2
            r[off:off + hi + 1] += mult * c[:hi + 1]
            del a, b, c
            gc.collect()
    return r, Ms


if __name__ == "__main__":
    k = 4
    target = (4.0 / 3.0) ** 0.5
    p = 101
    primes = [p]
    for _ in range(10):
        p = next_prime_ratio(p, target)
        primes.append(p)
    J = 8
    print("primes", primes[:J + 1], flush=True)
    r, Ms = full_reps(k, primes, J)
    print("M", Ms, flush=True)
    maxr = int(r.max())
    start = 2 * Ms[0]
    cov = int(np.count_nonzero(r[start:]))
    tot = len(r) - start
    print(f"N={len(r)-1} maxr={maxr} coverage [{start},N]={cov}/{tot}={cov/tot:.8f}", flush=True)
    missing = np.nonzero(r[start:] == 0)[0] + start
    print("missing", len(missing), "first", missing[:30], "last", missing[-30:], flush=True)
    # missing positions grouped by scale windows
    for j, M in enumerate(Ms):
        lo, hi = 2 * M, 4 * M
        seg = r[lo:min(hi, len(r) - 1) + 1]
        miss = np.nonzero(seg == 0)[0]
        print(f" j={j} M={M} window=[{lo},{hi}] cov={len(seg)-len(miss)}/{len(seg)} "
              f"maxr={seg.max()} miss_examples={miss[:8]+lo}", flush=True)
