"""FFT-based exact window computation for the scale-tiling packet construction."""
import sys, math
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


def window_reps_fft(k, primes, J, lo_factor=2.5, hi_factor=4.5):
    packs = []
    Ms = []
    for p in primes:
        Q, m = packet(p, k)
        M = k * m
        packs.append((Q, M))
        Ms.append(M)
    lo = int(lo_factor * Ms[J])
    hi = int(hi_factor * Ms[J])
    r = np.zeros(hi - lo + 1, dtype=np.int64)
    active = [i for i, (Q, M) in enumerate(packs) if 2 * M >= lo and M <= hi]
    pairs = []
    for ii, i in enumerate(active):
        for j in active[ii:]:
            Mi, Mj = Ms[i], Ms[j]
            if 2 * (Mi + Mj) >= lo and (Mi + Mj) <= hi:
                pairs.append((i, j, 1 if i == j else 2))
    for i, j, mult in pairs:
        A, MA = packs[i]
        B, MB = packs[j]
        # local convolution of indicators
        a = np.zeros(MA + 1, dtype=np.float64)
        b = np.zeros(MB + 1, dtype=np.float64)
        a[A] = 1.0
        b[B] = 1.0
        c = fftconvolve(a, b)
        c = np.rint(c).astype(np.int64)
        off = MA + MB
        # c[t] is reps of t (relative to packet starts), actual n = off + t
        t0 = max(0, lo - off)
        t1 = min(len(c) - 1, hi - off)
        if t1 >= t0:
            r[off + t0 - lo: off + t1 - lo + 1] += mult * c[t0:t1 + 1]
    return r, lo, hi, Ms, active, pairs


if __name__ == "__main__":
    k = 4
    target = (4.0 / 3.0) ** 0.5
    p = 101
    primes = [p]
    for _ in range(24):
        p = next_prime_ratio(p, target)
        primes.append(p)
    print("primes", primes, flush=True)
    prev = None
    for J in [6, 8, 10, 12, 14, 16, 18, 20, 22, 24]:
        if J >= len(primes):
            break
        r, lo, hi, Ms, active, pairs = window_reps_fft(k, primes, J)
        cov = np.count_nonzero(r)
        mx = int(r.max())
        print(f"J={J} p={primes[J]} M={Ms[J]} window=[{lo},{hi}] active={len(active)} "
              f"pairs={len(pairs)} cov={cov}/{len(r)} maxr={mx} ratio={Ms[J]/Ms[J-1]:.4f}", flush=True)
        seg = np.array_split(r, 5)
        print("   max per fifth:", [int(x.max()) for x in seg], flush=True)
