"""Block-level FFT window computation, scalable to many scales.

The packet cross-correlation is a sum of k^2 shifts of the block
cross-correlation A(p_i)+A(p_j), so we only FFT at the block scale.
"""
import sys, math, gc
sys.path.insert(0, "scratch/erdos28_build")
import numpy as np
from scipy.signal import fftconvolve
from bhalla_block import bhalla_block, is_prime


def block(p):
    A, _ = bhalla_block(p)
    m = 2 * p * p
    return np.array(sorted(A), dtype=np.int64), m


def next_prime_ratio(p, target):
    q = int(math.ceil(target * p))
    while not is_prime(q):
        q += 1
    return q


def window_reps_block(k, primes, J, lo_factor=2.0, hi_factor=3.0):
    blocks, ms, Ms = [], [], []
    for p in primes:
        A, m = block(p)
        blocks.append(A)
        ms.append(m)
        Ms.append(k * m)
    lo = int(lo_factor * Ms[J])
    hi = int(hi_factor * Ms[J])
    r = np.zeros(hi - lo + 1, dtype=np.int64)
    active = [i for i in range(len(primes)) if 2 * Ms[i] >= lo and Ms[i] <= hi]
    pairs = []
    for ii, i in enumerate(active):
        for j in active[ii:]:
            Mi, Mj = Ms[i], Ms[j]
            if 2 * (Mi + Mj) >= lo and (Mi + Mj) <= hi:
                pairs.append((i, j, 1 if i == j else 2))
    for i, j, mult in pairs:
        A, B = blocks[i], blocks[j]
        mi, mj = ms[i], ms[j]
        Mi, Mj = Ms[i], Ms[j]
        a = np.zeros(mi + 1, dtype=np.float64)
        b = np.zeros(mj + 1, dtype=np.float64)
        a[A] = 1.0
        b[B] = 1.0
        c = fftconvolve(a, b)
        c = np.rint(c).astype(np.int64)
        del a, b
        # shifts u*mi + v*mj + Mi + Mj
        for u in range(k):
            for v in range(k):
                off = Mi + Mj + u * mi + v * mj
                t0 = max(0, lo - off)
                t1 = min(len(c) - 1, hi - off)
                if t1 >= t0:
                    r[off + t0 - lo: off + t1 - lo + 1] += mult * c[t0:t1 + 1]
        del c
        gc.collect()
    return r, lo, hi, Ms, active, pairs


if __name__ == "__main__":
    k = 4
    target = (4.0 / 3.0) ** 0.5
    p = 41
    primes = [p]
    for _ in range(30):
        p = next_prime_ratio(p, target)
        primes.append(p)
    print("primes", primes, flush=True)
    for J in [6, 9, 12, 15, 18, 21, 24, 27, 30]:
        if J >= len(primes):
            break
        r, lo, hi, Ms, active, pairs = window_reps_block(k, primes, J, 2.0, 3.0)
        cov = np.count_nonzero(r)
        print(f"J={J} p={primes[J]} M={Ms[J]} window=[{lo},{hi}] active={len(active)} "
              f"pairs={len(pairs)} cov={cov}/{len(r)} maxr={int(r.max())}", flush=True)
        print("   fifths max:", [int(x.max()) for x in np.array_split(r, 5)], flush=True)
