"""Growth of max representation in the lower half of the top packet window.

Window W = [2M_J, 3M_J] is where the largest overlap of packet supports
occurs.  We include all packet pairs whose sum range meets W and compute the
exact r_A on W by FFT convolutions.
"""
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


def window_reps(k, primes, J, lo_factor, hi_factor):
    packs, Ms = [], []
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
        a = np.zeros(MA + 1, dtype=np.float64)
        b = np.zeros(MB + 1, dtype=np.float64)
        a[A] = 1.0
        b[B] = 1.0
        c = fftconvolve(a, b)
        c = np.rint(c).astype(np.int64)
        off = MA + MB
        t0 = max(0, lo - off)
        t1 = min(len(c) - 1, hi - off)
        if t1 >= t0:
            r[off + t0 - lo: off + t1 - lo + 1] += mult * c[t0:t1 + 1]
        del a, b, c
        gc.collect()
    return r, lo, hi, Ms, active, pairs


if __name__ == "__main__":
    k = 4
    target = (4.0 / 3.0) ** 0.5
    p = 41
    primes = [p]
    for _ in range(20):
        p = next_prime_ratio(p, target)
        primes.append(p)
    print("primes", primes, flush=True)
    for J in [6, 8, 10, 12, 14, 16, 18]:
        if J >= len(primes):
            break
        r, lo, hi, Ms, active, pairs = window_reps(k, primes, J, 2.0, 3.0)
        cov = np.count_nonzero(r)
        print(f"J={J} p={primes[J]} M={Ms[J]} window=[{lo},{hi}] active={len(active)} "
              f"pairs={len(pairs)} cov={cov}/{len(r)} maxr={int(r.max())}", flush=True)
