"""Full-range exact max for the fixed-coefficient scale sequence."""
import sys, math, gc
sys.path.insert(0, "scratch/erdos28_build")
import numpy as np
from scipy.signal import fftconvolve
from bhalla_block import bhalla_block, is_prime


def block2(p):
    A, _ = bhalla_block(p, m=2)
    return np.array(sorted(A), dtype=np.int64), 2 * p * p


def next_prime_5mod8(p, target):
    q = int(math.ceil(target * p))
    while not (is_prime(q) and q % 8 == 5):
        q += 1
    return q


def full_reps(k, primes, J):
    blocks, ms, Ms = [], [], []
    for p in primes[:J + 1]:
        A, m = block2(p)
        blocks.append(A)
        ms.append(m)
        Ms.append(k * m)
    N = 4 * Ms[J]
    r = np.zeros(N + 1, dtype=np.int64)
    for i in range(J + 1):
        for j in range(i, J + 1):
            A, B = blocks[i], blocks[j]
            mi, mj = ms[i], ms[j]
            a = np.zeros(mi, dtype=np.float64)
            b = np.zeros(mj, dtype=np.float64)
            a[A] = 1.0
            b[B] = 1.0
            c = fftconvolve(a, b)
            c = np.rint(c).astype(np.int64)
            del a, b
            mult = 1 if i == j else 2
            Mi, Mj = Ms[i], Ms[j]
            for u in range(k):
                for v in range(k):
                    off = Mi + Mj + u * mi + v * mj
                    if off > N:
                        continue
                    hi = min(len(c) - 1, N - off)
                    r[off:off + hi + 1] += mult * c[:hi + 1]
            del c
            gc.collect()
    return r, Ms


if __name__ == "__main__":
    k = 4
    target = (4.0 / 3.0) ** 0.5
    p = 101
    while p % 8 != 5:
        p += 1
    primes = [p]
    for _ in range(12):
        p = next_prime_5mod8(p, target)
        primes.append(p)
    print("primes", primes, flush=True)
    for J in [7, 8, 9, 10]:
        r, Ms = full_reps(k, primes, J)
        maxr = int(r.max())
        start = 2 * Ms[0]
        cov = int(np.count_nonzero(r[start:]))
        tot = len(r) - start
        print(f"J={J} p={primes[J]} M={Ms[J]} N={len(r)-1} maxr={maxr} "
              f"coverage={cov}/{tot}={cov/tot:.6f}", flush=True)
        # location of max
        arg = int(np.argmax(r))
        print(f"   argmax={arg} relative_to_MJ={arg/Ms[J]:.4f}", flush=True)
        del r
        gc.collect()
