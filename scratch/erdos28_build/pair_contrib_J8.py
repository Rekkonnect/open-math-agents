"""Per-pair contributions at the base-offset global maximum (fixed family, J=8)."""
import sys, math, gc
sys.path.insert(0, "scratch/erdos28_build")
import numpy as np
from scipy.signal import fftconvolve
from bhalla_block import bhalla_block, is_prime
from offset_random import primes_ratio, block


def contributions(k, primes, n):
    blocks, ms, Ms = [], [], []
    for p in primes:
        A, m = block(p, m=2)
        blocks.append(A); ms.append(m); Ms.append(k * m)
    out = []
    J = len(primes) - 1
    for i in range(J + 1):
        for j in range(i, J + 1):
            A, B = blocks[i], blocks[j]
            mi, mj = ms[i], ms[j]
            Mi, Mj = Ms[i], Ms[j]
            a = np.zeros(mi); b = np.zeros(mj)
            a[A] = 1; b[B] = 1
            c = fftconvolve(a, b); c = np.rint(c).astype(np.int64)
            del a, b
            s = 0
            for u in range(k):
                for v in range(k):
                    t = n - (Mi + Mj + u * mi + v * mj)
                    if 0 <= t < len(c):
                        s += int(c[t])
            if s:
                out.append((i, j, s, 1 if i == j else 2, s * (1 if i == j else 2)))
            del c; gc.collect()
    out.sort(key=lambda x: -x[4])
    return out


if __name__ == "__main__":
    k = 4
    primes = primes_ratio(101, 9, (4.0 / 3.0) ** 0.5)
    n = 3524647  # argmax from full_fixed2 J=8
    out = contributions(k, primes, n)
    print("n", n, "total", sum(x[4] for x in out), "pairs", len(out))
    for x in out[:25]:
        print(x)
