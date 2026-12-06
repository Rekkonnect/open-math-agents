"""Per-pair contribution at the global maximum for the fixed-coefficient construction."""
import sys, math, gc
sys.path.insert(0, "scratch/erdos28_build")
import numpy as np
from scipy.signal import fftconvolve
from bhalla_block import bhalla_block, is_prime
from full_fixed2 import block2, next_prime_5mod8


def contributions(k, primes, J, n):
    blocks, ms, Ms = [], [], []
    for p in primes[:J + 1]:
        A, m = block2(p)
        blocks.append(A)
        ms.append(m)
        Ms.append(k * m)
    out = []
    for i in range(J + 1):
        for j in range(i, J + 1):
            A, B = blocks[i], blocks[j]
            mi, mj = ms[i], ms[j]
            Mi, Mj = Ms[i], Ms[j]
            a = np.zeros(mi, dtype=np.float64)
            b = np.zeros(mj, dtype=np.float64)
            a[A] = 1.0
            b[B] = 1.0
            c = fftconvolve(a, b)
            c = np.rint(c).astype(np.int64)
            del a, b
            s = 0
            for u in range(k):
                for v in range(k):
                    t = n - (Mi + Mj + u * mi + v * mj)
                    if 0 <= t < len(c):
                        s += int(c[t])
            if s:
                out.append((i, j, s, 1 if i == j else 2, s * (1 if i == j else 2)))
            del c
            gc.collect()
    out.sort(key=lambda x: -x[4])
    return out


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
    J = 10
    n = 6826933  # argmax from full_fixed2 J=10
    out = contributions(k, primes, J, n)
    total = sum(x[4] for x in out)
    print("n", n, "total", total, "num nonzero pairs", len(out))
    for x in out[:20]:
        print(x)
