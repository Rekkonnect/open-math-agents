"""Exact representation count for variable packet offsets.

A = union_j ( Q(p_j,k) + x_j ).  For each packet pair we FFT the block
cross-correlation A(p_i)+A(p_j) and add the k^2 shifts
x_i + x_j + u*m_i + v*m_j.

We measure max r and coverage on [1, 4*M_J] for different offset rules.
"""
import sys, math, gc
sys.path.insert(0, "scratch/erdos28_build")
import numpy as np
from scipy.signal import fftconvolve
from bhalla_block import bhalla_block, is_prime


def block(p, m=None):
    A, _ = bhalla_block(p, m=m)
    return np.array(sorted(A), dtype=np.int64), 2 * p * p


def primes_ratio(start, count, target):
    ps = []
    p = start
    while p % 8 != 5 or not is_prime(p):
        p += 1
    ps.append(p)
    for _ in range(count - 1):
        q = int(math.ceil(target * p))
        while not (is_prime(q) and q % 8 == 5):
            q += 1
        ps.append(q)
        p = q
    return ps


def reps_offsets(k, primes, offsets, N=None):
    blocks, ms, Ms = [], [], []
    for p in primes:
        A, m = block(p, m=2)
        blocks.append(A)
        ms.append(m)
        Ms.append(k * m)
    if N is None:
        N = 4 * Ms[-1]
    r = np.zeros(N + 1, dtype=np.int64)
    J = len(primes) - 1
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
            for u in range(k):
                for v in range(k):
                    off = offsets[i] + offsets[j] + u * mi + v * mj
                    if off > N:
                        continue
                    hi = min(len(c) - 1, N - off)
                    r[off:off + hi + 1] += mult * c[:hi + 1]
            del c
            gc.collect()
    return r, Ms


def stats(r, Ms):
    maxr = int(r.max())
    start = 2 * Ms[0]
    cov = int(np.count_nonzero(r[start:]))
    tot = len(r) - start
    return maxr, cov, tot


if __name__ == "__main__":
    k = 4
    target = (4.0 / 3.0) ** 0.5
    primes = primes_ratio(101, 9, target)
    print("primes", primes, flush=True)
    rng = np.random.default_rng(12345)
    # deterministic base
    base, Ms = reps_offsets(k, primes, [k * 2 * p * p for p in primes])
    print("base", stats(base, Ms), flush=True)
    del base
    gc.collect()
    for delta in [0.05, 0.10, 0.20, 0.30]:
        vals = []
        for trial in range(6):
            offs = [M + int(delta * M * rng.uniform(-1, 1)) for M in Ms]
            r, _ = reps_offsets(k, primes, offs)
            mx, cov, tot = stats(r, Ms)
            vals.append((mx, cov / tot))
            print(f"delta={delta} trial={trial} maxr={mx} cov={cov/tot:.6f}", flush=True)
            del r
            gc.collect()
        print(f"delta={delta} summary max={max(v[0] for v in vals)} "
              f"mincov={min(v[1] for v in vals)}", flush=True)
