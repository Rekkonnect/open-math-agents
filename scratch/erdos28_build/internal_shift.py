"""Internal block shifts inside packets.

Packet j: Q_j = union_{u<k} (A(p_j) + t_j + u*m_j), placed at x_j = M_j.
The self-sum interval shifts by 2t_j; the cross-correlation sample at a
resonant n shifts by t_i+t_j.  We choose t_j random in [0, delta*M_j] and
measure exact max r and coverage on [1,4M_J].
"""
import sys, math, gc
sys.path.insert(0, "scratch/erdos28_build")
import numpy as np
from scipy.signal import fftconvolve
from bhalla_block import bhalla_block, is_prime
from offset_random import primes_ratio, block


def reps_internal(k, primes, ts, N=None):
    blocks, ms, Ms = [], [], []
    for p in primes:
        A, m = block(p, m=2)
        blocks.append(A); ms.append(m); Ms.append(k * m)
    if N is None:
        N = 4 * Ms[-1] + 2 * max(ts) + 10
    r = np.zeros(N + 1, dtype=np.int64)
    J = len(primes) - 1
    for i in range(J + 1):
        for j in range(i, J + 1):
            A, B = blocks[i], blocks[j]
            mi, mj = ms[i], ms[j]
            a = np.zeros(mi); b = np.zeros(mj)
            a[A] = 1; b[B] = 1
            c = fftconvolve(a, b); c = np.rint(c).astype(np.int64)
            del a, b
            mult = 1 if i == j else 2
            for u in range(k):
                for v in range(k):
                    off = Ms[i] + Ms[j] + ts[i] + ts[j] + u * mi + v * mj
                    if off > N:
                        continue
                    hi = min(len(c) - 1, N - off)
                    r[off:off + hi + 1] += mult * c[:hi + 1]
            del c; gc.collect()
    return r, Ms


def stats(r, Ms, lo=None):
    maxr = int(r.max())
    start = 2 * Ms[0] if lo is None else lo
    cov = int(np.count_nonzero(r[start:]))
    tot = len(r) - start
    return maxr, cov, tot


if __name__ == "__main__":
    k = 4
    primes = primes_ratio(101, 9, (4.0 / 3.0) ** 0.5)
    Ms = [k * 2 * p * p for p in primes]
    print("M", Ms, flush=True)
    rng = np.random.default_rng(2026)
    base, _ = reps_internal(k, primes, [0] * len(primes))
    print("base", stats(base, Ms), flush=True)
    del base; gc.collect()
    for delta in [0.02, 0.05, 0.10, 0.20]:
        vals = []
        for trial in range(6):
            ts = [int(delta * M * rng.uniform(0, 1)) for M in Ms]
            r, _ = reps_internal(k, primes, ts)
            mx, cov, tot = stats(r, Ms)
            vals.append((mx, cov / tot))
            print(f"delta={delta} trial={trial} ts={ts} maxr={mx} cov={cov/tot:.6f}", flush=True)
            del r; gc.collect()
        print(f"delta={delta} summary max={max(v[0] for v in vals)} mincov={min(v[1] for v in vals)}", flush=True)
