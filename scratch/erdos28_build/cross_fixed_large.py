"""FFT cross-correlation of fixed-coefficient Bhalla blocks (m=2, p=5 mod 8).

For large p we cannot enumerate 9pq pairs, so we convolve the full 0/1
indicator arrays with float32 FFT.  The convolution values are small (<=40),
so rounding is safe.
"""
import sys, math, gc
sys.path.insert(0, "scratch/erdos28_build")
import numpy as np
from scipy.fft import rfft, irfft
from bhalla_block import bhalla_block, is_prime


def block_arr(p):
    A, _ = bhalla_block(p, m=2)
    m = 2 * p * p
    a = np.zeros(m, dtype=np.float32)
    a[np.array(sorted(A), dtype=np.int64)] = 1.0
    return a, m


def conv_max(a, b):
    n = len(a) + len(b) - 1
    # next fast length
    nfft = 1 << (n - 1).bit_length()
    fa = rfft(a, nfft)
    fb = rfft(b, nfft)
    c = irfft(fa * fb, nfft)[:n]
    del fa, fb
    mx = int(np.rint(c.max()))
    del c
    gc.collect()
    return mx


if __name__ == "__main__":
    # primes = 5 mod 8
    ps = [p for p in range(1000, 3200) if is_prime(p) and p % 8 == 5]
    print("candidates", ps[:40], flush=True)
    # adjacent pairs spaced by roughly 10-20%
    chosen = []
    last = None
    for p in ps:
        if last is None or p >= last * 1.10:
            chosen.append(p)
            last = p
    print("chosen", chosen, flush=True)
    prev = None
    for p in chosen:
        a, m = block_arr(p)
        if prev is not None:
            q, b = prev
            mx = conv_max(b, a)
            print(f"p={p} q={q} m={m} max_cross={mx}", flush=True)
        prev = (p, a)
        del a
        gc.collect()
