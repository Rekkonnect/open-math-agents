"""Cross-correlation max at large comparable primes, using the parabola structure.

A1(p) is the union of 3 parabolas; we enumerate the 9pq sums directly and
bincount them.  This is faster than building A(p) and doing a dense convolution.
"""
import sys, math
sys.path.insert(0, "scratch/erdos28_build")
import numpy as np
from bhalla_block import choose_m, is_prime


def a1_points(p, m=None):
    if m is None:
        m = choose_m(p)
    a, b, c = (m + 1) % p, (m * (m + 1)) % p, (2 * m) % p
    us = np.arange(p, dtype=np.int64)
    pts = []
    for k in (a, b, c):
        v = (k * us * us) % p
        pts.append(us + 2 * p * v)
    return np.unique(np.concatenate(pts))


def cross_max_a1(p, q, chunk=512):
    X = a1_points(p)
    Y = a1_points(q)
    hi = int(X.max() + Y.max()) + 1
    r = np.zeros(hi, dtype=np.int32)
    for i in range(0, len(X), chunk):
        s = (X[i:i + chunk, None] + Y[None, :]).ravel()
        r += np.bincount(s, minlength=hi).astype(np.int32)
    return int(r.max()), hi, len(X), len(Y)


if __name__ == "__main__":
    pairs = [(2003, 2311), (3001, 3461), (5003, 5779), (7001, 8081), (10007, 11549)]
    for p, q in pairs:
        if not (is_prime(p) and is_prime(q)):
            print("skip", p, q)
            continue
        mx, hi, nx, ny = cross_max_a1(p, q)
        avg = nx * ny / hi
        print(f"p={p} q={q} ratio={q/p:.3f} |A1|={nx},{ny} range={hi} max={mx} avg={avg:.2f} max/avg={mx/avg:.2f}", flush=True)
