"""Cubic-curve blocks: y = x^3 + a x^2 + b x + c mod p.

For f(x)=x^3+a x^2+b x+c, f(u)+f(s-u) is a quadratic in u with leading
coefficient 3s+a.  If 3s+a != 0, at most 2 representations; the exceptional
slice is linear.  A single cubic therefore has r <= 2.

We test self-representation, residue coverage, and cross-correlations between
different primes.
"""
import sys, math
sys.path.insert(0, "scratch/erdos28_build")
import numpy as np
from bhalla_block import is_prime


def cubic_block(p, coeffs, lift=True):
    """coeffs = (a,b,c). Returns A1 (lift u+2pv) or A=A1 u (A1+p)."""
    a, b, c = coeffs
    us = np.arange(p, dtype=np.int64)
    v = (us * us * us + a * us * us + b * us + c) % p
    A1 = us + 2 * p * v
    if lift:
        return np.unique(np.concatenate([A1, A1 + p]))
    return np.unique(A1)


def reps_max(A, limit=None):
    hi = 2 * int(A.max()) if limit is None else limit
    r = np.zeros(hi + 1, dtype=np.int32)
    for i in range(0, len(A), 128):
        s = (A[i:i + 128, None] + A[None, :]).ravel()
        s = s[(s >= 0) & (s <= hi)]
        r[:hi + 1] += np.bincount(s, minlength=hi + 1).astype(np.int32)[:hi + 1]
    return int(r.max()), r


def coverage_mod(A, m):
    r = np.zeros(2 * m + 1, dtype=np.int32)
    for i in range(0, len(A), 128):
        s = (A[i:i + 128, None] + A[None, :]).ravel()
        s = s[(s >= 0) & (s <= 2 * m)]
        r[:2 * m + 1] += np.bincount(s, minlength=2 * m + 1).astype(np.int32)[:2 * m + 1]
    hit = [False] * m
    for n, v in enumerate(r):
        if v > 0:
            if n < m:
                hit[n] = True
            elif n - m < m:
                hit[n - m] = True
    return sum(hit), m


def cross_max(X, Y):
    mx = 0
    hi = int(X.max() + Y.max())
    for i in range(0, len(X), 128):
        s = (X[i:i + 128, None] + Y[None, :]).ravel()
        bc = np.bincount(s, minlength=hi + 1)
        m = int(bc.max())
        if m > mx:
            mx = m
    return mx


if __name__ == "__main__":
    coeff_sets = [(0, 1, 0), (1, 0, 0), (1, 1, 0), (2, 3, 1), (1, 0, 1)]
    for p in [101, 211, 503, 1009]:
        print(f"--- p={p}")
        for cs in coeff_sets:
            A = cubic_block(p, cs)
            mx, r = reps_max(A)
            cov, m = coverage_mod(A, 2 * p * p)
            print(f" coeffs={cs} |A|={len(A)} maxr={mx} coverage={cov}/{m}")
