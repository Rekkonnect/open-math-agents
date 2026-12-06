"""Test the 'cofinite gluing' parameter regime.

If consecutive packet middle intervals overlap enough to cover the top/bottom
misses, the union may be cofinite. We measure the actual finite coverage.
"""
import sys, math
sys.path.insert(0, "scratch/erdos28_build")
import numpy as np
from bhalla_block import bhalla_block


def packet(p, k):
    A, _ = bhalla_block(p)
    m = 2 * p * p
    Q = set()
    for j in range(k):
        Q |= {a + j * m for a in A}
    return np.array(sorted(Q), dtype=np.int64), m


def reps_from_parts(parts, N):
    """parts: list of (array, offset). Sum of self/cross convolutions."""
    r = np.zeros(N + 1, dtype=np.int32)
    for i, (P, xp) in enumerate(parts):
        for jj, (Q, xq) in enumerate(parts[i:], start=i):
            # only ordered cross for i != j
            mult = 1 if i == jj else 2
            for a in range(0, len(P), 128):
                s = (P[a:a + 128, None] + Q[None, :] + xp + xq).ravel()
                s = s[(s >= 0) & (s <= N)]
                if len(s):
                    bc = np.bincount(s, minlength=N + 1)
                    r[:len(bc)] += mult * bc[:N + 1]
    return r


if __name__ == "__main__":
    k = 10
    primes = [13, 17, 19, 23, 29, 31, 37, 41, 43, 47]
    parts = []
    Ms = []
    for p in primes:
        Q, m = packet(p, k)
        M = k * m
        parts.append((Q, M))
        Ms.append(M)
    print("k", k, "M", Ms, "ratios", [Ms[i + 1] / Ms[i] for i in range(len(Ms) - 1)])
    print("threshold", (4 * k - 1) / (2 * k + 1))
    N = 4 * Ms[-1]
    print("N", N)
    r = reps_from_parts(parts, N)
    maxr = int(r.max())
    start = 2 * Ms[0]
    cov = int(np.count_nonzero(r[start:]))
    tot = N - start + 1
    print(f"maxr={maxr} coverage={cov}/{tot}={cov/tot:.8f}")
    missing = np.nonzero(r[start:] == 0)[0] + start
    print("missing count", len(missing), "first", missing[:20], "last", missing[-20:])
    # per-scale coverage window [2M_j, 4M_j]
    for j, M in enumerate(Ms):
        lo, hi = 2 * M, 4 * M
        seg = r[lo:hi + 1]
        print(f" j={j} p={primes[j]} M={M} cov={np.count_nonzero(seg)}/{len(seg)} maxr={seg.max()}")
