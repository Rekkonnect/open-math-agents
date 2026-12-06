"""Scan cross-correlations of Bhalla blocks for many prime pairs.

If max_n r_{A(p),A(q)}(n) is bounded by an absolute constant for all distinct
primes p,q, then packets at all scales can be glued with bounded multiplicity.
This script measures the empirical distribution and looks for outliers.
"""
import sys, random, json
sys.path.insert(0, "scratch/erdos28_build")
import numpy as np
from bhalla_block import bhalla_block, is_prime


def block_arr(p):
    A, _ = bhalla_block(p)
    return np.array(sorted(A), dtype=np.int64)


def cross_max(a, b):
    mx = 0
    for i in range(0, len(a), 96):
        s = (a[i:i + 96, None] + b[None, :]).ravel()
        bc = np.bincount(s)
        m = int(bc.max())
        if m > mx:
            mx = m
    return mx


def primes_upto(n):
    return [p for p in range(13, n) if is_prime(p)]


if __name__ == "__main__":
    ps = primes_upto(1200)
    random.seed(1)
    results = []
    # adjacent prime pairs
    for i in range(0, len(ps) - 1, max(1, len(ps) // 30)):
        p, q = ps[i], ps[i + 1]
        a, b = block_arr(p), block_arr(q)
        mx = cross_max(a, b)
        results.append((p, q, mx))
        print(f"adjacent p={p} q={q} max={mx}", flush=True)
    # random pairs
    for _ in range(40):
        p, q = random.sample(ps, 2)
        a, b = block_arr(p), block_arr(q)
        mx = cross_max(a, b)
        results.append((p, q, mx))
        print(f"random p={p} q={q} max={mx}", flush=True)
    mxall = max(r[2] for r in results)
    print("MAX OVER ALL", mxall)
    json.dump(results, open("scratch/erdos28_build/cross_scan.json", "w"))
