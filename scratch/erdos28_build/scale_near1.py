"""Door A: ratios approaching 1, many scales.

M_i = round(10 * rho^i), rho = 1.001, 1.005, 1.01, 1.02, 1.05.
K up to 32.  Exact event-sweep search for offsets in [0,2M_i].
"""
import sys, math, random
from overlap_event import sweep
from scale_sequences import search, evaluate


def run(name, M, seeds=6, rounds=60):
    M = sorted(M)
    N = int(2.5 * M[-1])
    best = None
    for seed in range(seeds):
        x, s = search(M, N, seed=seed, max_rounds=rounds)
        if best is None or s < best[1]:
            best = (x, s)
    print(f"{name:14s} K={len(M):2d} Mmax={M[-1]:4d} N={N:4d} unc={best[1][0]:5d} "
          f"maxov={best[1][1]:3d} avgov={best[1][2]:5.2f}", flush=True)
    return best


if __name__ == "__main__":
    for rho in [1.001, 1.005, 1.01, 1.02, 1.05]:
        print(f"########## rho={rho}")
        for K in [12, 16, 20, 24, 28, 32]:
            M = [max(2, int(round(10 * rho ** i))) for i in range(K)]
            run(f"rho={rho}", M)
