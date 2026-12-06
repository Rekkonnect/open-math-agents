"""Scaling of the minimal cross-support overlap across scale ratios.

For each ratio rho and K, M_i = max(2, round(10*rho^i)).  Search offsets in
[0,2M_i] for full self-middle coverage and minimal max cross-support overlap.
"""
import sys, math, random
from overlap_event import sweep
from scale_sequences import search, evaluate


def run(name, M, K, seeds=4, rounds=50):
    M = sorted(M)
    N = int(2.5 * M[-1])
    best = None
    for seed in range(seeds):
        x, s = search(M, N, seed=seed, max_rounds=rounds)
        if best is None or s < best[1]:
            best = (x, s)
    print(f"{name:14s} K={K:2d} Mmax={M[-1]:9d} unc={best[1][0]:7d} "
          f"maxov={best[1][1]:4d} avgov={best[1][2]:6.2f}", flush=True)
    return best


if __name__ == "__main__":
    for K in [8, 10, 12, 14]:
        print(f"########## K={K}")
        for rho in [1.01, 1.05, 1.1, 1.2, 1.5, 1.9]:
            M = [max(2, int(round(10 * rho ** i))) for i in range(K)]
            run(f"rho={rho}", M, K)
        run("quadratic", [10 * (i + 1) ** 2 for i in range(K)], K)
        run("beatty_phi", [int(10 * ((1 + 5 ** 0.5) / 2) ** i) for i in range(K)], K)
        run("clustered", [10 * (2 ** (i // 2)) for i in range(K)], K)
        rng = random.Random(11)
        run("jitter1.5", [max(2, int(10 * 1.5 ** i * rng.uniform(0.8, 1.2))) for i in range(K)], K)
