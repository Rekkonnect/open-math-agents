"""Deterministic offset rules: Beatty/Sturmian/constant shifts.

For each rule x_j = M_j + delta_j, compute exact max r and coverage on
[1,4M_J] for the fixed-coefficient packet family (k=4, J=8).
"""
import sys, math, gc
sys.path.insert(0, "scratch/erdos28_build")
import numpy as np
from offset_random import primes_ratio, reps_offsets, stats


if __name__ == "__main__":
    k = 4
    primes = primes_ratio(101, 9, (4.0 / 3.0) ** 0.5)
    Ms = [k * 2 * p * p for p in primes]
    print("M", Ms, flush=True)
    rules = {}
    # constant fraction shifts
    for a in [0.05, 0.1, 0.2, 0.3]:
        rules[f"const+{a}"] = [M + int(a * M) for M in Ms]
        rules[f"const-{a}"] = [M - int(a * M) for M in Ms]
    # alternating / Beatty
    phi = (1 + 5 ** 0.5) / 2
    rules["beatty_phi"] = [M + int((phi * j % 1) * 0.3 * M) for j, M in enumerate(Ms)]
    rules["beatty_sqrt2"] = [M + int(((2 ** 0.5) * j % 1) * 0.3 * M) for j, M in enumerate(Ms)]
    rules["sturmian_alt"] = [M + (int(0.2 * M) if j % 2 == 0 else -int(0.2 * M))
                             for j, M in enumerate(Ms)]
    # golden-ratio multiplicative positions
    rules["phi_pos"] = [int(phi * M) for M in Ms]
    rules["sqrt2_pos"] = [int((2 ** 0.5) * M) for M in Ms]
    for name, offs in rules.items():
        r, _ = reps_offsets(k, primes, offs)
        mx, cov, tot = stats(r, Ms)
        print(f"{name}: maxr={mx} cov={cov/tot:.6f} minoff={min(offs)}", flush=True)
        del r; gc.collect()
