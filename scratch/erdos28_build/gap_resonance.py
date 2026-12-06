"""Exact gap-filling obstruction and resonant-pair counts.

1. For a packet at scale M_big and a gap packet at scale M_gap, compute the
   maximum number of gap-packet points in an interval of length M_big.
   This bounds the cross term at a point in the gap.
2. Count the nonzero packet pairs contributing at the global maximum for
   J=7..10 in the fixed-coefficient construction.
"""
import sys, math, gc
sys.path.insert(0, "scratch/erdos28_build")
import numpy as np
from scipy.signal import fftconvolve
from bhalla_block import bhalla_block, is_prime
from offset_random import primes_ratio, block


def packet(p, k):
    A, _ = bhalla_block(p, m=2)
    m = 2 * p * p
    Q = np.array(sorted({a + j * m for j in range(k) for a in A}), dtype=np.int64)
    return Q, k * m


def window_max(Q, L):
    """Max number of points of Q in any half-open interval [t,t+L)."""
    Q = np.sort(Q)
    best = 0
    j = 0
    for i in range(len(Q)):
        while j < len(Q) and Q[j] < Q[i] + L:
            j += 1
        best = max(best, j - i)
    return best


def gap_table():
    print("=== gap-filling cross-term bound")
    for p_main in [13, 17, 29, 31]:
        M_main = 4 * 2 * p_main * p_main
        print(f"p_main={p_main} M_main={M_main}")
        for p_gap in [13, 17, 29, 41, 71, 101, 211, 503, 1009]:
            if p_gap <= p_main:
                continue
            Q, M_gap = packet(p_gap, 4)
            wm = window_max(Q, M_main)
            print(f"  p_gap={p_gap:4d} M_gap={M_gap:9d} ratio={M_gap/M_main:8.1f} "
                  f"max_points_in_M_main={wm}")


def resonant_pairs(J, n):
    k = 4
    primes = primes_ratio(101, J + 1, (4.0 / 3.0) ** 0.5)
    blocks, ms, Ms = [], [], []
    for p in primes:
        A, m = block(p, m=2)
        blocks.append(A); ms.append(m); Ms.append(k * m)
    count = 0
    total = 0
    for i in range(J + 1):
        for j in range(i, J + 1):
            A, B = blocks[i], blocks[j]
            mi, mj = ms[i], ms[j]
            Mi, Mj = Ms[i], Ms[j]
            a = np.zeros(mi); b = np.zeros(mj)
            a[A] = 1; b[B] = 1
            c = fftconvolve(a, b); c = np.rint(c).astype(np.int64)
            del a, b
            s = 0
            for u in range(k):
                for v in range(k):
                    t = n - (Mi + Mj + u * mi + v * mj)
                    if 0 <= t < len(c):
                        s += int(c[t])
            if s:
                count += 1
                total += s * (1 if i == j else 2)
            del c; gc.collect()
    return count, total


if __name__ == "__main__":
    gap_table()
    print("\n=== resonant pair counts")
    args = {7: 2267610, 8: 3524647, 9: 4725488, 10: 6826933}
    for J in [7, 8, 9, 10]:
        c, t = resonant_pairs(J, args[J])
        print(f"J={J} n={args[J]} nonzero_pairs={c} total_r={t}")
