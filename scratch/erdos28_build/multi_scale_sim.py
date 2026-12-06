"""Finite simulation of the multi-scale packet construction.

A = union_j ( Q(p_j,k) + x_j ),  x_j = M_j = 2 k p_j^2,
with M_{j+1} slightly below 2 M_j / (1 + 1/(2k)) so the packet sum intervals
[2M_j + m_j, 4M_j] overlap and cover continuously.

We measure, over the finite range, the coverage of A+A and max r_A(n).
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


def build(k, primes, verbose=True):
    packets = []
    Ms = []
    for p in primes:
        Q, m = packet(p, k)
        M = k * m
        packets.append((Q, m, M))
        Ms.append(M)
    # positions x_j = M_j
    A_parts = [Q + M for (Q, m, M) in packets]
    A = np.unique(np.concatenate(A_parts))
    if verbose:
        print("k", k, "primes", primes)
        print("M_j", Ms)
        print("ratios", [Ms[i + 1] / Ms[i] for i in range(len(Ms) - 1)])
        print("|Q_j|", [len(Q) for (Q, m, M) in packets], "|A|", len(A))
    return A, packets, Ms


def reps_upto(A, N):
    r = np.zeros(N + 1, dtype=np.int32)
    A = A[A <= N]
    for i in range(0, len(A), 64):
        s = (A[i:i + 64, None] + A[None, :]).ravel()
        s = s[(s >= 0) & (s <= N)]
        bc = np.bincount(s, minlength=N + 1)
        r[:len(bc)] += bc[:N + 1]
    return r


if __name__ == "__main__":
    k = 4
    primes = [13, 17, 23, 29, 37, 47]
    A, packets, Ms = build(k, primes)
    N = 4 * Ms[-1]
    print("N", N, "computing reps...")
    r = reps_upto(A, N)
    maxr = int(r.max())
    # coverage in [2*Ms[0], N]
    start = 2 * Ms[0]
    cov = int(np.count_nonzero(r[start:]))
    tot = N - start + 1
    print(f"maxr={maxr} coverage [{start},{N}] = {cov}/{tot} = {cov/tot:.6f}")
    # uncover the missing positions (first few)
    missing = np.nonzero(r[start:] == 0)[0] + start
    print("num missing", len(missing), "first", missing[:20], "last", missing[-20:] if len(missing) else [])
    # max r excluding the very first packet range
    print("max r in [2*Ms[1],N]", int(r[2 * Ms[1]:].max()))
