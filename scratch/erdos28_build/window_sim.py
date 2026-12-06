"""Exact window computation for the scale-tiling packet construction.

Packets Q_j at scale M_j are placed at x_j = M_j.  We compute r_A(n) exactly
on the window W = [3M_J, 4M_J] by summing the contributions of all packet
pairs whose sum range can meet W.  If max r stays bounded as J grows, the
construction is cofinite with bounded representations.
"""
import sys, math
sys.path.insert(0, "scratch/erdos28_build")
import numpy as np
from bhalla_block import bhalla_block, is_prime


def packet(p, k):
    A, _ = bhalla_block(p)
    m = 2 * p * p
    Q = np.array(sorted({a + j * m for j in range(k) for a in A}), dtype=np.int64)
    return Q, m


def next_prime_ratio(p, target):
    """Smallest prime q >= target*p."""
    q = int(math.ceil(target * p))
    while not is_prime(q):
        q += 1
    return q


def window_reps(k, primes, J, lo_factor=2.5, hi_factor=4.5):
    packs = []
    Ms = []
    for p in primes:
        Q, m = packet(p, k)
        M = k * m
        packs.append((Q, M))
        Ms.append(M)
    lo = int(lo_factor * Ms[J])
    hi = int(hi_factor * Ms[J])
    r = np.zeros(hi - lo + 1, dtype=np.int64)
    # include packet pairs whose sum range [Mi+Mj, 2Mi+2Mj] intersects [lo,hi]
    active = []
    for i, (Q, M) in enumerate(packs):
        if 2 * M >= lo and M <= hi:
            active.append(i)
    pairs = []
    for ii, i in enumerate(active):
        for j in active[ii:]:
            Mi, Mj = Ms[i], Ms[j]
            if 2 * (Mi + Mj) >= lo and (Mi + Mj) <= hi:
                multiplier = 1 if i == j else 2
                pairs.append((i, j, multiplier))
    # convolve
    for i, j, mult in pairs:
        A, MA = packs[i]
        B, MB = packs[j]
        off = MA + MB  # x_i + x_j
        # chunk over A
        for a in range(0, len(A), 32):
            s = (A[a:a + 32, None] + B[None, :] + off).ravel()
            s = s[(s >= lo) & (s <= hi)]
            if len(s):
                bc = np.bincount(s - lo, minlength=hi - lo + 1)
                r[:len(bc)] += mult * bc[:len(bc)]
    return r, lo, hi, Ms, active, pairs


if __name__ == "__main__":
    k = 4
    target = (4.0 / 3.0) ** 0.5  # prime ratio for M ratio 4/3
    p = 1009
    primes = [p]
    for _ in range(22):
        p = next_prime_ratio(p, target)
        primes.append(p)
    print("primes", primes)
    for J in [6, 8, 10, 12, 15, 18, 21]:
        r, lo, hi, Ms, active, pairs = window_reps(k, primes, J)
        cov = np.count_nonzero(r)
        mx = int(r.max())
        print(f"J={J} p={primes[J]} M={Ms[J]} window=[{lo},{hi}] "
              f"active={len(active)} pairs={len(pairs)} cov={cov}/{len(r)} maxr={mx} "
              f"ratio={Ms[J]/Ms[J-1]:.4f}")
        # list the largest contributions by pair would require storing; instead
        # report max in subwindows
        seg = np.array_split(r, 4)
        print("   quarter max:", [int(x.max()) for x in seg],
              "quarter cov:", [int(np.count_nonzero(x)) for x in seg], "/", len(seg[0]))
