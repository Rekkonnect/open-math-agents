"""Consolidated exact verification of the finite blocks used in the construction.

Outputs a table suitable for the research log.
"""
import sys
sys.path.insert(0, "scratch/erdos28_build")
import numpy as np
from bhalla_block import bhalla_block, is_prime


def block_stats(p):
    A, meta = bhalla_block(p)
    m = 2 * p * p
    A = np.array(sorted(A), dtype=np.int64)
    # exact r_A on [0, 2m]
    hi = 2 * m
    r = np.zeros(hi + 1, dtype=np.int64)
    for i in range(0, len(A), 128):
        s = (A[i:i + 128, None] + A[None, :]).ravel()
        s = s[(s >= 0) & (s <= hi)]
        r[:hi + 1] += np.bincount(s, minlength=hi + 1).astype(np.int64)[:hi + 1]
    maxr = int(r.max())
    # one-step residue coverage
    hit = np.zeros(m, dtype=bool)
    nz = np.nonzero(r)[0]
    for n in nz:
        if n < m:
            hit[n] = True
        elif n - m < m:
            hit[n - m] = True
    unc = int(np.count_nonzero(~hit))
    # short interval sparsity
    worst = 0
    for start in range(m):
        cnt = int(np.count_nonzero((A >= start) & (A < start + 2 * p - 1)))
        worst = max(worst, cnt)
    return dict(p=p, m=m, size=len(A), maxr=maxr, uncovered=unc, sparsity=worst)


def packet_stats(p, k):
    A, _ = bhalla_block(p)
    m = 2 * p * p
    Q = np.array(sorted({a + j * m for j in range(k) for a in A}), dtype=np.int64)
    hi = 2 * k * m
    r = np.zeros(hi + 1, dtype=np.int64)
    for i in range(0, len(Q), 64):
        s = (Q[i:i + 64, None] + Q[None, :]).ravel()
        s = s[(s >= 0) & (s <= hi)]
        r[:hi + 1] += np.bincount(s, minlength=hi + 1).astype(np.int64)[:hi + 1]
    # misses in [0,2km)
    misses = int(np.count_nonzero(r[:hi] == 0))
    # middle-layer coverage: every n in [m, 2km-m] should be covered
    midmiss = int(np.count_nonzero(r[m:hi - m] == 0))
    return dict(p=p, k=k, size=len(Q), maxr=int(r.max()), misses=misses, midmiss=midmiss)


if __name__ == "__main__":
    print("BLOCKS")
    for p in [13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 101, 211, 503]:
        if is_prime(p):
            st = block_stats(p)
            print(f"p={st['p']:4d} m={st['m']:7d} |A|={st['size']:5d} maxr={st['maxr']:3d} "
                  f"uncovered_res={st['uncovered']:2d} short_sparsity={st['sparsity']:2d}")
    print("\nPACKETS")
    for p, k in [(13, 2), (13, 4), (17, 4), (19, 4), (31, 4), (13, 8)]:
        st = packet_stats(p, k)
        print(f"p={st['p']} k={st['k']} |Q|={st['size']} maxr={st['maxr']} "
              f"misses_in_[0,2km)={st['misses']} middle_misses={st['midmiss']}")
