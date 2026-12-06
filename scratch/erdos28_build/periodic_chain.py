"""Periodic chain of the K=8 overlap-2 block.

The support overlap of K copies at spacing L stabilizes, but the copy-index
representation r_T(s)=s+1 grows.  This is the window-count obstruction.
"""
import numpy as np

M = [10, 20, 40, 80, 160, 320, 640, 1280]
x = [0, 1211, 21, 1695, 3153, 102, 423, 2137]
N = 3200

def block_intervals():
    out = []
    for i in range(len(M)):
        for j in range(i, len(M)):
            L = 2 * min(M[i], M[j])
            a = x[i] + x[j]
            out.append((a, a + L))
    return out

def maxcov(ints, hi):
    diff = np.zeros(hi + 3, dtype=np.int32)
    for a, b in ints:
        if b < 0 or a > hi:
            continue
        a2 = max(a, 0); b2 = min(b, hi)
        if b2 >= a2:
            diff[a2] += 1
            diff[b2 + 1] -= 1
    c = np.cumsum(diff[:hi + 1])
    return int(c.max()), int(np.count_nonzero(c == 0)), int(np.sum(c))

if __name__ == "__main__":
    ints = block_intervals()
    print("single block", maxcov(ints, N))
    for L in [3200, 4000, 4800, 6400]:
        for K in [2, 3, 4, 6, 8]:
            allints = []
            for k in range(K):
                allints += [(a + k * L, b + k * L) for a, b in ints]
            hi = (K - 1) * L + max(b for a, b in ints)
            mc, unc, s = maxcov(allints, hi)
            print(f"L={L} copies={K} maxcov={mc} uncovered={unc} integral={s} range={hi}")
        print()
