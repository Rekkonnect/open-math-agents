"""Exhaustive check of the join-book inequality mu(S) >= 10 - |S| for all
subsets S of V(F).  If true, K_t v K_{a,M} is F-free whenever a+t <= 9.

Fast bitmask implementation over all 2^22 subsets.
"""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from c4lib import F_VERTS, F_EDGES, F_POINTS

N = len(F_VERTS)
IDX = {v: i for i, v in enumerate(F_VERTS)}
ADJ = [0] * N
for u, v in F_EDGES:
    ADJ[IDX[u]] |= 1 << IDX[v]
    ADJ[IDX[v]] |= 1 << IDX[u]
PMASK = 0
for p in F_POINTS:
    PMASK |= 1 << IDX[p]
ALL = (1 << N) - 1


def mu_of(mask):
    """sum of min(point,witness) over components of F - mask."""
    rem = ALL & ~mask
    total = 0
    while rem:
        # start component at lowest bit
        start = rem & -rem
        comp = 0
        frontier = start
        while frontier:
            comp |= frontier
            nb = 0
            f = frontier
            while f:
                b = f & -f
                i = b.bit_length() - 1
                nb |= ADJ[i]
                f ^= b
            frontier = nb & rem & ~comp
        rem &= ~comp
        p = (comp & PMASK).bit_count()
        w = comp.bit_count() - p
        total += min(p, w)
    return total


def main():
    limit = int(sys.argv[1]) if len(sys.argv) > 1 else 22
    worst = 10 ** 9
    worst_mask = None
    for mask in range(1 << min(limit, N)):
        m = mu_of(mask)
        t = mask.bit_count()
        val = m + t
        if val < worst:
            worst = val
            worst_mask = mask
            print(f"new worst mu+t={worst} at mask={mask:b} t={t} mu={m}", flush=True)
    print(f"FINAL min over all subsets: mu(S)+|S| = {worst}")
    print(f"worst mask = {worst_mask:b}")


if __name__ == "__main__":
    main()
