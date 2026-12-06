"""Packet cross-correlation growth in k and in scale ratio."""
import sys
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


def cross_max(a, b):
    mx = 0
    for i in range(0, len(a), 64):
        s = (a[i:i + 64, None] + b[None, :]).ravel()
        bc = np.bincount(s)
        m = int(bc.max())
        if m > mx:
            mx = m
    return mx


if __name__ == "__main__":
    print("== Q(p,k) + Q(q,k), comparable scales ==")
    for p, q in [(13, 17), (31, 37), (101, 127)]:
        for k in [1, 2, 4, 8, 16]:
            P, mp = packet(p, k)
            Q, mq = packet(q, k)
            mx = cross_max(P, Q)
            print(f"p={p} q={q} k={k:2d} |P|={len(P):5d} |Q|={len(Q):5d} max={mx:4d} max/k={mx/k:.2f}")
        print()

    print("== Q(p,k) + Q(q,1): packet vs single block ==")
    for p, q in [(31, 37), (101, 127)]:
        for k in [1, 2, 4, 8, 16]:
            P, _ = packet(p, k)
            Q, _ = packet(q, 1)
            mx = cross_max(P, Q)
            print(f"p={p} q={q} k={k:2d} max={mx:4d} max/k={mx/k:.2f}")
        print()

    print("== scale ratio dependence: Q(p,4) + Q(q,4) ==")
    for p, qs in [(13, [17, 23, 31, 43, 61, 89, 127])]:
        P, _ = packet(p, 4)
        for q in qs:
            Q, _ = packet(q, 4)
            mx = cross_max(P, Q)
            print(f"p={p} q={q} ratio~{(q/p)**2:.1f} max={mx}")
