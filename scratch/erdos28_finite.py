"""Finite cap-g interval-cover search.

Find S subset of {0,...,L} with [0,L] subset S+S and sumRep_S(n) <= g for all
n <= L.  By compactness, if such S exist for arbitrarily large L, then a
counterexample to Erdos 28 exists (diagonal subsequence).  This script decides
the question for small L by complete backtracking.

Usage: python erdos28_finite.py g L [nodelimit]
"""
import sys
import time

sys.setrecursionlimit(100000)


def solve(g, L, nodelimit=2_000_000):
    counts = [0] * (L + 1)
    nodes = 0
    failed = set()

    def add_bits(S, counts, x):
        new = counts[:]
        s = S
        while s:
            low = s & -s
            i = low.bit_length() - 1
            m = i + x
            if m <= L:
                new[m] += 2
                if new[m] > g:
                    return None
            s ^= low
        m = 2 * x
        if m <= L:
            new[m] += 1
            if new[m] > g:
                return None
        return new

    def dfs(S, counts):
        nonlocal nodes
        nodes += 1
        if nodes > nodelimit:
            raise TimeoutError
        if S in failed:
            return None
        n = 0
        while n <= L and counts[n] > 0:
            n += 1
        if n > L:
            return S
        for x in range(0, n // 2 + 1):
            y = n - x
            S2, c2 = S, counts
            ok = True
            if not (S2 >> x) & 1:
                c2 = add_bits(S2, c2, x)
                if c2 is None:
                    ok = False
                else:
                    S2 |= 1 << x
            if ok and not (S2 >> y) & 1:
                c2 = add_bits(S2, c2, y)
                if c2 is None:
                    ok = False
                else:
                    S2 |= 1 << y
            if not ok:
                continue
            res = dfs(S2, c2)
            if res is not None:
                return res
        failed.add(S)
        return None

    counts[0] = 1
    try:
        res = dfs(1, counts)
    except TimeoutError:
        return None, nodes, True
    return res, nodes, False


if __name__ == "__main__":
    g = int(sys.argv[1])
    L = int(sys.argv[2])
    lim = int(sys.argv[3]) if len(sys.argv) > 3 else 2_000_000
    t0 = time.time()
    res, nodes, timeout = solve(g, L, lim)
    dt = time.time() - t0
    if timeout:
        print(f"g={g} L={L}: TIMEOUT nodes={nodes} ({dt:.1f}s)")
    elif res is None:
        print(f"g={g} L={L}: UNSAT nodes={nodes} ({dt:.1f}s)")
    else:
        els = [i for i in range(L + 1) if (res >> i) & 1]
        print(f"g={g} L={L}: SAT size={len(els)} nodes={nodes} ({dt:.1f}s)")
        print("S =", els)
