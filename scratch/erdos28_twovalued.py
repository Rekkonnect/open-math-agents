"""Search for a two-valued cap-g interval cover (corrected).

Off the diagonal r in {2,g}; c(n)=off-diagonal unordered pair count, so
r(n)=2c(n) off the diagonal and r(2m)=2c(2m)+1 on the diagonal.  The
two-valued condition is checked only at complete covers; during the search we
only prune counts above g/2 (which can never decrease).

Usage: python erdos28_twovalued.py g L [nodelimit]
"""
import sys
import time

sys.setrecursionlimit(100000)


def solve_two(g, L, nodelimit=20_000_000):
    assert g % 2 == 0
    max_off = g // 2
    allowed = {1, max_off} if max_off > 1 else {1}
    counts = [0] * (L + 1)
    nodes = 0
    failed = set()

    def add_raw(S, counts, x):
        new = counts[:]
        s = S
        while s:
            low = s & -s
            i = low.bit_length() - 1
            m = i + x
            if m <= L:
                new[m] += 1
                if new[m] > max_off:
                    return None
            s ^= low
        return new

    def valid(S, counts):
        for n in range(L + 1):
            if n % 2 == 0 and ((S >> (n // 2)) & 1):
                continue  # diagonal, r odd, any count <= max_off
            c = counts[n]
            if c == 0:
                continue
            if c not in allowed:
                return False
        return True

    def dfs(S, counts):
        nonlocal nodes
        nodes += 1
        if nodes > nodelimit:
            raise TimeoutError
        if S in failed:
            return None
        n = 0
        while n <= L:
            if counts[n] > 0:
                n += 1
                continue
            if n % 2 == 0 and ((S >> (n // 2)) & 1):
                n += 1
                continue
            break
        if n > L:
            if valid(S, counts):
                return S
            failed.add(S)
            return None
        for x in range(0, n // 2 + 1):
            y = n - x
            S2, c2 = S, counts
            ok = True
            for e in (x, y):
                if not (S2 >> e) & 1:
                    c2 = add_raw(S2, c2, e)
                    if c2 is None:
                        ok = False
                        break
                    S2 |= 1 << e
            if not ok:
                continue
            res = dfs(S2, c2)
            if res is not None:
                return res
        failed.add(S)
        return None

    try:
        res = dfs(1, counts)
    except TimeoutError:
        return None, nodes, True
    return res, nodes, False


if __name__ == "__main__":
    g = int(sys.argv[1])
    L = int(sys.argv[2])
    lim = int(sys.argv[3]) if len(sys.argv) > 3 else 20_000_000
    t0 = time.time()
    res, nodes, to = solve_two(g, L, lim)
    dt = time.time() - t0
    if to:
        print(f"g={g} L={L}: TIMEOUT nodes={nodes} ({dt:.1f}s)")
    elif res is None:
        print(f"g={g} L={L}: NO TWO-VALUED COVER nodes={nodes} ({dt:.1f}s)")
    else:
        els = [i for i in range(L + 1) if (res >> i) & 1]
        print(f"g={g} L={L}: SAT size={len(els)} nodes={nodes} ({dt:.1f}s)")
        print("S =", els)
