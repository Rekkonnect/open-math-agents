"""Randomised-restart cap-g interval-cover search (SAT hunting).

The deterministic DFS in erdos28_finite.py proves UNSAT only by exhausting the
tree; at L >= 500 it times out.  This variant randomises the pair order and
restarts, which is incomplete but much better at finding SAT witnesses.
"""
import random
import sys
import time

sys.setrecursionlimit(100000)


def solve_rand(g, L, restarts=200, nodes_per_restart=200_000, seed=0):
    def one_restart(rng):
        counts = [0] * (L + 1)
        nodes = 0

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
            if nodes > nodes_per_restart:
                raise TimeoutError
            n = 0
            while n <= L and counts[n] > 0:
                n += 1
            if n > L:
                return S
            order = list(range(0, n // 2 + 1))
            rng.shuffle(order)
            for x in order:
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
            return None

        counts[0] = 1
        try:
            return dfs(1, counts), nodes
        except TimeoutError:
            return None, nodes

    rng = random.Random(seed)
    total = 0
    for r in range(restarts):
        res, nodes = one_restart(rng)
        total += nodes
        if res is not None:
            return res, total, r + 1
    return None, total, restarts


if __name__ == "__main__":
    g = int(sys.argv[1])
    L = int(sys.argv[2])
    restarts = int(sys.argv[3]) if len(sys.argv) > 3 else 200
    limit = int(sys.argv[4]) if len(sys.argv) > 4 else 200_000
    t0 = time.time()
    res, nodes, used = solve_rand(g, L, restarts, limit)
    dt = time.time() - t0
    if res is None:
        print(f"g={g} L={L}: NO WITNESS in {used} restarts, {nodes} nodes ({dt:.1f}s)")
    else:
        els = [i for i in range(L + 1) if (res >> i) & 1]
        print(f"g={g} L={L}: SAT after {used} restarts, {nodes} nodes ({dt:.1f}s), size={len(els)}")
        print("S =", els)
