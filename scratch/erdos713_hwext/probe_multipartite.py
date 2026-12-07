"""Complete multipartite finite window: F embeds iff the parts can be split
into two groups of sizes >=10 and >=12.  Test small F-free high-coefficient
multipartite graphs.

Run: python scratch/erdos713_hwext/probe_multipartite.py
"""
import sys, time, itertools
sys.path.insert(0, r"scratch/erdos713_hwext")
from hwlib import has_F_sat, stats, fmt_stats


def multipartite(parts):
    n = sum(parts)
    adj = [0] * n
    starts = []
    s = 0
    for p in parts:
        starts.append(s)
        s += p
    for i in range(n):
        pi = next(k for k in range(len(parts)) if starts[k] <= i < starts[k] + parts[k])
        for j in range(i + 1, n):
            pj = next(k for k in range(len(parts)) if starts[k] <= j < starts[k] + parts[k])
            if pi != pj:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    return adj, n


def has_good_split(parts):
    """Is there a subset of parts with sum >=10 and complement sum >=12?"""
    tot = sum(parts)
    best = None
    for mask in range(1 << len(parts)):
        s = sum(parts[k] for k in range(len(parts)) if mask >> k & 1)
        t = tot - s
        if (s >= 10 and t >= 12) or (s >= 12 and t >= 10):
            return True, (s, t)
    return False, None


def main():
    for parts in [(9, 9, 9), (9, 9, 2, 2), (9, 9, 3), (9, 9, 9, 2),
                  (9, 8, 8), (8, 8, 8), (9, 9, 1, 1), (9, 9, 9, 9)]:
        adj, n = multipartite(parts)
        good, split = has_good_split(parts)
        s = stats(adj, n)
        print(f"parts={parts} n={n} e={s['e']} coeff={s['coeff']:.4f} "
              f"good_split={good} {split} W={s['W']} W/n^2={s['W_over_n2']:.3f}",
              flush=True)
        if n <= 32:
            t0 = time.time()
            mp = has_F_sat(adj, n)
            print(f"  F={mp is not None} time={time.time()-t0:.1f}s", flush=True)


if __name__ == "__main__":
    main()
