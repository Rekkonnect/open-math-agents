"""Partition a Furedi base into 3-limited packings and add one vertex per block.

If the base is partitioned into m blocks S_i of size s, each a 3-limited packing
(|S_i cap N(w)| <= 3 for every base vertex w), then adding x_i adjacent to S_i
keeps max codegree <= 3:
  * pairs {x_i, w}: codegree |S_i cap N(w)| <= 3;
  * pairs {w,w'}: base codegree <= 2 plus at most the one x_i of the block
    containing both w,w' (blocks are disjoint);
  * pairs {x_i,x_j}: S_i cap S_j = empty.
The host has n = n0 + m, e = e0 + m*s, and many codegree-3 pairs
(codegree-2 base pairs inside a block become codegree 3).

This script searches for such a partition by simulated annealing and tests
the resulting host for deletions.
"""

import sys
import random
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent.parent / "erdos713_k2join"))
sys.path.insert(0, str(Path(__file__).parent))
from jlib import *
from furedi import furedi
from probe import contains_any_deletion


def neighbours(adj, n):
    return [[v for v in range(n) if (adj[u] >> v) & 1] for u in range(n)]


def violation(block, nbrs, m, n):
    """Total of max(0, |S_i cap N(w)| - 3) over blocks i and vertices w."""
    cnt = [[0] * n for _ in range(m)]
    for v in range(n):
        i = block[v]
        for w in nbrs[v]:
            cnt[i][w] += 1
    tot = 0
    worst = 0
    for i in range(m):
        for w in range(n):
            if cnt[i][w] > 3:
                tot += cnt[i][w] - 3
            worst = max(worst, cnt[i][w])
    return tot, worst, cnt


def find_partition(adj, n, m, seed=1, steps=200000):
    """Simulated annealing for a partition into m equal blocks, each 3-limited."""
    assert n % m == 0
    s = n // m
    rng = random.Random(seed)
    nbrs = neighbours(adj, n)
    for restart in range(20):
        order = list(range(n))
        rng.shuffle(order)
        block = [0] * n
        for i in range(m):
            for v in order[i * s:(i + 1) * s]:
                block[v] = i
        tot, worst, cnt = violation(block, nbrs, m, n)
        best = (tot, list(block))
        T = 2.0
        for step in range(steps):
            if tot == 0:
                return block, 0
            # pick a violating (i,w)
            viol = [(i, w) for i in range(m) for w in range(n) if cnt[i][w] > 3]
            if not viol:
                return block, 0
            i, w = rng.choice(viol)
            # u in S_i adjacent to w (a contributor); v in another block not adjacent to w
            cand_u = [u for u in range(n) if block[u] == i and (adj[u] >> w) & 1]
            if not cand_u:
                continue
            u = rng.choice(cand_u)
            j = rng.randrange(m)
            if j == i:
                continue
            cand_v = [v for v in range(n) if block[v] == j and not ((adj[v] >> w) & 1)]
            if not cand_v:
                continue
            v = rng.choice(cand_v)
            # swap u and v
            block[u], block[v] = j, i
            # recompute affected counts: cnt[i][*] and cnt[j][*] change
            # full recompute is cheap at n=84 but do incremental for speed
            for x in nbrs[u]:
                cnt[i][x] -= 1
                cnt[j][x] += 1
            for x in nbrs[v]:
                cnt[j][x] -= 1
                cnt[i][x] += 1
            newtot = 0
            for ii in (i, j):
                for x in range(n):
                    if cnt[ii][x] > 3:
                        newtot += cnt[ii][x] - 3
            # newtot only covers i,j; oldtot similarly (other blocks unchanged)
            oldpart = 0
            # old contributions of i,j before the swap are unknown now; approximate
            # by recomputing the whole total occasionally
            newfull, newworst, _ = violation(block, nbrs, m, n)
            delta = newfull - tot
            if delta <= 0 or rng.random() < pow(2.718, -delta / max(T, 1e-6)):
                tot = newfull
                worst = newworst
                if tot < best[0]:
                    best = (tot, list(block))
            else:
                # rollback
                block[u], block[v] = i, j
                for x in nbrs[u]:
                    cnt[i][x] += 1
                    cnt[j][x] -= 1
                for x in nbrs[v]:
                    cnt[j][x] += 1
                    cnt[i][x] -= 1
            T *= 0.99995
        print(f"  restart {restart}: best violation {best[0]} (worst {worst})", flush=True)
        if best[0] == 0:
            return best[1], 0
    return best[1], best[0]


def build_host(adj0, n0, block, m):
    sizes = [0] * m
    for b in block:
        sizes[b] += 1
    adj = list(adj0) + [0] * m
    for v in range(n0):
        add_edge(adj, v, n0 + block[v])
    return adj, n0 + m


def main():
    q = int(sys.argv[1]) if len(sys.argv) > 1 else 13
    m = int(sys.argv[2]) if len(sys.argv) > 2 else 7
    adj0, n0, _ = furedi(q, 2)
    print(f"base q={q}: n={n0} e={edge_count(adj0,n0)} blocks={m} size={n0//m}", flush=True)
    t0 = time.time()
    block, viol = find_partition(adj0, n0, m, seed=1, steps=100000)
    print(f"partition: violation={viol} in {time.time()-t0:.1f}s", flush=True)
    if viol != 0:
        print("FAILED to find a valid partition")
        return
    adj, n = build_host(adj0, n0, block, m)
    e = edge_count(adj, n)
    h = codeg_hist(adj, n)
    print(f"host: n={n} e={e} coeff={e/n**1.5:.4f} maxcodeg={max(h)}", flush=True)
    print(f"codegree histogram: {h}", flush=True)
    print(f"p3={h.get(3,0)} ratio p3/n^1.5={h.get(3,0)/n**1.5:.3f}", flush=True)
    t0 = time.time()
    idx, pair, sol = contains_any_deletion(adj, n, conf_budget=300000)
    print(f"deletion={idx} {pair} ({time.time()-t0:.1f}s)", flush=True)


if __name__ == "__main__":
    main()
