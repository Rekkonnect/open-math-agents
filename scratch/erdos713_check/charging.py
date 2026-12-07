"""Exhaustive / random check of the finite charging inequalities.

Inequality A (note #1270133):
  S <= 3*C(n,2) - (2/3)|L| + sum_{p in M}(c(p)-3)_+ + (3/5)|{p in M: c(p)=3}|
where
  c(p) = codegree of pair p,
  completion of p = third vertex z (z not in p) with >=2 common neighbours
  with the pair (equivalently |N(z) cap N(p)| >= 2),
  M = pairs with >=2 completions, L = pairs with c(p) <= 2.

Inequality B (note #1272265):
  (2e)^2 <= n*(6*C(n,2) + 2e + 2W),  W = sum_{p in M} c(p).
"""

import random
from itertools import combinations


def check_graph(adj, n, verbose=False):
    # adj: list of int bitmasks, loops must be zero
    pairs = list(combinations(range(n), 2))
    c_of = {}
    comp = {}
    for u, v in pairs:
        C = adj[u] & adj[v]
        c = C.bit_count()
        c_of[(u, v)] = c
        cnt = 0
        for z in range(n):
            if z == u or z == v:
                continue
            if (adj[z] & C).bit_count() >= 2:
                cnt += 1
        comp[(u, v)] = cnt
    S = sum(c_of.values())
    L = sum(1 for p in pairs if c_of[p] <= 2)
    M = [p for p in pairs if comp[p] >= 2]
    M3 = sum(1 for p in M if c_of[p] == 3)
    excess = sum(max(0, c_of[p] - 3) for p in M)
    W = sum(c_of[p] for p in M)
    rhs = 3 * (n * (n - 1) // 2) - (2.0 / 3.0) * L + excess + (3.0 / 5.0) * M3
    okA = S <= rhs + 1e-12
    e = sum(a.bit_count() for a in adj) // 2
    okB = (2 * e) ** 2 <= n * (6 * (n * (n - 1) // 2) + 2 * e + 2 * W) + 1e-9
    if verbose:
        print("n", n, "e", e, "S", S, "L", L, "M", len(M), "M3", M3,
              "excess", excess, "W", W, "rhs", rhs, "A", okA, "B", okB)
    return okA, okB, dict(n=n, e=e, S=S, L=L, M=len(M), M3=M3, excess=excess,
                          W=W, rhs=rhs)


def from_edges(n, edges):
    adj = [0] * n
    for u, v in edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    return adj


def exhaustive(n):
    pairs = list(combinations(range(n), 2))
    bad = []
    count = 0
    for mask in range(1 << len(pairs)):
        adj = [0] * n
        m = mask
        i = 0
        while m:
            if m & 1:
                u, v = pairs[i]
                adj[u] |= 1 << v
                adj[v] |= 1 << u
            m >>= 1
            i += 1
        okA, okB, info = check_graph(adj, n)
        count += 1
        if not (okA and okB):
            bad.append((mask, info))
            if len(bad) > 5:
                break
    print(f"exhaustive n={n}: {count} graphs, failures={len(bad)}")
    for b in bad[:5]:
        print("  FAIL", b)
    return bad


def random_graphs(n, trials, seed=0):
    rng = random.Random(seed)
    pairs = list(combinations(range(n), 2))
    bad = 0
    worst = None
    for _ in range(trials):
        adj = [0] * n
        for u, v in pairs:
            if rng.random() < 0.5:
                adj[u] |= 1 << v
                adj[v] |= 1 << u
        okA, okB, info = check_graph(adj, n)
        if not (okA and okB):
            bad += 1
            print("  FAIL", info)
        if worst is None or info["rhs"] - info["S"] < worst[0]:
            worst = (info["rhs"] - info["S"], info)
    print(f"random n={n} trials={trials}: failures={bad}, tightest={worst}")


if __name__ == "__main__":
    exhaustive(3)
    exhaustive(4)
    exhaustive(5)
    exhaustive(6)
    for n in (7, 8, 9, 10):
        random_graphs(n, 300, seed=n)
