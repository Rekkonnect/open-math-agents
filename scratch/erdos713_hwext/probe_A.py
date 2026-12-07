"""Probe A: high-W extraction/trade-off.  Constant-codegree-3 graphs, cycle
blow-ups, and the finite high-W F-free catalogue.

Run: python scratch/erdos713_hwext/probe_A.py
"""

import sys, time, itertools
from itertools import combinations

sys.path.insert(0, r"scratch/erdos713_hwext")
from hwlib import (stats, fmt_stats, complete_bipartite, cycle_blowup,
                   has_F_sat, build_F, verify_F_mapping, nbrs_from_adj)


def constant_codegree_search(v, k, group="cyclic"):
    """Brute-force symmetric (v,k,3) difference set search in Z_v or Z_3^2 x Z_5.

    Returns a sorted tuple S (symmetric, 0 not in S, size k) with every nonzero
    difference having exactly 3 representations, or None.
    """
    if group == "cyclic":
        elems = list(range(v))
        def add(a, b): return (a + b) % v
        def neg(a): return (-a) % v
    else:  # Z_3 x Z_3 x Z_5, element (a,b,c)
        elems = [(a, b, c) for a in range(3) for b in range(3) for c in range(5)]
        def add(x, y): return ((x[0]+y[0]) % 3, (x[1]+y[1]) % 3, (x[2]+y[2]) % 5)
        def neg(x): return ((-x[0]) % 3, (-x[1]) % 3, (-x[2]) % 5)
    zero = 0 if group == "cyclic" else (0, 0, 0)
    # inverse pairs
    seen = set()
    pairs = []
    for x in elems:
        if x == zero or x in seen:
            continue
        y = neg(x)
        pairs.append((x, y))
        seen.add(x); seen.add(y)
    assert len(pairs) == (v - 1) // 2, (len(pairs), v)
    # need k even: choose k//2 pairs
    if k % 2:
        return None
    target = 3
    for chosen in combinations(range(len(pairs)), k // 2):
        S = []
        for idx in chosen:
            S.extend(pairs[idx])
        Sset = set(S)
        # difference counts
        lam = {}
        ok = True
        for a in S:
            for b in S:
                if a == b:
                    continue
                d = add(a, neg(b))
                lam[d] = lam.get(d, 0) + 1
                if lam[d] > target:
                    ok = False
                    break
            if not ok:
                break
        if ok and len(lam) == v - 1 and all(x == target for x in lam.values()):
            return tuple(sorted(S))
    return None


def cayley_graph(v, S, group="cyclic"):
    if group == "cyclic":
        elems = list(range(v))
        def add(a, b): return (a + b) % v
    else:
        elems = [(a, b, c) for a in range(3) for b in range(3) for c in range(5)]
        def add(x, y): return ((x[0]+y[0]) % 3, (x[1]+y[1]) % 3, (x[2]+y[2]) % 5)
    idx = {x: i for i, x in enumerate(elems)}
    n = v
    adj = [0] * n
    for i, x in enumerate(elems):
        for s in S:
            j = idx[add(x, s)]
            if j != i:
                adj[i] |= 1 << j
    return adj, n


def main():
    print("=" * 78)
    print("1. Constant-codegree-3 graphs (K5 and the possible (45,12,3) graph)")
    print("=" * 78)
    # K5
    adj, n = complete_bipartite(5, 0)  # empty; build K5 directly
    adj = [((1 << 5) - 1) ^ (1 << i) for i in range(5)]
    s = stats(adj, n)
    print("K5:", fmt_stats(s))
    print("  every pair has codegree 3; completions per pair:",
          s["comp_hist"])

    for group in ("cyclic", "z3z3z5"):
        t0 = time.time()
        S = constant_codegree_search(45, 12, group=group)
        print(f"(45,12,3) symmetric difference set in {group}: {S} "
              f"({time.time()-t0:.1f}s)")
        if S is not None:
            adj, n = cayley_graph(45, S, group=group)
            s = stats(adj, n)
            print("  Cayley graph:", fmt_stats(s))
            t0 = time.time()
            mp = has_F_sat(adj, n)
            print(f"  F present: {mp is not None}  ({time.time()-t0:.1f}s)")
            if mp:
                print("  verified:", verify_F_mapping(nbrs_from_adj(adj, n), mp))

    print()
    print("=" * 78)
    print("2. Cycle blow-ups C_{2k}[K_t]: coefficient t^.5/(2k)^.5; F test")
    print("=" * 78)
    results = []
    for k in range(2, 8):
        for t in range(2, 13):
            adj, n = cycle_blowup(k, t)
            if n > 60:
                continue
            s = stats(adj, n, do_completions=(n <= 40))
            results.append((k, t, n, s["coeff"], s["W"], s["W_over_n2"]))
            print(f"k={k:2d} t={t:2d} n={n:3d} e={s['e']:4d} "
                  f"coeff={s['coeff']:.4f} W={s['W']:7d} W/n^2={s['W_over_n2']:.3f}")
    print()
    print("Selected SAT F tests (n <= 50):")
    for (k, t) in [(2, 2), (2, 3), (2, 4), (2, 5), (3, 2), (3, 3), (3, 4),
                   (3, 5), (4, 3), (4, 4), (5, 3), (5, 4), (6, 4)]:
        adj, n = cycle_blowup(k, t)
        if n > 50:
            continue
        t0 = time.time()
        mp = has_F_sat(adj, n)
        print(f"  C_{2*k}[K_{t}] n={n} e={sum(a.bit_count() for a in adj)//2} "
              f"coeff={sum(a.bit_count() for a in adj)/2/n**1.5:.4f} "
              f"F={mp is not None} ({time.time()-t0:.1f}s)")

    print()
    print("=" * 78)
    print("3. Finite high-W F-free catalogue near the threshold")
    print("=" * 78)
    for (a, b, label) in [(9, 77, "K_{9,77}"), (9, 78, "K_{9,78}"),
                          (8, 8, "K_{8,8}"), (11, 11, "K_{11,11}"),
                          (9, 18, "K_{9,18}")]:
        adj, n = complete_bipartite(a, b)
        s = stats(adj, n)
        print(f"{label}:", fmt_stats(s))

    print()
    print("=" * 78)
    print("4. P_Q Q=9,27 exact statistics (reproduction)")
    print("=" * 78)
    sys.path.insert(0, r"scratch/erdos713_check")
    from pq import build_pq
    for j in (2, 3):
        F, verts, idx, adjq, loops = build_pq(j)
        n = len(verts)
        adj = [a & ~(1 << i) for i, a in enumerate(adjq)]
        s = stats(adj, n, do_completions=True)
        print(f"P_{F.q}:", fmt_stats(s))


if __name__ == "__main__":
    main()
