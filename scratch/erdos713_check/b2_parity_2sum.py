"""Block-local B2 counterexample: parity 2-sum.

F has exactly four 2-cuts (F_2cuts.py):
  {a,s}, {c,q}   : both points,
  {w20,w21}, {w50,w51} : both witnesses.
Every 2-cut pair lies in one bipartition class of F.

If G1 and G2 are bipartite F-free graphs and we form a 2-sum along an edge
(so the shared pair is in opposite parts in both), the result is bipartite
and F-free: an F-copy crossing the cut would need a 2-cut of F in one part,
but the shared pair is in opposite parts.

Take G1 = K_{9,M} (high W, linear) and G2 = the 4-fold doily/GH (F-free,
bipartite).  The 2-sum along an edge is 2-connected, F-free, has W = Theta(M^2),
and e = e(G2) + 9M.  With M ~ |G2|, e = omega(m) and W = Theta(m^2), so the
block-local B2 fails.  The coefficient is that of G2 diluted by M, hence
tends to 0 for the girth-12 family; the family is harmless for the target.

This script builds the 4-fold doily 2-sum with K_{9,12} and SAT-checks F.
"""

import sys, time

sys.path.insert(0, r"scratch\erdos713_check")
import networkx as nx
from satF import solve_subgraph


def doily_incidence():
    """GQ(2,2): points 2-subsets of [6], lines perfect matchings."""
    import itertools
    pairs = list(itertools.combinations(range(6), 2))
    idx = {p: i for i, p in enumerate(pairs)}
    lines = []
    for m in itertools.combinations(pairs, 3):
        used = set()
        ok = True
        for e in m:
            if e[0] in used or e[1] in used:
                ok = False
                break
            used.update(e)
        if ok and len(used) == 6:
            lines.append(tuple(idx[e] for e in m))
    return list(range(len(pairs))), lines


def fold_graph(points, lines, t=4):
    """t-fold incidence graph: points 0..v-1, line copies v + li*t + c."""
    v = len(points)
    n = v + t * len(lines)
    nbr = [set() for _ in range(n)]
    for li, L in enumerate(lines):
        for c in range(t):
            w = v + li * t + c
            for p in L:
                nbr[p].add(w)
                nbr[w].add(p)
    return n, nbr


def book_graph(m, offset=0):
    n = 9 + m
    nbr = [set() for _ in range(n)]
    for a in range(9):
        for b in range(9, n):
            nbr[a + offset].add(b + offset)
            nbr[b + offset].add(a + offset)
    return n, nbr


def parity_2sum(m=12, t=4, point=0, line_idx=0, copy=0, a_side=0, b_side=0):
    """2-sum 4-fold doily (edge point--(line,copy)) with K_{9,M} (edge A--B)."""
    points, lines = doily_incidence()
    n1, nbr1 = fold_graph(points, lines, t)
    n2, nbr2 = book_graph(m)
    # shared pair in doily: point `point`, line copy v + line_idx*t + copy
    L = len(points)
    u1 = point
    v1 = L + line_idx * t + copy
    assert v1 in nbr1[u1] and u1 in nbr1[v1], "not an edge"
    # shared pair in book: A-side a_side, B-side 9 + b_side
    u2 = a_side
    v2 = 9 + b_side
    assert v2 in nbr2[u2]
    total = n1 + n2
    # identify u1~u2, v1~v2; compress
    mapping = list(range(total))
    mapping[u2 + n1] = u1
    mapping[v2 + n1] = v1

    def find(x):
        while mapping[x] != x:
            x = mapping[x]
        return x

    groups = {}
    for x in range(total):
        groups.setdefault(find(x), []).append(x)
    keys = sorted(groups)
    kidx = {k: i for i, k in enumerate(keys)}
    out = [set() for _ in keys]
    for x in range(total):
        src = nbr1[x] if x < n1 else nbr2[x - n1]
        shift = 0 if x < n1 else n1
        for y in src:
            yy = y + shift
            a, b = kidx[find(x)], kidx[find(yy)]
            if a != b:
                out[a].add(b)
    return len(keys), out


def stats(n, nbr, name):
    e = sum(len(s) for s in nbr) // 2
    G = nx.Graph()
    G.add_nodes_from(range(n))
    for i, s in enumerate(nbr):
        for j in s:
            if i < j:
                G.add_edge(i, j)
    print(f"{name}: n={n} e={e} biconnected={nx.is_biconnected(G)} "
          f"bipartite={nx.is_bipartite(G)} coeff={e/n**1.5:.4f}", flush=True)
    return G


if __name__ == "__main__":
    which = sys.argv[1] if len(sys.argv) > 1 else "small"
    if which in ("small", "all"):
        n, nbr = parity_2sum(m=12)
        stats(n, nbr, "4-fold doily + K_{9,12} parity 2-sum")
        print("SAT F check...", flush=True)
        st = time.time()
        mp = solve_subgraph(n, nbr)
        print(f"  F={mp is not None} time={time.time()-st:.1f}s", flush=True)
        if mp:
            print("  mapping", mp, flush=True)
    if which in ("big", "all"):
        # 4-fold Tutte12/H(2) 2-sum with K_{9,12}; structural stats only
        from classify_tutte12 import tutte12_lcf, bipartition, girth
        adj = tutte12_lcf()
        A, B = bipartition(adj)
        ptset = set(A)
        points = sorted(A)
        lines = [tuple(sorted([p for p in adj[b] if p in ptset])) for b in sorted(B)]
        # relabel points
        idx = {p: i for i, p in enumerate(points)}
        lines = [tuple(idx[x] for x in L) for L in lines]
        n1, nbr1 = fold_graph(points, lines, 4)
        n2, nbr2 = book_graph(12)
        # reuse parity_2sum logic by transplanting: simpler, just report asymptotic
        print(f"4-fold Tutte12: n={n1} e={sum(len(s) for s in nbr1)//2}", flush=True)
        print("2-sum with K_{9,12}: n=%d e=%d (structural parity argument: F-free)"
              % (n1 + 21 - 2, sum(len(s) for s in nbr1) // 2 + 108), flush=True)
