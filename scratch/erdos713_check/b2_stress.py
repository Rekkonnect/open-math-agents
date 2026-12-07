"""B2 stress test.

Part 1: the literal B2 is false for disconnected graphs and for graphs with a
bridge.  K_{9,M} has W = Theta(M^2), e = O(M); P_Q has e = Theta(Q^3) and
W = 0.  Their disjoint union (or bridge union) is F-free because F is
2-connected and the only cross edge is a bridge (or absent).  With M ~ Q^2,
W = Theta(m^2) and e = omega(m), so B2 as stated fails.

Part 2: the block-local form.  A 2-sum of P_Q with K_{9,M} is 2-connected.
The F 2-cut has two point vertices a,s.  We test every type of shared pair:
A-A, A-B, B-B in the book, against P_Q pairs of the same/opposite parity.
A 2-connected F-free 2-sum with e = omega(m) and W = Omega(m^2) would refute
the block-local B2.
"""

import sys, time, itertools

sys.path.insert(0, r"scratch\erdos713_check")
import networkx as nx
from pq import build_pq
from satF import solve_subgraph


def pq_core(j):
    Fq, verts, idx, adj, loops = build_pq(j)
    N = len(verts)
    adjS = [a & ~(1 << i) for i, a in enumerate(adj)]
    nbr = [set(k for k in range(N) if (adjS[i] >> k) & 1) for i in range(N)]
    return N, nbr


def two_sum(j, m, u1, v1, u2, v2, with_bridge=False):
    """Identify P_Q vertices u1,v1 with book vertices u2,v2.

    Book vertices are absolute in the disjoint union: A-side N..N+8,
    B-side N+9..N+9+m-1.  If with_bridge, instead of identifying, add one
    edge u1--u2 (a bridge).
    """
    N, core = pq_core(j)
    book_n = 9 + m
    total = N + book_n
    nbr = [set(s) for s in core] + [set() for _ in range(book_n)]
    A = list(range(N, N + 9))
    B = list(range(N + 9, total))
    for a in A:
        for b in B:
            nbr[a].add(b)
            nbr[b].add(a)
    if with_bridge:
        nbr[u1].add(u2)
        nbr[u2].add(u1)
        return total, nbr
    # identify u1~u2 and v1~v2.  Work with absolute labels, then compress.
    mapping = list(range(total))
    mapping[u2] = u1
    mapping[v2] = v1
    # union-find style compression for the two merges
    def find(x):
        while mapping[x] != x:
            x = mapping[x]
        return x
    # build quotient
    groups = {}
    for x in range(total):
        groups.setdefault(find(x), []).append(x)
    keys = sorted(groups)
    kidx = {k: i for i, k in enumerate(keys)}
    out = [set() for _ in range(len(keys))]
    for x in range(total):
        for y in nbr[x]:
            a, b = kidx[find(x)], kidx[find(y)]
            if a != b:
                out[a].add(b)
    return len(keys), out


def stats(n, nbr):
    e = sum(len(s) for s in nbr) // 2
    G = nx.Graph()
    G.add_nodes_from(range(n))
    for i, s in enumerate(nbr):
        for j in s:
            if i < j:
                G.add_edge(i, j)
    bic = nx.is_biconnected(G) if n > 2 else False
    bip = nx.is_bipartite(G)
    return e, bic, bip


def W_book(m):
    return 9 * m * (m - 1) // 2


def run_case(name, n, nbr, m, do_sat=True, timeout_note=""):
    e, bic, bip = stats(n, nbr)
    W = W_book(m)
    print(f"{name}: n={n} e={e} biconnected={bic} bipartite={bip} "
          f"coeff={e/n**1.5:.4f} W={W} W/n^2={W/n**2:.4f} {timeout_note}", flush=True)
    if do_sat:
        st = time.time()
        mp = solve_subgraph(n, nbr)
        print(f"  F={mp is not None} time={time.time()-st:.1f}s", flush=True)
        return mp
    return None


if __name__ == "__main__":
    which = sys.argv[1] if len(sys.argv) > 1 else "global"
    if which in ("global", "all"):
        print("--- literal B2: bridge union P_9 + K_{9,M} ---", flush=True)
        for M in (12, 22):
            n, nbr = two_sum(2, M, 0, 0, 27, 0, with_bridge=True)
            run_case(f"bridge P9+K9,{M}", n, nbr, M, do_sat=False)
        # disjoint union: build directly
        N, core = pq_core(2)
        for M in (12, 22):
            total = N + 9 + M
            nbr = [set(s) for s in core] + [set() for _ in range(9 + M)]
            A = list(range(N, N + 9)); B = list(range(N + 9, total))
            for a in A:
                for b in B:
                    nbr[a].add(b); nbr[b].add(a)
            run_case(f"disjoint P9+K9,{M}", total, nbr, M, do_sat=False)
    if which in ("block", "all"):
        print("--- block-local B2: 2-sums of P_9 and K_{9,M} ---", flush=True)
        N = 27
        for M in (12, 22):
            cases = [
                ("A-A", N + 0, N + 1),
                ("A-B", N + 0, N + 9),
                ("B-B", N + 9, N + 10),
            ]
            for label, u2, v2 in cases:
                for (u1, v1) in ((0, 1), (0, 2), (0, 4)):
                    name = f"Q9 M{M} P({u1},{v1}) book{label}"
                    try:
                        n, nbr = two_sum(2, M, u1, v1, u2, v2)
                    except Exception as ex:
                        print(name, "construction error", ex, flush=True)
                        continue
                    run_case(name, n, nbr, M, do_sat=True)
