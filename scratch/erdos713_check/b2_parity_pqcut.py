"""Parity 2-sum with a dense bipartite subgraph of P_Q.

A subgraph of P_Q is F-free (F-freeness is monotone under edge deletion).  A
bipartite subgraph is also bipartite.  The parity 2-sum with K_{9,M} along an
edge is therefore 2-connected, bipartite and F-free, with W = Theta(M^2) and
e = e_bip + 9M.  With M = c N this gives a 2-connected high-W F-free graph at
coefficient (cut fraction) * (sqrt(3)/2) / (1+c)^{3/2}, still below sqrt(3)/2.
"""

import sys, random, time

sys.path.insert(0, r"scratch\erdos713_check")
import networkx as nx
from pq import build_pq
from satF import solve_subgraph


def pq_graph(j):
    F, verts, idx, adj, loops = build_pq(j)
    n = len(verts)
    G = nx.Graph()
    G.add_nodes_from(range(n))
    for i, a in enumerate(adj):
        for k in range(n):
            if (a >> k) & 1 and i < k:
                G.add_edge(i, k)
    return G


def bipartite_subgraph(G, seed=1):
    rng = random.Random(seed)
    color = {v: rng.randrange(2) for v in G}
    H = nx.Graph()
    H.add_nodes_from(G)
    for u, v in G.edges():
        if color[u] != color[v]:
            H.add_edge(u, v)
    return H, color


def parity_2sum_graphs(G1, G2, edge1, edge2):
    """Identify edge1=(u1,v1) in G1 with edge2=(u2,v2) in G2."""
    u1, v1 = edge1
    u2, v2 = edge2
    offset = G1.number_of_nodes()
    mapping = {}
    for x in G1:
        mapping[('a', x)] = x
    for x in G2:
        mapping[('b', x)] = offset + x
    mapping[('b', u2)] = u1
    mapping[('b', v2)] = v1
    keys = sorted(set(mapping.values()))
    kidx = {k: i for i, k in enumerate(keys)}
    out = [set() for _ in keys]
    for u, v in G1.edges():
        a, b = kidx[mapping[('a', u)]], kidx[mapping[('a', v)]]
        if a != b:
            out[a].add(b)
            out[b].add(a)
    for u, v in G2.edges():
        a, b = kidx[mapping[('b', u)]], kidx[mapping[('b', v)]]
        if a != b:
            out[a].add(b)
            out[b].add(a)
    return len(keys), out


def main():
    G = pq_graph(2)
    H, color = bipartite_subgraph(G)
    print(f"P_9 n={G.number_of_nodes()} e={G.number_of_edges()}; "
          f"bipartite subgraph e={H.number_of_edges()} "
          f"coeff={H.number_of_edges()/H.number_of_nodes()**1.5:.4f}", flush=True)
    # pick a crossing edge of H and an A-B edge of K_{9,12}
    e1 = next(iter(H.edges()))
    m = 12
    n2 = 9 + m
    G2 = nx.Graph()
    G2.add_nodes_from(range(n2))
    for a in range(9):
        for b in range(9, n2):
            G2.add_edge(a, b)
    e2 = (0, 9)
    n, nbr = parity_2sum_graphs(H, G2, e1, e2)
    e = sum(len(s) for s in nbr) // 2
    Gs = nx.Graph()
    Gs.add_nodes_from(range(n))
    for i, s in enumerate(nbr):
        for j in s:
            if i < j:
                Gs.add_edge(i, j)
    print(f"2-sum: n={n} e={e} biconnected={nx.is_biconnected(Gs)} "
          f"bipartite={nx.is_bipartite(Gs)} coeff={e/n**1.5:.4f} "
          f"W={9*m*(m-1)//2} W/n^2={9*m*(m-1)//2/n**2:.4f}", flush=True)
    st = time.time()
    mp = solve_subgraph(n, nbr)
    print(f"F={mp is not None} time={time.time()-st:.1f}s", flush=True)


if __name__ == "__main__":
    main()
