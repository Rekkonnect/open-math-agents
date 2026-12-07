"""Explicit girth-12 host: the Tutte 12-cage (incidence graph of H(2)).

LCF notation (Wikipedia):
[17, 27, -13, -59, -35, 35, -11, 13, -53, 53, -27, 21, 57, 11, -21, -57, 59, -17]^7

The graph has 126 vertices, 189 edges, is cubic bipartite and has girth 12.
Its two bipartition classes are the 63 points and 63 lines of the split
Cayley hexagon H(2), each line through 3 points.

The abstract partition lemma then proves that the 4-fold graph is F-free;
we also run the direct F-hexagon search on the 1-fold incidence structure.
"""

import sys, itertools
from collections import deque

sys.path.insert(0, r"scratch\erdos713_check")
from classify_designs import Incidence, find_hexagon


LCF = [17, 27, -13, -59, -35, 35, -11, 13, -53, 53, -27, 21, 57, 11, -21, -57, 59, -17]
REPEAT = 7


def tutte12_lcf():
    seq = LCF * REPEAT
    n = len(seq)
    assert n == 126, n
    adj = [set() for _ in range(n)]
    for i, a in enumerate(seq):
        j = (i + a) % n
        if j == i:
            raise ValueError(f"loop at {i}")
        adj[i].add(j)
        adj[j].add(i)
    # Hamiltonian cycle
    for i in range(n):
        j = (i + 1) % n
        adj[i].add(j)
        adj[j].add(i)
    return adj


def girth(adj):
    n = len(adj)
    best = 10 ** 9
    for s in range(n):
        dist = [-1] * n
        parent = [-1] * n
        dist[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            for v in adj[u]:
                if dist[v] == -1:
                    dist[v] = dist[u] + 1
                    parent[v] = u
                    q.append(v)
                elif parent[u] != v:
                    cand = dist[u] + dist[v] + 1
                    if cand < best:
                        best = cand
    return best


def bipartition(adj):
    n = len(adj)
    color = [-1] * n
    for s in range(n):
        if color[s] != -1:
            continue
        color[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            for v in adj[u]:
                if color[v] == -1:
                    color[v] = color[u] ^ 1
                    q.append(v)
                elif color[v] == color[u]:
                    raise ValueError("not bipartite")
    return [i for i in range(n) if color[i] == 0], [i for i in range(n) if color[i] == 1]


def main():
    adj = tutte12_lcf()
    n = len(adj)
    e = sum(len(s) for s in adj) // 2
    degs = sorted(set(len(s) for s in adj))
    print(f"Tutte12 LCF: n={n} e={e} degrees={degs}", flush=True)
    g = girth(adj)
    print(f"girth={g}", flush=True)
    A, B = bipartition(adj)
    print(f"bipartition sizes: {len(A)}, {len(B)}", flush=True)
    # incidence structure: points A, lines B (each line has 3 points)
    points = sorted(A)
    idx = {p: i for i, p in enumerate(points)}
    lines = [tuple(idx[q] for q in adj[b]) for b in sorted(B)]
    assert all(len(L) == 3 for L in lines), sorted(set(len(L) for L in lines))
    # each point on 3 lines
    cnt = [0] * len(points)
    for L in lines:
        for p in L:
            cnt[p] += 1
    print(f"line sizes={sorted(set(len(L) for L in lines))} point degrees={sorted(set(cnt))}", flush=True)
    inc = Incidence(list(range(len(points))), lines)
    print(f"number of collinear triples: {len(inc.triple_line)}", flush=True)
    res = find_hexagon(inc, limit=1)
    print(f"F-hexagon in the 1-fold incidence graph: {'FOUND' if res else 'NONE'}", flush=True)
    if res:
        print([sorted(T) for T in res[0][0]], flush=True)
    # 4-fold parameters
    t = 4
    n4 = len(points) + t * len(lines)
    e4 = t * sum(len(L) for L in lines)
    print(f"4-fold: n={n4} e={e4} e/n={e4/n4:.3f} coeff={e4/n4**1.5:.5f}", flush=True)
    print("By the abstract partition lemma (only the star partition has girth >= 12,"
          " and the star needs 12 copies), the 4-fold is F-free.", flush=True)


if __name__ == "__main__":
    main()
