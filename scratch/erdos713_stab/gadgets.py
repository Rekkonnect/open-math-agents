"""Max-codegree-3 F-free gadgets with multiple completions (attack A).

The exact constant-codegree-3 graphs are K5 and the 78 srg(45,12,3,3)
graphs.  All 78 contain F; K5 is F-free.  This script tests how K5 can be
used as a gadget without creating F and without exceeding codegree 3.

* WINDMILL(t): t copies of K5 sharing one common vertex.  Every pair has at
  most 3 common neighbours (pairs in different blades share only the centre),
  and each centre-blade pair has exactly 3 completions.  W = 30 t, n = 4t+1.
  The family is linear-W (W = 7.5 n) and, if F-free, shows that 3-completion
  pairs alone are not an F obstruction.

* DISJOINT(t): t disjoint K5's.  W = 30 t, n = 5t.

* K5 + P_Q (one shared vertex): max codegree 3, W = 30 + O(1), n = N+4.

Run: python scratch/erdos713_stab/gadgets.py
"""
import sys

sys.path.insert(0, "scratch/erdos713_stab")
from fourlemma_hosts import find_F
from stability_counterexample import build_pq


def windmill(t):
    # vertices: 0 = centre; blade i has 4 vertices 1+4i .. 4+4i
    n = 4 * t + 1
    adj = [set() for _ in range(n)]
    for i in range(t):
        blade = [0] + [1 + 4 * i + k for k in range(4)]
        for a in blade:
            for b in blade:
                if a != b:
                    adj[a].add(b)
    return n, adj


def disjoint_k5(t):
    n = 5 * t
    adj = [set() for _ in range(n)]
    for i in range(t):
        blade = [5 * i + k for k in range(5)]
        for a in blade:
            for b in blade:
                if a != b:
                    adj[a].add(b)
    return n, adj


def stats(adj):
    n = len(adj)
    maxc = 0
    cdist = {}
    for i in range(n):
        for j in range(i + 1, n):
            c = len(adj[i] & adj[j])
            maxc = max(maxc, c)
            cdist[c] = cdist.get(c, 0) + 1
    # completions
    M = W = 0
    compdist = {}
    for i in range(n):
        for j in range(i + 1, n):
            C = adj[i] & adj[j]
            cnt = sum(1 for z in range(n)
                      if z != i and z != j and len(adj[z] & C) >= 2)
            compdist[cnt] = compdist.get(cnt, 0) + 1
            if cnt >= 2:
                M += 1
                W += len(C)
    return dict(n=n, e=sum(len(a) for a in adj) // 2, maxc=maxc,
                cdist=dict(sorted(cdist.items())),
                compdist=dict(sorted(compdist.items())), M=M, W=W)


def main():
    out = []
    for t in (1, 2, 3, 4, 5, 6, 7, 8):
        n, adj = windmill(t)
        s = stats(adj)
        sat, mapping, el = find_F(adj)
        line = (f"windmill t={t}: n={s['n']} e={s['e']} maxcodeg={s['maxc']} "
                f"cdist={s['cdist']} compdist={s['compdist']} M={s['M']} W={s['W']} "
                f"F={'YES' if sat else 'NO'} ({el:.2f}s) W/n^2={s['W']/s['n']**2:.4f}")
        print(line, flush=True)
        out.append(line)
    for t in (1, 2, 3, 4, 5):
        n, adj = disjoint_k5(t)
        s = stats(adj)
        sat, mapping, el = find_F(adj)
        line = (f"disjoint K5 t={t}: n={s['n']} e={s['e']} maxcodeg={s['maxc']} "
                f"W={s['W']} F={'YES' if sat else 'NO'} ({el:.2f}s)")
        print(line, flush=True)
        out.append(line)
    # one K5 sharing a vertex with P_27 (and P_9)
    for j in (2, 3):
        F, verts, adjbits, loops = build_pq(j)
        N = len(verts)
        n = N + 4
        adj = [set() for _ in range(n)]
        for i in range(N):
            for k in range(n):
                if k < N and k != i and (adjbits[i] >> k) & 1:
                    adj[i].add(k)
        # blade: shared vertex 0 with 4 new vertices N..N+3
        blade = [0] + [N + k for k in range(4)]
        for a in blade:
            for b in blade:
                if a != b:
                    adj[a].add(b)
        s = stats(adj)
        sat, mapping, el = find_F(adj)
        line = (f"P{3**j}+K5 shared: n={s['n']} e={s['e']} maxcodeg={s['maxc']} "
                f"W={s['W']} F={'YES' if sat else 'NO'} ({el:.2f}s) "
                f"coeff={s['e']/s['n']**1.5:.4f} W/n^2={s['W']/s['n']**2:.5f}")
        print(line, flush=True)
        out.append(line)
    open("scratch/erdos713_stab/gadgets.out", "w", encoding="utf-8").write("\n".join(out) + "\n")


if __name__ == "__main__":
    main()
