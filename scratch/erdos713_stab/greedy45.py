"""Greedy F-hitting in the 78 srg(45,12,3,3) graphs.

Start from the full 45-vertex constant-codegree-3 graph (which contains F,
verified in srg45.py).  Repeatedly find an F copy and delete one of its
vertices, until the induced subgraph is F-free.  The result is a maximal
F-free induced subgraph: maximum codegree at most 3, F-free, and as dense as
the greedy order allows.

If such a subgraph had e/n^{3/2} > sqrt(3)/2 and W = Theta(n^2), it would be a
finite counterexample to the W-ext upper bound (at one n).  We record the best
coefficient and the best W/n^2 over many deletion orders.

Run: python scratch/erdos713_stab/greedy45.py [trials-per-graph]
"""
import random
import sys
import time

sys.path.insert(0, "scratch/erdos713_stab")
from fourlemma_hosts import find_F
from srg45 import parse_graphs, RAW


def induced(adj, S):
    """adj is the boolean 45x45 matrix from srg45.parse_graphs."""
    order = sorted(S)
    pos = {u: i for i, u in enumerate(order)}
    m = len(order)
    hadj = [set() for _ in range(m)]
    for u in order:
        row = adj[u]
        for v in range(len(row)):
            if row[v] and v in pos:
                hadj[pos[u]].add(pos[v])
    return order, hadj


def stats(adj):
    n = len(adj)
    e = sum(len(a) for a in adj) // 2
    M = W = 0
    for i in range(n):
        for j in range(i + 1, n):
            C = adj[i] & adj[j]
            if C:
                cnt = sum(1 for z in range(n)
                          if z != i and z != j and len(adj[z] & C) >= 2)
                if cnt >= 2:
                    M += 1
                    W += len(C)
    return dict(n=n, e=e, M=M, W=W,
                coeff=e / n ** 1.5 if n else 0, Wn2=W / (n * n) if n else 0)


def greedy(adj, rng, mode="random"):
    S = set(range(45))
    while True:
        order, h = induced(adj, S)
        sat, mapping, el = find_F(h)
        if sat is False:
            return S, h, stats(h)
        used = sorted({order[i] for i in mapping.values()})
        if mode == "random":
            choice = rng.choice(used)
        elif mode == "lowdeg":
            choice = min(used, key=lambda u: len(adj[u]))
        elif mode == "highdeg":
            choice = max(used, key=lambda u: len(adj[u]))
        else:
            choice = rng.choice(used)
        S.remove(choice)


def main():
    trials = int(sys.argv[1]) if len(sys.argv) > 1 else 2
    rng = random.Random(713713)
    graphs = parse_graphs(RAW)
    out = []
    best_coeff = None
    best_W = None
    t0 = time.time()
    for gi, adj in enumerate(graphs):
        for tr in range(trials):
            mode = ["random", "lowdeg", "highdeg"][tr % 3]
            S, h, s = greedy(adj, rng, mode)
            line = (f"graph={gi} trial={tr} mode={mode} |S|={s['n']} e={s['e']} "
                    f"coeff={s['coeff']:.4f} W={s['W']} W/n^2={s['Wn2']:.4f} M={s['M']}")
            out.append(line)
            if best_coeff is None or s["coeff"] > best_coeff[3]["coeff"]:
                best_coeff = (gi, tr, mode, s, sorted(S))
            if best_W is None or s["W"] > best_W[3]["W"]:
                best_W = (gi, tr, mode, s, sorted(S))
            print(line, flush=True)
        if time.time() - t0 > 2400:
            out.append("time cap reached")
            break
    out.append(f"best coeff: graph={best_coeff[0]} trial={best_coeff[1]} mode={best_coeff[2]} "
               f"{best_coeff[3]}")
    out.append(f"  S={best_coeff[4]}")
    out.append(f"best W: graph={best_W[0]} trial={best_W[1]} mode={best_W[2]} {best_W[3]}")
    out.append(f"  S={best_W[4]}")
    open("scratch/erdos713_stab/greedy45.out", "w", encoding="utf-8").write("\n".join(out) + "\n")
    print("wrote scratch/erdos713_stab/greedy45.out")


if __name__ == "__main__":
    main()
