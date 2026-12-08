"""Bipartite coset host B_Q of Wang-Zhao (the D-free bipartite lower bound).

V = F_Q x (F_Q/F_3), two copies; (x,Y) in copy 0 is adjacent to (a,B) in
copy 1 iff Y+B = a*x.  n = 2 Q^2/3, e = Q * Q^2/3, coefficient sqrt(3)/(2 sqrt 2)
= 0.6124 for Q -> infinity.
"""

import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from jexlib import *
sys.path.insert(0, str(HERE.parent / "erdos713_check"))
from pq import GF, build_pq


def build_bq(j):
    F = GF(j)
    q = F.q
    from itertools import product
    cosets = [tuple(t) for t in product(range(3), repeat=j - 1)]
    verts = [(X, c) for X in F.elements() for c in cosets]
    idx = {v: i for i, v in enumerate(verts)}
    N = len(verts)
    n = 2 * N
    adj = [0] * n
    # copy 0: i; copy 1: N+i
    for i, (X, c) in enumerate(verts):
        for A in F.elements():
            t = F.coset(F.mul(A, X))
            cprime = tuple((t[k] - c[k]) % 3 for k in range(j - 1))
            k = idx[(A, cprime)]
            add_edge(adj, i, N + k)
    return adj, n


if __name__ == "__main__":
    j = int(sys.argv[1]) if len(sys.argv) > 1 else 2
    adj, n = build_bq(j)
    e = edge_count(adj, n)
    print(f"B_Q Q=3^{j}: n={n} e={e} coeff={e/n**1.5:.4f}", flush=True)
    from jlib import codeg_hist
    print("codegree hist", codeg_hist(adj, n), flush=True)
    res = find_deletion(adj, n)
    if res is None:
        print("deletion: NONE", flush=True)
    elif res[0] == "unknown":
        print("deletion: UNKNOWN", res[1], flush=True)
    else:
        print(f"deletion: class {res[0]} pair {res[1]}", flush=True)
