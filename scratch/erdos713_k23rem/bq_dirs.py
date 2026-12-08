"""B_Q with whole directions removed (correct F_Q arithmetic).

B_Q(Q): points/blocks are (x, L) with x in F_Q and L a coset of the additive
subgroup F_3 = {0,1,2}, represented by its unique element with constant
coefficient 0.  Incidence: (x,LY) ~ (a,LB) iff LB = nonconst(a*x - LY).

A direction a consists of the Q/3 blocks (a, LB).  Every point has exactly one
neighbour of each direction, so keeping D directions gives e = D Q^2/3.

Keeping 2 directions gives max codegree <=2 (K_{2,3}-free, deletion-free).
Keeping 3 directions still has e = Q^2 = O(n) (linear).
This script keeps Q-k directions and SAT-tests the 29 deletion classes.
"""

import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent.parent / "erdos713_k2join"))
from jlib import *
from f3field import F3j


def bq_dirs(Q, dirs):
    j = 1
    while 3 ** j < Q:
        j += 1
    assert 3 ** j == Q, "Q must be a power of 3"
    F = F3j(j)
    elems = F.elems
    labels = [F.nonconst(x) for x in elems if x[0] == 0]
    # labels are exactly the elements with constant part 0; count Q/3
    P = len(labels)
    npts = Q * P
    nblk = len(dirs) * P
    n = npts + nblk
    adj = [0] * n
    apos = {a: i for i, a in enumerate(dirs)}
    for xi, x in enumerate(elems):
        for li, L in enumerate(labels):
            u = xi * P + li
            for a in dirs:
                B = F.nonconst(F.sub(F.mul(elems[a], x), L))
                bi = labels.index(B)
                v = npts + apos[a] * P + bi
                add_edge(adj, u, v)
    return adj, n


def main():
    Q = int(sys.argv[1]) if len(sys.argv) > 1 else 9
    k = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    dirs = list(range(Q - k))
    adj, n = bq_dirs(Q, dirs)
    e = edge_count(adj, n)
    print(f"B_Q(Q={Q}) dirs kept={len(dirs)} (removed {k}): n={n} e={e} coeff={e/n**1.5:.4f}")
    h = codeg_hist(adj, n)
    print(f"codegree histogram: {h}", flush=True)
    from probe import contains_any_deletion
    t0 = time.time()
    idx, pair, sol = contains_any_deletion(adj, n, conf_budget=300000)
    dt = time.time() - t0
    if idx is None:
        print(f"deletion: NONE (UNSAT all 29) in {dt:.1f}s")
    elif idx == "unknown":
        print(f"deletion: UNKNOWN on {pair} in {dt:.1f}s")
    else:
        print(f"deletion: PRESENT class {idx} pair {pair} in {dt:.1f}s")


if __name__ == "__main__":
    main()
