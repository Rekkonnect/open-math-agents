"""Search for / build symmetric lambda=3 designs (triplanes) from difference
sets, and deletion-test their incidence graphs.

A (v,k,3) difference set D in a group G (|G|=v):
  every nonzero group element occurs exactly 3 times among d1-d2, d1!=d2.
The incidence graph of the development has v points, v blocks, block size k,
max codegree 3 (point pairs on 3 blocks, block pairs in 3 points).
"""

import sys
import time
from itertools import combinations
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent.parent / "erdos713_k2join"))
from jlib import *


def difference_multiset(D, v, group="cyclic"):
    from collections import Counter
    c = Counter()
    for a in D:
        for b in D:
            if a == b:
                continue
            if group == "cyclic":
                c[(a - b) % v] += 1
            else:
                # group is Z_p x Z_q encoded as a*p? not used yet
                raise ValueError
    return c


def is_difference_set(D, v, lam=3, group="cyclic"):
    c = difference_multiset(D, v, group)
    return len(c) == v - 1 and all(c[d] == lam for d in range(1, v))


def develop_cyclic(D, v):
    """Point set Z_v; block j = D + j. Incidence graph, 2v vertices."""
    n = 2 * v
    adj = [0] * n
    for j in range(v):
        for d in D:
            add_edge(adj, (d + j) % v, v + j)
    return adj, n


def test_graph(adj, n, name):
    e = edge_count(adj, n)
    print(f"{name}: n={n} e={e} coeff={e/n**1.5:.4f}")
    h = codeg_hist(adj, n)
    print(f"  codegree histogram: {h}", flush=True)
    from probe import contains_any_deletion
    t0 = time.time()
    idx, pair, sol = contains_any_deletion(adj, n, conf_budget=300000)
    dt = time.time() - t0
    if idx is None:
        print(f"  deletion: NONE (UNSAT all 29) in {dt:.1f}s")
    elif idx == "unknown":
        print(f"  deletion: UNKNOWN on {pair} in {dt:.1f}s")
    else:
        print(f"  deletion: PRESENT class {idx} pair {pair} in {dt:.1f}s")


def cubic_residues_31():
    cubes = {pow(a, 3, 31) for a in range(1, 31)}
    return sorted(cubes)


def quartic_residues_53():
    fourths = {pow(a, 4, 53) for a in range(1, 53)}
    return sorted(fourths)


def singer_15():
    # multiplicative subgroup of F_16^* of order 15, acting on PG(3,2);
    # use a primitive polynomial t^4+t+1 over F_2 and norm-one elements.
    # Simpler: brute force a (15,7,3) difference set in Z_15.
    from itertools import combinations
    for D in combinations(range(15), 7):
        if is_difference_set(D, 15):
            return list(D)
    return None


def main():
    print("cubic residues mod 31:", cubic_residues_31())
    D31 = cubic_residues_31()
    print("  size", len(D31), "difference set:", is_difference_set(D31, 31))
    if is_difference_set(D31, 31):
        test_graph(*develop_cyclic(D31, 31), name="triplane(31,10,3) cyclic cubic residues")

    print("quartic residues mod 53:", quartic_residues_53()[:10], "...")
    D53 = quartic_residues_53()
    print("  size", len(D53), "difference set:", is_difference_set(D53, 53))
    if is_difference_set(D53, 53):
        test_graph(*develop_cyclic(D53, 53), name="triplane(53,13,3) cyclic quartic residues")

    D15 = singer_15()
    print("(15,7,3) difference set:", D15)
    if D15:
        test_graph(*develop_cyclic(D15, 15), name="triplane(15,7,3) Singer")


if __name__ == "__main__":
    main()
