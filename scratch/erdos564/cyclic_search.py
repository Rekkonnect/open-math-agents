"""Search cyclic G on d levels: G(u,v) = f((v-u) mod d), f(0) irrelevant.

For each f, check whether the LCA colouring on 2^d vertices has a mono k-set.
"""
import sys
from cegis_lca import find_mono_set


def cyclic_G(d, mask):
    G = [[0] * d for _ in range(d)]
    for u in range(d):
        for v in range(d):
            if u != v:
                G[u][v] = (mask >> ((v - u) % d)) & 1
    return G


if __name__ == "__main__":
    d = int(sys.argv[1]) if len(sys.argv) > 1 else 7
    k = int(sys.argv[2]) if len(sys.argv) > 2 else 6
    print(f"cyclic search d={d} k={k}")
    good = []
    for mask in range(1 << d):
        # f(0) is irrelevant; skip duplicates
        if mask & 1:
            continue
        G = cyclic_G(d, mask)
        ok = True
        for b in (0, 1):
            if find_mono_set(d, G, k, b) is not None:
                ok = False
                break
        if ok:
            print("GOOD mask", mask, bin(mask))
            good.append(mask)
    print("done; good:", good)
