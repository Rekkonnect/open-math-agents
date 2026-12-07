"""Symmetric (graph-colouring) variant of the LCA construction:
chi(x,y,z) = c(level(x,y), level(y,z)) with c(u,v)=c(v,u).

Test the largest monochromatic set for small d and various c.
"""
from tournament_lca import *
import random


def symmetric_from_bits(d, bits):
    G = [[0] * d for _ in range(d)]
    k = 0
    for u in range(d):
        for v in range(u + 1, d):
            b = (bits >> k) & 1
            G[u][v] = G[v][u] = b
            k += 1
    return G


def max_mono_sym(d, G, upper=None):
    return max_mono(d, G, upper=upper, verbose=False)


if __name__ == "__main__":
    d = 4
    # all 2^6 = 64 graph colourings on 4 vertices
    best = 999
    for bits in range(1 << (d * (d - 1) // 2)):
        G = symmetric_from_bits(d, bits)
        m = max_mono_sym(d, G)
        if m < best:
            best = m
            print("d=4 new best", m, "bits", bits, "G", G)
    print("d=4 min max mono", best)
    for d in (5,):
        rng = random.Random(5)
        best = 999
        for t in range(50):
            G = [[0]*d for _ in range(d)]
            for u in range(d):
                for v in range(u+1, d):
                    b = rng.randrange(2)
                    G[u][v] = G[v][u] = b
            m = max_mono_sym(d, G)
            if m < best:
                best = m
                print("d=5 new best", m)
        print("d=5 best over random", best)
