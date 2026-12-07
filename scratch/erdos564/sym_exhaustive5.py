from symmetric_lca import *
from tournament_lca import triples, exists_mono

d = 5
N = 1 << d
trips = triples(d)
best = 999
best_bits = None
for bits in range(1 << (d * (d - 1) // 2)):
    G = symmetric_from_bits(d, bits)
    # find max mono by descending SAT
    m = 2
    for size in range(N, 2, -1):
        found = False
        for b in (0, 1):
            if exists_mono(N, trips, G, size, b) is not None:
                found = True
                break
        if found:
            m = size
            break
    if m < best:
        best = m
        best_bits = bits
        print("new best", best, "bits", bits)
print("FINAL d=5 min max mono", best, "bits", best_bits)
G = symmetric_from_bits(d, best_bits)
print(G)
