from tournament_lca import *
import random

rng = random.Random(7)
for d in (4, 5):
    G = random_tournament(d, rng)
    print("d", d, "G")
    for row in G: print(" ", row)
    trips = triples(d)
    N = 1 << d
    for size in range(N, 2, -1):
        got = None
        for b in (0, 1):
            s = exists_mono(N, trips, G, size, b)
            if s is not None:
                got = (b, sorted(s))
                break
        if got:
            print("max", size, "colour", got[0], "set", got[1])
            print("  binary", [format(v, f"0{d}b") for v in got[1]])
            break
