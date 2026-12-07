from tournament_lca import *

for d in (5, 7):
    G = cyclic_tournament(d)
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
            print("d", d, "max", size, "colour", got[0])
            print("set", got[1])
            print("binary", [format(v, f"0{d}b") for v in got[1]])
            # levels of consecutive elements
            a = [(got[1][i] ^ got[1][i+1]).bit_length() - 1 for i in range(len(got[1])-1)]
            print("levels", a)
            break
