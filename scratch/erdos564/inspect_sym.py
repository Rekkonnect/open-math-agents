from symmetric_lca import *
from tournament_lca import triples, exists_mono

d = 4
G = symmetric_from_bits(d, 12)
print("G")
for row in G: print(row)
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
        print("binary", [format(v, f"0{d}b") for v in got[1]])
        a = [(got[1][i] ^ got[1][i+1]).bit_length() - 1 for i in range(len(got[1])-1)]
        print("levels", a)
        # verify all triples
        for i in range(len(got[1])):
            for j in range(i+1, len(got[1])):
                for k in range(j+1, len(got[1])):
                    x,y,z = got[1][i], got[1][j], got[1][k]
                    u = (x^y).bit_length()-1
                    v = (y^z).bit_length()-1
                    print("triple", (x,y,z), "levels", (u,v), "colour", G[u][v])
        break
