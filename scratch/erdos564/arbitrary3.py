"""Exhaustive d=3 check for arbitrary G : Fin 3 -> Fin 3 -> Bool.
Also random d=4.
"""
from tournament_lca import triples


def max_mono_bruteforce(d, G, trips):
    N = 1 << d
    # colours of all triples as bitmask: bit 0 = colour 0, bit 1 = colour 1
    tcol = {}
    for (x, y, z, u, w) in trips:
        tcol[(x, y, z)] = G[u][w]
    best = 0
    for mask in range(1 << N):
        size = mask.bit_count()
        if size <= best:
            continue
        verts = [i for i in range(N) if (mask >> i) & 1]
        ok = True
        for b in (0, 1):
            good = True
            for i in range(len(verts)):
                for j in range(i + 1, len(verts)):
                    for k in range(j + 1, len(verts)):
                        if tcol[(verts[i], verts[j], verts[k])] != b:
                            good = False
                            break
                    if not good: break
                if not good: break
            if good:
                ok = True
                break
        else:
            ok = False
        if ok:
            best = size
    return best


d = 3
trips = triples(d)
N = 1 << d
best_min = 99
cx = None
for bits in range(1 << (d * d)):
    G = [[0] * d for _ in range(d)]
    for u in range(d):
        for v in range(d):
            G[u][v] = (bits >> (u * d + v)) & 1
    m = max_mono_bruteforce(d, G, trips)
    if m < best_min:
        best_min = m
        cx = bits
        print("d=3 arbitrary G new min", m, "bits", bits)
print("d=3 arbitrary G min max mono", best_min, "witness", cx)
