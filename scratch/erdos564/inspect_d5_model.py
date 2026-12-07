"""Inspect the SAT model for d=5,k=6 and its monochromatic 5-sets."""
from tournament_lca import triples, exists_mono
import itertools

d = 5
G = [
    [0, 1, 0, 1, 1],
    [1, 0, 1, 0, 1],
    [0, 0, 0, 1, 1],
    [0, 0, 1, 0, 1],
    [0, 0, 0, 0, 0],
]
print("symmetry check")
for u in range(d):
    for v in range(u + 1, d):
        kind = "sym" if G[u][v] == G[v][u] else "oriented"
        print((u, v), (G[u][v], G[v][u]), kind)
trips = triples(d)
N = 1 << d
# find all mono 5-sets
mono5 = []
for S in itertools.combinations(range(N), 5):
    cols = set()
    for a in range(5):
        x = S[a]
        for b in range(a+1, 5):
            y = S[b]
            u = (x ^ y).bit_length() - 1
            for c in range(b+1, 5):
                z = S[c]
                cols.add(G[u][(y ^ z).bit_length() - 1])
    if len(cols) == 1:
        mono5.append((S, cols.pop()))
print("number of mono 5-sets", len(mono5))
for S, b in mono5[:10]:
    a = [(S[i] ^ S[i+1]).bit_length() - 1 for i in range(4)]
    print(" ", S, "colour", b, "levels", a)
