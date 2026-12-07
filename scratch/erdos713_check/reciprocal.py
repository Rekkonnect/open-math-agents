"""Search for a configuration where a healthy pair p={x,y} has a completion z
with c(x,z)>3 (the step queried in the lead's note #1270133)."""

import random
from itertools import combinations


def analyze(adj, n):
    pairs = list(combinations(range(n), 2))
    c = {}
    comps = {}
    for u, v in pairs:
        C = adj[u] & adj[v]
        c[(u, v)] = C.bit_count()
        zs = []
        for z in range(n):
            if z == u or z == v:
                continue
            if (adj[z] & C).bit_count() >= 2:
                zs.append(z)
        comps[(u, v)] = zs
    found = []
    for (x, y) in pairs:
        if c[(x, y)] != 3 or len(comps[(x, y)]) != 1:
            continue
        z = comps[(x, y)][0]
        C = adj[x] & adj[y]
        wits = [k for k in range(n) if (C >> k) & 1]
        # health: every witness pair has codegree 3
        if any(c[tuple(sorted((a, b)))] != 3 for a, b in combinations(wits, 2)):
            continue
        if c[tuple(sorted((x, z)))] > 3:
            found.append((x, y, z, wits, c[tuple(sorted((x, z)))]))
    return found


def random_search(n, trials, seed=0):
    rng = random.Random(seed)
    pairs = list(combinations(range(n), 2))
    hits = 0
    for t in range(trials):
        p = rng.choice([0.3, 0.4, 0.5, 0.6, 0.7])
        adj = [0] * n
        for u, v in pairs:
            if rng.random() < p:
                adj[u] |= 1 << v
                adj[v] |= 1 << u
        f = analyze(adj, n)
        if f:
            hits += 1
            print(f"n={n} trial={t} p={p} hits={len(f)} example={f[0]}")
            return f, adj
    print(f"n={n} trials={trials}: no hit")
    return None, None


if __name__ == "__main__":
    for n in (7, 8, 9, 10, 11, 12):
        random_search(n, 2000, seed=n)
