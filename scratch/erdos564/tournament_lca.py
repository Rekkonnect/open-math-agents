"""Test the 2-colour LCA construction on a tournament of levels.

Vertices are 0..2^d-1.  For x<y<z, colour = G[level(x,y)][level(y,z)],
where G is a tournament on d vertices (G[v][u] = 1 - G[u][v]).

We look for the largest monochromatic set.  A set S of size < 3 is
vacuously monochromatic; we only care about size >= 3.
"""
from __future__ import annotations
import itertools
import random
import sys
from pysat.card import CardEnc, EncType
from pysat.formula import CNF
from pysat.solvers import Glucose3


def levels(d: int):
    N = 1 << d
    lev = [[0] * N for _ in range(N)]
    for x in range(N):
        for y in range(x + 1, N):
            lev[x][y] = (x ^ y).bit_length() - 1
    return lev


def triples(d: int):
    N = 1 << d
    lev = levels(d)
    out = []
    for x in range(N):
        for y in range(x + 1, N):
            u = lev[x][y]
            for z in range(y + 1, N):
                out.append((x, y, z, u, lev[y][z]))
    return out


def colour(tri, G):
    return G[tri[3]][tri[4]]


def exists_mono(n: int, trips, G, size: int, colour_value: int, solver_name="glucose"):
    """SAT: is there a set of >= size vertices all of whose triples have colour_value?"""
    cnf = CNF()
    # variable v+1 means vertex v is selected
    for (x, y, z, u, w) in trips:
        if G[u][w] != colour_value:
            cnf.append([-(x + 1), -(y + 1), -(z + 1)])
    top = n
    card = CardEnc.atleast(lits=list(range(1, n + 1)), bound=size,
                           top_id=top, encoding=EncType.seqcounter)
    cnf.extend(card.clauses)
    with Glucose3(bootstrap_with=cnf.clauses) as solver:
        if solver.solve():
            model = solver.get_model()
            return [v - 1 for v in model if 1 <= v <= n and model[v - 1] > 0]
    return None


def max_mono(d: int, G, upper: int | None = None, verbose=False):
    trips = triples(d)
    N = 1 << d
    if upper is None:
        upper = N
    best = 2  # any 2-set is vacuously mono; report at least 2
    for size in range(upper, 2, -1):
        found = None
        for b in (0, 1):
            s = exists_mono(N, trips, G, size, b)
            if s is not None:
                found = (b, s)
                break
        if found:
            best = size
            if verbose:
                print(f"  d={d} found mono {size} colour {found[0]}")
            break
    return best


def random_tournament(d: int, rng: random.Random):
    G = [[0] * d for _ in range(d)]
    for u in range(d):
        for v in range(u + 1, d):
            b = rng.randrange(2)
            G[u][v] = b
            G[v][u] = 1 - b
    return G


def cyclic_tournament(d: int):
    # vertex v beats v+1,...,v+(d-1)/2 mod d for odd d
    G = [[0] * d for _ in range(d)]
    for u in range(d):
        for v in range(d):
            if u != v:
                diff = (v - u) % d
                G[u][v] = 1 if 1 <= diff <= (d - 1) // 2 else 0
    return G


if __name__ == "__main__":
    mode = sys.argv[1] if len(sys.argv) > 1 else "small"
    if mode == "small":
        for d in (3, 4):
            best_min = 999
            best_G = None
            count = 0
            for bits in range(1 << (d * (d - 1) // 2)):
                G = [[0] * d for _ in range(d)]
                k = 0
                for u in range(d):
                    for v in range(u + 1, d):
                        b = (bits >> k) & 1
                        G[u][v] = b
                        G[v][u] = 1 - b
                        k += 1
                m = max_mono(d, G)
                count += 1
                if m < best_min:
                    best_min = m
                    best_G = [row[:] for row in G]
            print(f"d={d}: tournaments={count} min max-mono={best_min}")
            print("  G=", best_G)
    elif mode == "random":
        d = int(sys.argv[2])
        trials = int(sys.argv[3])
        rng = random.Random(12345 + d)
        worst = 999
        for t in range(trials):
            G = random_tournament(d, rng)
            m = max_mono(d, G, verbose=False)
            if m < worst:
                worst = m
                print(f"d={d} trial {t}: max mono {m}")
        print(f"d={d}: best over {trials} random tournaments = {worst}")
    elif mode == "cyclic":
        d = int(sys.argv[2])
        G = cyclic_tournament(d)
        print(f"d={d} cyclic max mono = {max_mono(d, G, verbose=True)}")
