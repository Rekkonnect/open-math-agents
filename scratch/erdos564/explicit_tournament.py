"""Explicit construction from the proof: for a tournament G and colour b,
build the max-Cartesian tree whose left/right subtrees are b-in / b-out
neighbours, read off the permutation, and produce the d+1 vertices.

Then test the *symmetric* variant: G(u,v)=G(v,u), i.e. a 2-coloured graph.
"""
from tournament_lca import *


def build_permutation(G, b):
    """Recursively: root = max element of S; left = b-in-neighbours of root
    inside S; right = b-out-neighbours.  Return in-order permutation."""
    d = len(G)
    out = []

    def rec(S):
        if not S:
            return
        v = max(S)
        left = sorted(u for u in S if u != v and G[u][v] == b)
        right = sorted(u for u in S if u != v and G[v][u] == b)
        assert len(left) + len(right) == len(S) - 1
        rec(left)
        out.append(v)
        rec(right)

    rec(list(range(d)))
    return out


def vertices_from_permutation(a):
    x = 0
    xs = [0]
    for lev in a:
        x ^= 1 << lev
        xs.append(x)
    return xs


def check_mono(xs, G, b):
    d = len(G)
    N = 1 << d
    assert all(0 <= x < N for x in xs)
    assert len(set(xs)) == len(xs)
    for i in range(len(xs)):
        for j in range(i + 1, len(xs)):
            for k in range(j + 1, len(xs)):
                x, y, z = xs[i], xs[j], xs[k]
                u = (x ^ y).bit_length() - 1
                v = (y ^ z).bit_length() - 1
                if G[u][v] != b:
                    return False, (i, j, k, u, v, G[u][v])
    return True, None


if __name__ == "__main__":
    import random
    rng = random.Random(99)
    for d in range(2, 9):
        for trial in range(5):
            G = random_tournament(d, rng)
            for b in (0, 1):
                a = build_permutation(G, b)
                xs = vertices_from_permutation(a)
                ok, why = check_mono(xs, G, b)
                if not ok:
                    print("FAIL", d, trial, b, a, why)
                    raise SystemExit
        print(f"d={d}: explicit tournament construction checked (size d+1={d+1})")
    # cyclic tournament
    for d in (5, 7, 9):
        G = cyclic_tournament(d)
        for b in (0, 1):
            a = build_permutation(G, b)
            xs = vertices_from_permutation(a)
            ok, why = check_mono(xs, G, b)
            print(f"cyclic d={d} b={b} perm={a} ok={ok} why={why}")
