"""Furedi's extremal K_{2,t+1}-free construction (JCTA 1996).

For a prime q with t | q-1, let H be the order-t subgroup of F_q^*.  Vertices
are the orbits of F_q^2 \\ {(0,0)} under scaling by H; two distinct classes
[a,b], [x,y] are adjacent iff a*x + b*y in H.  The graph is K_{2,t+1}-free and
has n = (q^2-1)/t vertices, degree q or q-1, so e/n^{3/2} -> sqrt(t)/2:
t=2 gives K_{2,3}-free at sqrt(2)/2 = 0.7071 (exact, Furedi),
t=3 gives K_{2,4}-free at sqrt(3)/2 = 0.8660 (exact, Furedi).

Loops (isotropic classes) are deleted, so the graph is simple.
"""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from jlib import *


def field_ops(q):
    def mul(a, b):
        return (a * b) % q

    def inv(a):
        return pow(a, q - 2, q)

    def power(a, k):
        r = 1
        while k:
            if k & 1:
                r = mul(r, a)
            a = mul(a, a)
            k >>= 1
        return r

    return mul, inv, power


def subgroup(q, t):
    if (q - 1) % t:
        raise ValueError(f"t={t} does not divide q-1={q-1}")
    mul, inv, power = field_ops(q)
    # find generator
    fac = []
    m = q - 1
    d = 2
    while d * d <= m:
        if m % d == 0:
            fac.append(d)
            while m % d == 0:
                m //= d
        d += 1
    if m > 1:
        fac.append(m)
    g = 2
    while any(power(g, (q - 1) // p) == 1 for p in fac):
        g += 1
    h = power(g, (q - 1) // t)
    H = set()
    x = 1
    for _ in range(t):
        H.add(x)
        x = mul(x, h)
    assert len(H) == t and 1 in H
    return H


def furedi(q, t):
    H = subgroup(q, t)
    mul, inv, power = field_ops(q)
    els = [(a, b) for a in range(q) for b in range(q) if (a, b) != (0, 0)]
    seen = {}
    classes = []
    for u in els:
        if u in seen:
            continue
        orb = [(mul(h, u[0]), mul(h, u[1])) for h in H]
        for v in orb:
            seen[v] = len(classes)
        classes.append(min(orb))
    n = len(classes)
    adj = [0] * n
    for i in range(n):
        ai, bi = classes[i]
        for j in range(i + 1, n):
            aj, bj = classes[j]
            ip = (ai * aj + bi * bj) % q
            if ip in H:
                add_edge(adj, i, j)
    return adj, n, classes


def main():
    t = int(sys.argv[1]) if len(sys.argv) > 1 else 2
    qs = [int(x) for x in sys.argv[2:]] or [7, 13]
    for q in qs:
        if (q - 1) % t or q < 2:
            print(f"skip q={q} t={t}")
            continue
        adj, n, classes = furedi(q, t)
        e = edge_count(adj, n)
        h = codeg_hist(adj, n)
        maxc = max(h)
        print(f"Furedi t={t} q={q}: n={n} e={e} coeff={e / n ** 1.5:.4f} "
              f"maxcodeg={maxc} codeg={h}", flush=True)
        jadj, jn = join_host(2, adj, n)
        print(f"   join: n={jn} e={edge_count(jadj, jn)} "
              f"coeff={edge_count(jadj, jn) / jn ** 1.5:.4f}", flush=True)


if __name__ == "__main__":
    main()
