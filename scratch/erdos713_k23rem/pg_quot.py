"""Quotient of PG(2,Q) by an order-3 projectivity, a candidate dense
max-codegree-3 host.

tau: (x:y:z) -> (x : omega y : omega^2 z), with omega^3=1, omega != 1.
This requires 3 | Q-1.  Fixed points: the three coordinate points; fixed
lines: the three coordinate lines.  All other points/lines have orbits of
size 3.  The quotient incidence graph (point orbits vs line orbits) is
bipartite; we compute max codegree and SAT-test the 29 deletion classes.

n = 2*(3 + (Q^2+Q+1-3)/3) = 2*(Q^2+Q)/3 + 4?  Let's just compute.
e = e_PG/3 adjusted for fixed incidences.
"""

import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent.parent / "erdos713_k2join"))
from jlib import *
from ff import GF


def detect_prime_power(Q):
    for p in range(2, Q + 1):
        if Q % p:
            continue
        # p must be prime
        if any(p % d == 0 for d in range(2, int(p ** 0.5) + 1)):
            continue
        j = 0
        x = Q
        while x % p == 0:
            x //= p
            j += 1
        if x == 1:
            return p, j
    raise ValueError("not a prime power")


def projectivize(F, v):
    """Normalize a nonzero vector: first nonzero coordinate becomes 1."""
    for i, c in enumerate(v):
        if not F.is_zero(c):
            inv = F.inv(c)
            return tuple(tuple(F.mul(inv, x)) for x in v)
    raise ValueError("zero vector")


def order3_element(F):
    one = F.one()
    for x in F.elems:
        if x == one:
            continue
        if F.pow(x, 3) == one:
            return tuple(x)
    raise ValueError("no element of order 3")


def pg_quotient(Q):
    p, j = detect_prime_power(Q)
    F = GF(p, j)
    omega = order3_element(F)
    omega2 = F.mul(omega, omega)

    # all projective points
    pts = sorted({projectivize(F, [a, b, c])
                  for a in F.elems for b in F.elems for c in F.elems
                  if not (F.is_zero(a) and F.is_zero(b) and F.is_zero(c))})
    # all projective lines (same set of normalized normal vectors)
    lines = pts
    # orthogonality dot(l, x) = sum l_i x_i
    def dot(l, x):
        s = F.zero()
        for i in range(3):
            s = F.add(s, F.mul(l[i], x[i]))
        return s

    # tau on points and lines
    def tau_pt(v):
        return projectivize(F, [v[0], F.mul(omega, v[1]), F.mul(omega2, v[2])])

    def tau_line(l):
        return projectivize(F, [l[0], F.mul(omega2, l[1]), F.mul(omega, l[2])])

    # orbits
    def orbits(items, tau):
        seen = set()
        out = []
        for x in items:
            if x in seen:
                continue
            orb = []
            y = x
            while y not in seen:
                seen.add(y)
                orb.append(y)
                y = tau(y)
            out.append(orb)
        return out

    porbs = orbits(pts, tau_pt)
    lorbs = orbits(lines, tau_line)
    nP, nL = len(porbs), len(lorbs)
    n = nP + nL
    pidx = {i: k for k, orb in enumerate(porbs) for i in orb}
    lidx = {i: k for k, orb in enumerate(lorbs) for i in orb}
    adj = [0] * n
    for P in pts:
        for L in lines:
            if F.is_zero(dot(L, P)):
                u = pidx[P]
                v = nP + lidx[L]
                if (adj[u] >> v) & 1 == 0:
                    add_edge(adj, u, v)
    return adj, n, len(pts), len(porbs), len(lorbs)


def main():
    Q = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    adj, n, v, nP, nL = pg_quotient(Q)
    e = edge_count(adj, n)
    print(f"PG(2,{Q})/Z3: points={v} point-orbits={nP} line-orbits={nL} "
          f"n={n} e={e} coeff={e/n**1.5:.4f}")
    h = codeg_hist(adj, n)
    print(f"codegree histogram: {h}", flush=True)
    c3 = h.get(3, 0)
    print(f"#codegree-3 pairs = {c3}   n^1.5 = {n**1.5:.1f}   ratio={c3/n**1.5:.3f}", flush=True)
    from probe import contains_any_deletion
    t0 = time.time()
    idx, pair, sol = contains_any_deletion(adj, n, conf_budget=300000)
    dt = time.time() - t0
    if idx is None:
        print(f"deletion: NONE (UNSAT all 29) in {dt:.1f}s")
    elif idx == "unknown":
        print(f"deletion: UNKNOWN on {pair} in {dt:.1f}s")
    else:
        print(f"deletion: PRESENT class {idx} pair {pair} in {dt:.1f}s")


if __name__ == "__main__":
    main()
