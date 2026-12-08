"""PG(2,Q)/Z3 with the fixed points/lines removed (generic part).

The order-3 projectivity has 3 fixed points and 3 fixed lines.  Removing them
leaves a bipartite host of generic point orbits and generic line orbits.  This
is an induced subgraph of the quotient, so max codegree stays <=3.

Question: is it deletion-free?  If yes at growing Q, it is a counterexample to
K23-removal-D3 (e = Theta(n^{3/2}), #codegree-3 pairs = Theta(n^2)).
"""

import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent.parent / "erdos713_k2join"))
from jlib import *
from pg_quot import pg_quotient, detect_prime_power, order3_element, projectivize, GF


def pg_quot_generic(Q):
    p, j = detect_prime_power(Q)
    F = GF(p, j)
    omega = order3_element(F)
    omega2 = F.mul(omega, omega)

    def projectivize_local(v):
        for i, c in enumerate(v):
            if not F.is_zero(c):
                inv = F.inv(c)
                return tuple(tuple(F.mul(inv, x)) for x in v)
        raise ValueError

    pts = sorted({projectivize_local([a, b, c])
                  for a in F.elems for b in F.elems for c in F.elems
                  if not (F.is_zero(a) and F.is_zero(b) and F.is_zero(c))})

    def dot(l, x):
        s = F.zero()
        for i in range(3):
            s = F.add(s, F.mul(l[i], x[i]))
        return s

    def tau_pt(v):
        return projectivize_local([v[0], F.mul(omega, v[1]), F.mul(omega2, v[2])])

    def tau_line(l):
        return projectivize_local([l[0], F.mul(omega2, l[1]), F.mul(omega, l[2])])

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

    porbs = [o for o in orbits(pts, tau_pt) if len(o) == 3]
    lorbs = [o for o in orbits(pts, tau_line) if len(o) == 3]
    nP, nL = len(porbs), len(lorbs)
    n = nP + nL
    pidx = {i: k for k, orb in enumerate(porbs) for i in orb}
    lidx = {i: k for k, orb in enumerate(lorbs) for i in orb}
    adj = [0] * n
    for P in pts:
        if P not in pidx:
            continue
        for L in pts:
            if L not in lidx:
                continue
            if F.is_zero(dot(L, P)):
                u = pidx[P]
                v = nP + lidx[L]
                add_edge(adj, u, v)
    return adj, n


def main():
    Q = int(sys.argv[1]) if len(sys.argv) > 1 else 7
    adj, n = pg_quot_generic(Q)
    e = edge_count(adj, n)
    print(f"PG(2,{Q})/Z3 generic part: n={n} e={e} coeff={e/n**1.5:.4f}")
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
