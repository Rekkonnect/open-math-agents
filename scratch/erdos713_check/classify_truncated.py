"""Truncated projective planes: delete one point from PG(2,q).

The result is a linear space on v=q^2+q points with b=q^2+q+1 lines,
line sizes q (the q+1 lines through the deleted point) and q+1 (the others),
and e=q(q+1)^2 incidences.  It is a dense linear space with e=omega(v).

Test whether the F-hexagon S is present.  If absent, the 4-fold is an
F-free high-W nonlinear core with coefficient about 0.35.
"""

import sys, itertools

sys.path.insert(0, r"scratch\erdos713_check")
from classify_designs import pg2, Incidence, find_hexagon, line_multiplicity_ok


def truncated_pg(q, delete=0):
    pts, lines = pg2(q)
    keep = [p for p in pts if p != delete]
    idx = {p: i for i, p in enumerate(keep)}
    newlines = []
    for L in lines:
        if delete in L:
            L2 = [idx[p] for p in L if p != delete]
        else:
            L2 = [idx[p] for p in L]
        if len(L2) >= 2:
            newlines.append(tuple(sorted(L2)))
    return list(range(len(keep))), newlines


def check_linear(v, lines):
    seen = set()
    for L in lines:
        for x, y in itertools.combinations(L, 2):
            if (x, y) in seen:
                return False
            seen.add((x, y))
    return len(seen) == v * (v - 1) // 2


def report(q, t=4):
    pts, lines = truncated_pg(q)
    v = len(pts)
    b = len(lines)
    e = sum(len(L) for L in lines)
    n = v + t * b
    E = t * e
    ok = check_linear(v, lines)
    sizes = {}
    for L in lines:
        sizes[len(L)] = sizes.get(len(L), 0) + 1
    # W: every pair is collinear; pairs on lines of size >=4 have >=2 completions
    coll_pairs = sum(len(L) * (len(L) - 1) // 2 for L in lines)
    W = t * coll_pairs
    print(f"truncated PG(2,{q}): v={v} b={b} e={e} sizes={sizes} linear={ok} "
          f"n={n} E={E} coeff={E/n**1.5:.4f} W/n^2={W/n**2:.4f}", flush=True)
    inc = Incidence(pts, lines)
    res = find_hexagon(inc, limit=1)
    if res:
        Ts, Ls = res[0]
        ok2, cnt = line_multiplicity_ok(Ts, Ls, t)
        print(f"  hexagon: FOUND multiplicity_ok={ok2}", flush=True)
    else:
        print("  hexagon: NONE", flush=True)


if __name__ == "__main__":
    for q in (3, 5, 7):
        report(q)
