"""Nets: affine partial linear spaces with a chosen set of slopes.

Points F_q^2; lines are the graphs y = m x + b for m in a slope set M,
plus optionally the vertical lines x = c.  For |M| = r, v = q^2,
b = r q (+ q if vertical), each line has q points.

A net is a partial linear space with girth 6 (three directions give a
triangle of lines).  If a 4-fold net is F-free, it is a high-W nonlinear
core (W = Theta(m^2), e = omega(m)), which would refute the corrected
Lemma B^2.  So the F-hexagon search in nets is a decisive test.
"""

import sys, itertools

sys.path.insert(0, r"scratch\erdos713_check")
from classify_designs import Incidence, find_hexagon, line_multiplicity_ok


def net(q, slopes, vertical=False):
    pts = [(x, y) for x in range(q) for y in range(q)]
    idx = {p: i for i, p in enumerate(pts)}
    lines = []
    for m in slopes:
        for b in range(q):
            lines.append(tuple(idx[(x, (m * x + b) % q)] for x in range(q)))
    if vertical:
        for c in range(q):
            lines.append(tuple(idx[(c, y)] for y in range(q)))
    return list(range(len(pts))), lines


def report(name, q, slopes, vertical=False, t=4):
    pts, lines = net(q, slopes, vertical)
    v = len(pts)
    b = len(lines)
    e = sum(len(L) for L in lines)
    n = v + t * b
    E = t * e
    # W: collinear pairs (each line of size q >= 4) contribute t each
    coll_pairs = b * q * (q - 1) // 2
    W = t * coll_pairs if q >= 4 else 0
    print(f"{name}: q={q} slopes={len(slopes)} vert={vertical} v={v} b={b} e={e} "
          f"n={n} E={E} coeff={E/n**1.5:.4f} W/n^2={W/n**2:.4f}", flush=True)
    inc = Incidence(pts, lines)
    res = find_hexagon(inc, limit=1, max_per_line=t // 2 if q >= 4 else None)
    if res:
        Ts, Ls = res[0]
        ok, cnt = line_multiplicity_ok(Ts, Ls, t)
        print(f"  hexagon: FOUND multiplicity_ok={ok}", flush=True)
    else:
        print("  hexagon: NONE", flush=True)


if __name__ == "__main__":
    for q in (5, 7, 11):
        for r in range(2, q + 1):
            slopes = list(range(r))
            report(f"net q={q} r={r}", q, slopes, vertical=False)
        # with vertical
        for r in range(2, q):
            slopes = list(range(r))
            report(f"netV q={q} r={r+1}", q, slopes, vertical=True)
