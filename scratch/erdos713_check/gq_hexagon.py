"""Symplectic generalized quadrangle W(q) and the F-hexagon test.

W(q): points of PG(3,q), lines are the totally isotropic 2-spaces for the
symplectic form  x0 y1 - x1 y0 + x2 y3 - x3 y2.  Parameters:
v = b = (q+1)(q^2+1), each line has q+1 points, each point on q+1 lines,
girth of the incidence graph is 8.
"""

import itertools, sys, time

sys.path.insert(0, r"scratch\erdos713_check")
from classify_designs import Incidence, find_hexagon, line_multiplicity_ok


def normalize(v, q):
    for c in v:
        if c % q:
            inv = pow(c, -1, q)
            return tuple((u * inv) % q for u in v)
    raise ValueError("zero vector")


def pg3_points(q):
    pts = set()
    for v in itertools.product(range(q), repeat=4):
        if any(v):
            pts.add(normalize(v, q))
    return sorted(pts)


def symp(x, y, q):
    return (x[0] * y[1] - x[1] * y[0] + x[2] * y[3] - x[3] * y[2]) % q


def wq(q):
    pts = pg3_points(q)
    idx = {p: i for i, p in enumerate(pts)}
    lines = set()
    for i, x in enumerate(pts):
        for j, y in enumerate(pts):
            if j <= i:
                continue
            if symp(x, y, q) != 0:
                continue
            # 2D span: x, y, x + t y
            span = set()
            for t in range(q):
                span.add(normalize(tuple((x[k] + t * y[k]) % q for k in range(4)), q))
            span.add(x)
            span.add(y)
            assert len(span) == q + 1, (len(span), q)
            lines.add(tuple(sorted(idx[p] for p in span)))
    return list(range(len(pts))), sorted(lines)


def report_wq(q, t=4):
    pts, lines = wq(q)
    v = len(pts)
    b = len(lines)
    e = sum(len(L) for L in lines)
    n = v + t * b
    E = t * e
    print(f"W({q}): v={v} b={b} e1={e} t={t} n={n} E={E} coeff={E/n**1.5:.4f}", flush=True)
    inc = Incidence(pts, lines)
    st = time.time()
    found = find_hexagon(inc, limit=5)
    dt = time.time() - st
    if not found:
        print(f"  hexagon: NONE ({dt:.2f}s)", flush=True)
        return
    for Ts, Ls in found:
        ok, cnt = line_multiplicity_ok(Ts, Ls, t)
        print(f"  hexagon: FOUND ({dt:.2f}s) multiplicity_ok={ok}", flush=True)
        print("   ", [sorted(T) for T in Ts], flush=True)
        if t == 4 and ok:
            print("    -> t=4 fold contains F", flush=True)
            return


if __name__ == "__main__":
    for q in (2, 3, 4, 5):
        report_wq(q)
