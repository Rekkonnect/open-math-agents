"""Checker (Erdos713 FDENSITY): numerical audit of the dense-coefficient
long-line hexagon theorem and of the literal lemma's failure.

Theorem (proved in FDENSITY_LOG.md):
  Fix t >= 2 and c > 0.  Let (V,L) be a partial linear space of lines of size
  >= 3, with v points, b lines, e incidences, and t-fold incidence graph G
  (n = v + t b, E = t e).  If E >= c n^{3/2}, then for v >= v0(c,t), G
  contains the F-hexagon.

Audit quantities:
  bL, eL        long-line counts
  I             number of intersecting pairs of long lines
  id            check 2I = sum_p r_p^2 - eL
  maxr, avgr    max/avg number of long lines through a point
  coeff         E/n^{3/2}
  B             lines of size >= 10; N, eB, IB, density, maxrB
"""
import itertools, sys, time
sys.path.insert(0, r"scratch\erdos713_check")
from classify_designs import pg2, ag2, Incidence, find_hexagon, line_multiplicity_ok
from classify_nets import net
from classify_gh import hexagon_params


def incidence_data(v, long_lines):
    bL = len(long_lines)
    eL = sum(len(L) for L in long_lines)
    r = [0] * v
    for L in long_lines:
        for x in L:
            r[x] += 1
    I = 0
    sets = [set(L) for L in long_lines]
    for i in range(bL):
        for j in range(i + 1, bL):
            if sets[i] & sets[j]:
                I += 1
    rhs = sum(x * x for x in r) - eL
    return dict(bL=bL, eL=eL, r=r, I=I, id_ok=(2 * I == rhs),
                maxr=max(r) if r else 0, avgr=eL / v if v else 0)


def big_subset(v, long_lines, kmin=10):
    B = [L for L in long_lines if len(L) >= kmin]
    d = incidence_data(v, B)
    N = d["bL"]
    dens = d["I"] / (N * (N - 1) / 2) if N >= 2 else 0.0
    d.update(N=N, dens=dens)
    return d


def report(name, v, lines, t=4, kmin=10, search=False):
    long = [L for L in lines if len(L) >= 3]
    d = incidence_data(v, long)
    n = v + t * d["bL"]
    E = t * d["eL"]
    coeff = E / n ** 1.5 if n else 0.0
    B = big_subset(v, long, kmin)
    nB = v + t * B["N"]
    EB = t * B["eL"]
    coeffB = EB / nB ** 1.5 if nB else 0.0
    print(f"{name}: v={v} bL={d['bL']} eL={d['eL']} I={d['I']} "
          f"id_ok={d['id_ok']} maxr={d['maxr']} avgr={d['avgr']:.3f}", flush=True)
    print(f"  coeff={coeff:.5f}  big(>={kmin}): N={B['N']} eB={B['eL']} "
          f"IB={B['I']} dens={B['dens']:.4f} coeffB={coeffB:.5f} "
          f"maxrB={B['maxr']}", flush=True)
    if search:
        inc = Incidence(list(range(v)), long)
        st = time.time()
        res = find_hexagon(inc, limit=1,
                           max_per_line=(t // 2 if t % 2 == 0 else None))
        dt = time.time() - st
        if res:
            Ts, Ls = res[0]
            ok, cnt = line_multiplicity_ok(Ts, Ls, t)
            print(f"  t={t} F: FOUND ({dt:.2f}s) multiplicity_ok={ok} "
                  f"groups={sorted(cnt.values())}", flush=True)
        else:
            print(f"  t={t} F: NONE ({dt:.2f}s)", flush=True)
    return dict(v=v, d=d, B=B, coeff=coeff)


def main():
    print("=== projective planes ===")
    for q in (2, 3, 5, 7):
        pts, lines = pg2(q)
        report(f"PG(2,{q})", len(pts), lines, search=(q <= 5))
    for q in (11, 13, 16):
        v, bL, eL = q * q + q + 1, q * q + q + 1, (q * q + q + 1) * (q + 1)
        print(f"PG(2,{q}): v={v} bL={bL} eL={eL} coeff(t=4)="
              f"{4*eL/(v+4*bL)**1.5:.5f} (stats only)", flush=True)
    print("\n=== affine planes ===")
    for q in (3, 5, 7):
        pts, lines = ag2(q)
        report(f"AG(2,{q})", len(pts), lines, search=(q <= 5))
    # AG(2,4) needs GF(4); stats only (v=16, b=20, e=80, all lines size 4)
    print("AG(2,4): v=16 bL=20 eL=80 coeff(t=4)="
          f"{4*80/(16+4*20)**1.5:.5f} (stats only; F was found by the prior checker)",
          flush=True)
    for q in (11, 13, 16):
        v, bL, eL = q * q, q * (q + 1), q * q * (q + 1)
        print(f"AG(2,{q}): v={v} bL={bL} eL={eL} coeff(t=4)="
              f"{4*eL/(v+4*bL)**1.5:.5f} (stats only)", flush=True)
    print("\n=== nets with r slopes (q=11) ===")
    for r in (2, 3, 4, 6, 8, 10, 11):
        pts, lines = net(11, list(range(r)), vertical=False)
        report(f"net q=11 r={r}", len(pts), lines, search=False)
    print("\n=== truncated PG(2,3) ===")
    pts, lines = pg2(3)
    keep = [p for p in pts if p != 0]
    idx = {p: i for i, p in enumerate(keep)}
    tl = []
    for L in lines:
        L2 = [idx[p] for p in L if p != 0]
        if len(L2) >= 2:
            tl.append(tuple(sorted(L2)))
    report("truncated PG(2,3)", len(keep), tl, search=True)
    print("\n=== split Cayley hexagon (partial linear space) ===")
    for q in (2, 3, 5, 10, 30):
        d = hexagon_params(q, t=4)
        print(f"H({q}): v=b={d['v']} k={d['k']} eL={d['e']} "
              f"coeff={d['coeff']:.6f} e/n={d['E']/d['n']:.3f} "
              f"W/n^2={d['Wn2']:.6f}", flush=True)
    print("\n=== generalized quadrangle GQ(2,2) (line size 3) ===")
    from classify_designs import doily_gq22
    pts, lines = doily_gq22()
    report("GQ(2,2)", len(pts), lines, search=True)


if __name__ == "__main__":
    main()
