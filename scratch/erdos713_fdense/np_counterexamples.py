"""Checker (Erdos713 FDENSITY): counterexamples to the literal full-linear-space
density lemma, and the dense-coefficient regime.

Literal lemma under test (WCHECK_LOG 3.3):
  every full linear space with b = o(v^2), a line of size >= 4, and e = omega(v)
  contains the F-hexagon S, unless it is a near-pencil (with e = O(v)).

Two infinite F-free families (t = 4) refute the literal statement.  They are
full linear spaces, not near-pencils, with b = o(v^2) and e = omega(v):

NP(v,c)          one line L of size v-c, all other pairs 2-point lines.
NP4(v,c,k)       NP(v,c) plus k pairwise disjoint 4-lines inside the outlier
                 set of size c (removing the corresponding 2-point lines).

Why F is impossible at t=4:
  every F embedding has six 3-point triples whose line-intersection graph
  contains the connected 6-cycle-plus-two-chords pattern P; hence the six
  lines lie in one connected component of the long-line intersection graph.
  In NP4 every long line is an isolated vertex of that graph (L is disjoint
  from all 4-lines and the 4-lines are pairwise disjoint).  So all six triples
  would have to lie on one line; but one line can host at most t/2 = 2 triples
  (each triple needs two distinct line-copies as its two private witnesses),
  and two triples give at most one intersection, not the 8 of P.

Both families have t-fold incidence coefficient -> 0, so they are harmless for
W-ext.  The literal lemma is false; the dense-coefficient lemma survives.

No brute-force F search is run on these families: the huge line makes the
generic six-triple search explosive, and the structural argument above is
complete.  The search is run on the small dense designs in dense_check.py.
"""
import itertools, sys
sys.path.insert(0, r"scratch\erdos713_check")


def check_full_linear_space(v, lines):
    seen = set()
    for L in lines:
        Ls = sorted(set(L))
        if len(Ls) != len(L):
            return False, ("repeated point", L)
        for x, y in itertools.combinations(Ls, 2):
            if (x, y) in seen:
                return False, ("duplicate pair", x, y)
            seen.add((x, y))
    for x, y in itertools.combinations(range(v), 2):
        if (x, y) not in seen:
            return False, ("missing pair", x, y)
    return True, None


def np_family(v, c):
    """One line L = [0, v-c), outliers R = [v-c, v)."""
    L = tuple(range(v - c))
    R = tuple(range(v - c, v))
    lines = [L]
    lines += [(x, y) for x in L for y in R]
    lines += list(itertools.combinations(R, 2))
    return v, lines


def np4_family(v, c, k):
    """NP(v,c) with k pairwise disjoint 4-lines inside R, k <= c//4."""
    assert 4 * k <= c, (c, k)
    L = tuple(range(v - c))
    R = tuple(range(v - c, v))
    quads = [tuple(R[4 * i:4 * i + 4]) for i in range(k)]
    quad_pairs = set()
    for Q in quads:
        for x, y in itertools.combinations(Q, 2):
            quad_pairs.add((x, y))
    lines = [L] + quads
    lines += [(x, y) for x in L for y in R]
    for x, y in itertools.combinations(R, 2):
        if (x, y) not in quad_pairs:
            lines.append((x, y))
    return v, lines


def long_line_components(long):
    """Connected components of the long-line intersection graph."""
    b = len(long)
    parent = list(range(b))
    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    def union(x, y):
        rx, ry = find(x), find(y)
        if rx != ry:
            parent[ry] = rx
    sets = [set(L) for L in long]
    for i in range(b):
        for j in range(i + 1, b):
            if sets[i] & sets[j]:
                union(i, j)
    comps = {}
    for i in range(b):
        comps.setdefault(find(i), []).append(i)
    # component line-intersection edges and max triple capacity t/2 per line
    out = []
    for idxs in comps.values():
        edges = 0
        for a in range(len(idxs)):
            for c in range(a + 1, len(idxs)):
                if sets[idxs[a]] & sets[idxs[c]]:
                    edges += 1
        out.append(dict(lines=len(idxs), edges=edges,
                        sizes=sorted((len(long[i]) for i in idxs), reverse=True)))
    return out


def stats(name, v, lines, t=4, structural_note=""):
    ok, bad = check_full_linear_space(v, lines)
    b = len(lines)
    e = sum(len(L) for L in lines)
    sizes = {}
    for L in lines:
        sizes[len(L)] = sizes.get(len(L), 0) + 1
    long = [L for L in lines if len(L) >= 3]
    bL = len(long)
    eL = sum(len(L) for L in long)
    n = v + t * bL
    E = t * eL
    coeff = E / n ** 1.5
    Wp = t * sum(len(L) * (len(L) - 1) // 2 for L in long if len(L) >= 4)
    Wl = (t * (t - 1) // 2) * sum(len(L) for L in long if len(L) >= 4)
    W = Wp + Wl
    comps = long_line_components(long)
    print(f"{name}: v={v} b={b} e={e} b/v^2={b/v**2:.5f} e/v={e/v:.4f} "
          f"linear={ok}", flush=True)
    print(f"  sizes={sizes}", flush=True)
    print(f"  long: bL={bL} eL={eL} n={n} E={E} E/n={E/n:.3f} "
          f"coeff={coeff:.5f} W/n^2={W/n**2:.5f}", flush=True)
    print(f"  long-line components: {comps}", flush=True)
    if structural_note:
        print(f"  note: {structural_note}", flush=True)
    if not ok:
        print("  NOT A FULL LINEAR SPACE:", bad, flush=True)
    return dict(v=v, b=b, e=e, bL=bL, eL=eL, n=n, E=E, coeff=coeff, W=W,
                comps=comps)


def asym_table():
    print("\n=== asymptotic NP(v, c=sqrt(v)): b=o(v^2), e=omega(v), coeff->0 ===")
    print(f"{'v':>10} {'c':>8} {'b':>14} {'b/v^2':>10} {'e':>14} {'e/v':>10} "
          f"{'coeff':>10} {'W/n^2':>10}")
    for v in (100, 400, 1600, 6400, 25600, 102400):
        c = int(v ** 0.5)
        # closed form instead of constructing O(v^2) lines
        b = 1 + c * (v - c) + c * (c - 1) // 2
        e = (v - c) + 2 * (c * (v - c) + c * (c - 1) // 2)
        bL, eL = 1, v - c
        n = v + 4 * bL
        E = 4 * eL
        coeff = E / n ** 1.5
        W = 4 * (v - c) * (v - c - 1) // 2
        print(f"{v:>10} {c:>8} {b:>14} {b/v**2:>10.6f} {e:>14} {e/v:>10.3f} "
              f"{coeff:>10.6f} {W/n**2:>10.8f}")
    print("  note: coefficient -> 0 because n ~ 4 c v and E ~ 8 c v; W/n^2 -> 0.")


def asym_table4():
    print("\n=== asymptotic NP4(v, c=sqrt(v), k=c/4): b=o(v^2), e=omega(v), coeff->0 ===")
    print(f"{'v':>10} {'c':>8} {'k':>8} {'b':>14} {'b/v^2':>10} {'e':>14} "
          f"{'e/v':>10} {'coeff':>10} {'W/n^2':>10}")
    for v in (100, 400, 1600, 6400, 25600, 102400):
        c = int(v ** 0.5)
        k = c // 4
        b = 1 + c * (v - c) + c * (c - 1) // 2 - 5 * k
        e = (v - c) + 2 * (c * (v - c) + c * (c - 1) // 2 - 6 * k) + 4 * k
        bL, eL = 1 + k, (v - c) + 4 * k
        n = v + 4 * bL
        E = 4 * eL
        coeff = E / n ** 1.5
        W = 4 * ((v - c) * (v - c - 1) // 2) + 4 * 6 * k
        print(f"{v:>10} {c:>8} {k:>8} {b:>14} {b/v**2:>10.6f} {e:>14} "
              f"{e/v:>10.3f} {coeff:>10.6f} {W/n**2:>10.8f}")
    print("  note: coefficient -> 0; the extra 4-lines are only O(c) incidences.")


def main():
    print("=== literal-lemma counterexample 1: NP(v,c), c = sqrt(v) ===")
    for v, c in ((20, 4), (30, 5), (42, 6)):
        stats(f"NP(v={v},c={c})", *np_family(v, c),
              structural_note="one line of size v-c; all others size 2; "
                              "F needs six triples, the big line hosts <=2")
    print("\n=== literal-lemma counterexample 2: NP4(v,c,k), disjoint 4-lines in outliers ===")
    for v, c, k in ((24, 8, 2), (36, 12, 3), (48, 16, 4)):
        stats(f"NP4(v={v},c={c},k={k})", *np4_family(v, c, k),
              structural_note="huge line L plus pairwise disjoint 4-lines in R; "
                              "each long line is its own intersection component")
    print("\n=== sanity: plain disjoint-4-lines + all 2-point lines has b=Theta(v^2) ===")
    for v, k in ((20, 5), (40, 10)):
        lines = [tuple(range(4 * i, 4 * i + 4)) for i in range(k)]
        used = set()
        for L in lines:
            for x, y in itertools.combinations(L, 2):
                used.add((x, y))
        for x, y in itertools.combinations(range(v), 2):
            if (x, y) not in used:
                lines.append((x, y))
        stats(f"disjoint4(v={v},k={k})", v, lines,
              structural_note="b ~ C(v,2), not o(v^2)")
    asym_table()
    asym_table4()


if __name__ == "__main__":
    main()
