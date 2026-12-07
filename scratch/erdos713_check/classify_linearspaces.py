"""S-free linear spaces: near-pencil, two-long-lines, triangle spaces.

These are abstract linear spaces (every pair of points on exactly one line).
They test the conjectured linear-space dichotomy:

  every linear space with a line of size >= 4 either contains the F-hexagon S
  or has e = O(v) (near-pencil / two-long-lines type).

If the dichotomy holds, the high-W F-free cores are linear, which is the
corrected Lemma B^2 (high W => e = O(m)).
"""

import sys, itertools

sys.path.insert(0, r"scratch\erdos713_check")
from classify_designs import Incidence, find_hexagon, line_multiplicity_ok


def near_pencil(v):
    """v points: big line 0..v-2, special point v-1; lines big line + pairs {c,x}."""
    big = tuple(range(v - 1))
    c = v - 1
    lines = [big] + [(c, x) for x in big]
    return list(range(v)), lines


def two_long_lines(a, b):
    """Two lines L1 (a points), L2 (b points) meeting at one point p.
    All other pairs get a 2-point line."""
    # points: L1 = 0..a-1, L2 = 0 (shared p) then new a..a+b-2
    L1 = tuple(range(a))
    L2 = (0,) + tuple(range(a, a + b - 1))
    v = a + b - 1
    lines = [L1, L2]
    used_pairs = set()
    for t in (L1, L2):
        for x, y in itertools.combinations(t, 2):
            used_pairs.add(frozenset((x, y)))
    for x, y in itertools.combinations(range(v), 2):
        if frozenset((x, y)) not in used_pairs:
            lines.append((x, y))
    return list(range(v)), lines


def concurrent_lines(sizes):
    """Lines L1..Lk all through a common point p, otherwise disjoint.
    All other pairs get a 2-point line."""
    p = 0
    lines = []
    nxt = 1
    for s in sizes:
        L = [p] + list(range(nxt, nxt + s - 1))
        nxt += s - 1
        lines.append(tuple(L))
    v = nxt
    used_pairs = set()
    for t in lines:
        for x, y in itertools.combinations(t, 2):
            used_pairs.add(frozenset((x, y)))
    for x, y in itertools.combinations(range(v), 2):
        if frozenset((x, y)) not in used_pairs:
            lines.append((x, y))
    return list(range(v)), lines


def triangle_lines(sizes):
    """Three lines L1,L2,L3 pairwise meeting at three distinct points.
    All other pairs get a 2-point line."""
    # Build abstractly: L1 = {p12, p31, a...}, etc.
    p12, p23, p31 = 0, 1, 2
    nxt = 3
    lines = []
    pts_extra = [[], [], []]
    for i, s in enumerate(sizes):
        extra = list(range(nxt, nxt + s - 2))
        nxt += s - 2
        pts_extra[i] = extra
    L1 = (p12, p31) + tuple(pts_extra[0])
    L2 = (p12, p23) + tuple(pts_extra[1])
    L3 = (p23, p31) + tuple(pts_extra[2])
    lines = [L1, L2, L3]
    v = nxt
    used_pairs = set()
    for t in lines:
        for x, y in itertools.combinations(t, 2):
            used_pairs.add(frozenset((x, y)))
    for x, y in itertools.combinations(range(v), 2):
        if frozenset((x, y)) not in used_pairs:
            lines.append((x, y))
    return list(range(v)), lines


def check_linear_space(v, lines):
    seen = set()
    for L in lines:
        for x, y in itertools.combinations(sorted(L), 2):
            p = (x, y)
            if p in seen:
                return False, p
            seen.add(p)
    for x, y in itertools.combinations(range(v), 2):
        if (x, y) not in seen:
            return False, (x, y)
    return True, None


def report(name, points, lines):
    v = len(points)
    ok, bad = check_linear_space(v, lines)
    e = sum(len(L) for L in lines)
    n = v + len(lines)
    print(f"{name}: v={v} b={len(lines)} e={e} n={n} e/n={e/n:.3f} linear_space={ok}", flush=True)
    if not ok:
        print("  NOT a linear space, missing/dup pair", bad, flush=True)
        return
    inc = Incidence(list(range(v)), lines)
    res = find_hexagon(inc, limit=1)
    print("  hexagon:", "FOUND" if res else "NONE", flush=True)
    if res:
        print("   ", [sorted(T) for T in res[0]], flush=True)


if __name__ == "__main__":
    for v in (8, 10, 15):
        report(f"near-pencil v={v}", *near_pencil(v))
    for a, b in ((4, 4), (5, 6), (8, 8)):
        report(f"two-long {a}x{b}", *two_long_lines(a, b))
    for sizes in ((4, 4, 4), (5, 5, 5), (4, 5, 6)):
        report(f"triangle {sizes}", *triangle_lines(sizes))
    for sizes in ((4, 4, 4), (5, 5, 5)):
        report(f"concurrent {sizes}", *concurrent_lines(sizes))
