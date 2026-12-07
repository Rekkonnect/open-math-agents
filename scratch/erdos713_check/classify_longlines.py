"""Linear spaces from k long lines in general position (pairwise intersections
distinct), plus 2-point lines for every uncovered pair.

Tests the linear-space hexagon lemma: 3 long lines (triangle) are S-free;
do 4 or 5 long lines force the F-hexagon S?
"""

import sys, itertools

sys.path.insert(0, r"scratch\erdos713_check")
from classify_designs import Incidence, find_hexagon


def long_lines_space(sizes):
    """k lines, pairwise intersecting in distinct points, all other pairs are
    2-point lines.  Returns (v, lines)."""
    k = len(sizes)
    # intersection points p_ij, i<j
    inter = {}
    nxt = 0
    for i in range(k):
        for j in range(i + 1, k):
            inter[(i, j)] = nxt
            nxt += 1
    # each long line i contains p_ij for all j != i, plus (sizes[i]-k+1) private points
    lines = []
    private = []
    for i in range(k):
        pts = [inter[(min(i, j), max(i, j))] for j in range(k) if j != i]
        need = sizes[i] - (k - 1)
        if need < 0:
            raise ValueError("line too short for the number of intersections")
        priv = list(range(nxt, nxt + need))
        nxt += need
        private.append(priv)
        lines.append(tuple(pts + priv))
    v = nxt
    used = set()
    for L in lines:
        for x, y in itertools.combinations(sorted(L), 2):
            used.add((x, y))
    for x, y in itertools.combinations(range(v), 2):
        if (x, y) not in used:
            lines.append((x, y))
    return v, lines


def check_linear(v, lines):
    seen = set()
    for L in lines:
        for x, y in itertools.combinations(sorted(L), 2):
            if (x, y) in seen:
                return False
            seen.add((x, y))
    return len(seen) == v * (v - 1) // 2


def main():
    for k in (3, 4, 5):
        for size in (4, 5, 6):
            sizes = [size] * k
            v, lines = long_lines_space(sizes)
            ok = check_linear(v, lines)
            e = sum(len(L) for L in lines)
            n = v + len(lines)
            print(f"k={k} size={size}: v={v} b={len(lines)} e={e} n={n} e/n={e/n:.3f} linear={ok}", flush=True)
            if not ok:
                continue
            inc = Incidence(list(range(v)), lines)
            res = find_hexagon(inc, limit=1)
            print("  hexagon:", "FOUND" if res else "NONE", flush=True)
            if res:
                print("   ", [sorted(T) for T in res[0][0]], flush=True)


if __name__ == "__main__":
    main()
