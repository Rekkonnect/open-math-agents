"""Search for the F hexagon (six collinear triples) in concrete incidence
structures, and test the t-fold F-embedding criterion.

An F-copy in a t-fold incidence graph, in the primal orientation, consists of
10 distinct points with six collinear triples

    T1=abp, T2=epq, T3=qcf, T4=bcr, T5=ers, T6=ast

such that each underlying line carries at most floor(t/2) of the six triples
(two distinct line-copies are needed per triple).  The dual orientation needs
10 distinct copies of a single line and is impossible for t<=9.
"""

import sys, itertools, time, re

sys.path.insert(0, r"scratch\erdos713_check")


# ---------- incidence structures: points 0..v-1, lines as sorted tuples ----------

def pg2(q):
    """Projective plane PG(2,q) for prime q."""
    pts = []
    for x in range(q):
        for y in range(q):
            for z in range(q):
                if (x, y, z) == (0, 0, 0):
                    continue
                v = (x, y, z)
                for c in v:
                    if c % q:
                        inv = pow(c, -1, q)
                        v = tuple((u * inv) % q for u in v)
                        break
                if v not in pts:
                    pts.append(v)
    idx = {p: i for i, p in enumerate(pts)}
    lines = []
    seen = set()
    for a in range(q):
        for b in range(q):
            for c in range(q):
                if (a, b, c) == (0, 0, 0):
                    continue
                v = (a, b, c)
                for t in v:
                    if t % q:
                        inv = pow(t, -1, q)
                        v = tuple((u * inv) % q for u in v)
                        break
                if v in seen:
                    continue
                seen.add(v)
                line = tuple(i for i, p in enumerate(pts)
                             if (v[0] * p[0] + v[1] * p[1] + v[2] * p[2]) % q == 0)
                lines.append(line)
    return list(range(len(pts))), lines


def ag2(q):
    """Affine plane AG(2,q) for prime q."""
    pts = [(x, y) for x in range(q) for y in range(q)]
    idx = {p: i for i, p in enumerate(pts)}
    lines = []
    for m in range(q):
        for b in range(q):
            lines.append(tuple(idx[(x, (m * x + b) % q)] for x in range(q)))
    for c in range(q):
        lines.append(tuple(idx[(c, y)] for y in range(q)))
    return list(range(len(pts))), lines


def doily_gq22():
    """GQ(2,2): points are 2-subsets of [6]; lines are partitions into 3 pairs."""
    pairs = list(itertools.combinations(range(6), 2))
    idx = {p: i for i, p in enumerate(pairs)}
    lines = []
    for m in itertools.combinations(pairs, 3):
        used = set()
        ok = True
        for e in m:
            if e[0] in used or e[1] in used:
                ok = False
                break
            used.update(e)
        if ok and len(used) == 6:
            lines.append(tuple(idx[e] for e in m))
    return list(range(len(pairs))), lines


def gq24_from_schlafli(path):
    """GQ(2,4): point graph is the complement of the Schlafli graph.
    Lines are the triangles of the point graph."""
    rows = []
    pat = re.compile(r'^\s*"([01](?:,[01])+)"\s*,?\s*$')
    with open(path) as f:
        for line in f:
            m = pat.match(line)
            if m:
                rows.append([int(x) for x in m.group(1).split(",")])
    M = rows
    assert len(M) == 27 and all(len(r) == 27 for r in M), (len(M), [len(r) for r in M][:3])
    n = 27
    adj = [set() for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i != j and M[i][j] == 0:
                adj[i].add(j)
    lines = set()
    for i in range(n):
        for j in adj[i]:
            if j > i:
                for k in adj[i] & adj[j]:
                    if k > j:
                        lines.add((i, j, k))
    return list(range(n)), sorted(lines)


def witt_blocks():
    base = [{2, 6, 7, 8, 10}, {3, 4, 9, 10, 11}, {1, 5, 8, 9, 11},
            {1, 2, 8, 10, 11}, {2, 3, 5, 7, 9}, {3, 5, 8, 10, 11}]
    base = [{x - 1 for x in s} for s in base]
    blocks = set()
    for s in base:
        for t in range(11):
            blocks.add(frozenset((x + t) % 11 for x in s))
    return list(range(11)), [tuple(sorted(b)) for b in sorted(blocks, key=lambda s: tuple(sorted(s)))]


# ---------- hexagon search ----------

class Incidence:
    def __init__(self, points, lines):
        self.points = points
        self.lines = [frozenset(L) for L in lines]
        self.triple_line = {}
        self.point_lines = {p: [] for p in points}
        self.triples_at = {p: [] for p in points}
        for li, L in enumerate(self.lines):
            for p in L:
                self.point_lines[p].append(li)
            for tri in itertools.combinations(sorted(L), 3):
                self.triple_line[frozenset(tri)] = li
        for tri, li in self.triple_line.items():
            for p in tri:
                self.triples_at[p].append((tri, li))

    def lines_through(self, p, q):
        return [li for li in self.point_lines[p] if q in self.lines[li]]

    def other_points_on(self, p, q, used):
        out = []
        for li in self.lines_through(p, q):
            for x in self.lines[li]:
                if x != p and x != q and x not in used:
                    out.append((x, li))
        return out

    def line_of_triple(self, tri):
        return self.triple_line.get(frozenset(tri))


def find_hexagon(inc, limit=1, max_per_line=None):
    found = []
    # ordered T1 = (a,b,p)
    for T1, L1 in inc.triple_line.items():
        pts1 = sorted(T1)
        for a, b, p in itertools.permutations(pts1):
            # T2 = (e,p,q): triples at p, ordered other points
            for T2, L2 in inc.triples_at[p]:
                if T2 == T1:
                    continue
                others = [x for x in T2 if x != p]
                if len(others) != 2:
                    continue
                for e, q in (others, others[::-1]):
                    if e in T1 or q in T1:
                        continue
                    # T3 = (q,c,f): triples at q, ordered other points
                    for T3, L3 in inc.triples_at[q]:
                        if T3 in (T1, T2):
                            continue
                        o3 = [x for x in T3 if x != q]
                        if len(o3) != 2:
                            continue
                        for c, f in (o3, o3[::-1]):
                            if c in T1 or f in T1 or c == e or f == e:
                                continue
                            used = {a, b, p, e, q, c, f}
                            # T4 = (b,c,r)
                            for r, L4 in inc.other_points_on(b, c, used):
                                used4 = used | {r}
                                # T5 = (e,r,s)
                                for s, L5 in inc.other_points_on(e, r, used4):
                                    used5 = used4 | {s}
                                    # T6 = (a,s,t)
                                    for t, L6 in inc.other_points_on(a, s, used5):
                                        if t in used5:
                                            continue
                                        Ts = [T1, T2, T3,
                                              frozenset((b, c, r)),
                                              frozenset((e, r, s)),
                                              frozenset((a, s, t))]
                                        if len(set(Ts)) != 6:
                                            continue
                                        Ls = [L1, L2, L3, L4, L5, L6]
                                        if max_per_line is not None:
                                            cnt = {}
                                            for L in Ls:
                                                cnt[L] = cnt.get(L, 0) + 1
                                            if max(cnt.values()) > max_per_line:
                                                continue
                                        found.append((Ts, Ls))
                                        if len(found) >= limit:
                                            return found
    return found


def line_multiplicity_ok(Ts, Ls, t):
    cnt = {}
    for L in Ls:
        cnt[L] = cnt.get(L, 0) + 1
    return max(cnt.values()) <= t // 2, cnt


def report(name, points, lines, t=4):
    inc = Incidence(points, lines)
    v = len(points)
    b = len(lines)
    e = sum(len(L) for L in lines)
    n = v + t * b
    E = t * e
    print(f"{name}: v={v} b={b} e1={e} t={t} n={n} E={E} coeff={E/n**1.5:.4f}", flush=True)
    st = time.time()
    found = find_hexagon(inc, limit=3)
    dt = time.time() - st
    if not found:
        print(f"  hexagon: NONE ({dt:.2f}s)", flush=True)
        return
    for Ts, Ls in found:
        ok, cnt = line_multiplicity_ok(Ts, Ls, t)
        print(f"  hexagon: FOUND ({dt:.2f}s) multiplicity_ok={ok} groups={sorted(cnt.values())}", flush=True)
        if t == 4 and ok:
            print("    -> t=4 fold contains F (primal)", flush=True)
            print("    triples:", [sorted(T) for T in Ts], flush=True)
            return
        print("    triples:", [sorted(T) for T in Ts], flush=True)


if __name__ == "__main__":
    which = sys.argv[1] if len(sys.argv) > 1 else "all"
    if which in ("all", "pg"):
        for q in (3, 5, 7):
            pts, lines = pg2(q)
            report(f"PG(2,{q})", pts, lines)
    if which in ("all", "ag"):
        for q in (3, 5, 7):
            pts, lines = ag2(q)
            report(f"AG(2,{q})", pts, lines)
    if which in ("all", "gq"):
        pts, lines = doily_gq22()
        report("GQ(2,2) doily", pts, lines)
        pts, lines = gq24_from_schlafli(r"scratch\erdos713_check\schlafli_gq24.py")
        report("GQ(2,4)", pts, lines)
    if which in ("all", "witt"):
        pts, lines = witt_blocks()
        report("Witt S(4,5,11)", pts, lines)
