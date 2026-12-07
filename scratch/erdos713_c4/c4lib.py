"""Shared utilities for the Erdos713.i codegree>=4 checker pass (worker/erdos713-c4).

Simple graphs are lists of integer bitmasks.  F is the 22-vertex Wang-Zhao
graph: ten points, six triples, two private witnesses per triple.

Scratch/checker material.  Nothing here proves W-ext or the target.
"""

from itertools import combinations, product

F_TRIPLES = ["abp", "epq", "qcf", "bcr", "ers", "ast"]


def build_F():
    pts = sorted(set("".join(F_TRIPLES)))
    edges = set()
    wits = []
    for k, t in enumerate(F_TRIPLES):
        for s in range(2):
            w = f"w{k}{s}"
            wits.append(w)
            for p in t:
                edges.add((w, p))
    verts = pts + wits
    return verts, edges, F_TRIPLES, pts, wits


F_VERTS, F_EDGES, _, F_POINTS, F_WITS = build_F()
F_INDEX = {v: i for i, v in enumerate(F_VERTS)}


def nbrs(adj, n):
    return [set(j for j in range(n) if (adj[i] >> j) & 1) for i in range(n)]


def add_edge(adj, u, v):
    adj[u] |= 1 << v
    adj[v] |= 1 << u


def from_edges(n, edges):
    adj = [0] * n
    for u, v in edges:
        if u != v:
            add_edge(adj, u, v)
    return adj


def edges_of(adj, n):
    out = []
    for u in range(n):
        for v in range(u + 1, n):
            if (adj[u] >> v) & 1:
                out.append((u, v))
    return out


def degrees(adj, n):
    return [adj[i].bit_count() for i in range(n)]


def edge_count(adj, n):
    return sum(degrees(adj, n)) // 2


# ---------------------------------------------------------------------------
# W, codegrees, completions
# ---------------------------------------------------------------------------

def pair_codegrees(adj, n):
    """Yield (u, v, common_bitmask, c) for all pairs."""
    for u in range(n):
        au = adj[u]
        for v in range(u + 1, n):
            C = au & adj[v]
            yield u, v, C, C.bit_count()


def stats(adj, n, want_hist=True):
    """Exact W statistics.  W = sum over pairs with >=2 completions of codegree."""
    c_hist = {}
    comp_hist = {}
    W = 0
    M = 0
    M3 = 0
    S = 0
    high = 0
    maxc = 0
    max_pair = None
    for u, v, C, c in pair_codegrees(adj, n):
        S += c
        if c > maxc:
            maxc = c
            max_pair = (u, v)
        if want_hist:
            c_hist[c] = c_hist.get(c, 0) + 1
        if c < 2:
            ncomp = 0
        else:
            ncomp = 0
            # count z != u,v with >=2 neighbours in C
            for z in range(n):
                if z == u or z == v:
                    continue
                if (adj[z] & C).bit_count() >= 2:
                    ncomp += 1
        if want_hist:
            comp_hist[ncomp] = comp_hist.get(ncomp, 0) + 1
        if ncomp >= 2:
            M += 1
            W += c
            if c == 3:
                M3 += 1
            if c > 3:
                high += c - 3
    e = edge_count(adj, n)
    return dict(n=n, e=e, S=S, W=W, M=M, M3=M3, high=high,
                c_hist=dict(sorted(c_hist.items())),
                comp_hist=dict(sorted(comp_hist.items())),
                maxc=maxc, max_pair=max_pair,
                coeff=e / n ** 1.5 if n else 0.0,
                W_over_n2=W / (n * n) if n else 0.0)


def fmt_stats(s):
    return (f"n={s['n']} e={s['e']} coeff={s['coeff']:.4f} "
            f"W={s['W']} W/n^2={s['W_over_n2']:.4f} maxc={s['maxc']} "
            f"M={s['M']} S={s['S']}")


# ---------------------------------------------------------------------------
# F subgraph search
# ---------------------------------------------------------------------------

def has_F_sat(adj, n, solver="cadical195"):
    """Exact non-induced F-subgraph existence.  Returns a mapping dict or None."""
    from pysat.solvers import Solver

    def var(f, v):
        return 1 + F_INDEX[f] * n + v

    clauses = []
    for f in F_VERTS:
        clauses.append([var(f, v) for v in range(n)])
        for v in range(n):
            for w in range(v + 1, n):
                clauses.append([-var(f, v), -var(f, w)])
    for v in range(n):
        for i, f in enumerate(F_VERTS):
            for g in F_VERTS[i + 1:]:
                clauses.append([-var(f, v), -var(g, v)])
    for f, g in F_EDGES:
        for u in range(n):
            clause = [-var(f, u)]
            au = adj[u]
            for w in range(n):
                if (au >> w) & 1:
                    clause.append(var(g, w))
            clauses.append(clause)
            clause = [-var(g, u)]
            for w in range(n):
                if (au >> w) & 1:
                    clause.append(var(f, w))
            clauses.append(clause)
    with Solver(name=solver, bootstrap_with=clauses) as s:
        ok = s.solve()
        model = s.get_model() if ok else None
    if not ok:
        return None
    return {f: next(v for v in range(n) if model[var(f, v) - 1] > 0) for f in F_VERTS}


def verify_F_mapping(adj, n, mapping):
    if len(set(mapping.values())) != len(F_VERTS):
        return False
    for f, g in F_EDGES:
        u, v = mapping[f], mapping[g]
        if not ((adj[u] >> v) & 1):
            return False
    return True


# ---------------------------------------------------------------------------
# Graph constructors
# ---------------------------------------------------------------------------

def complete_bipartite(a, b):
    n = a + b
    adj = [0] * n
    for i in range(a):
        for j in range(a, n):
            add_edge(adj, i, j)
    return adj, n


def join_clique_independent(a, m):
    """K_a join I_m."""
    n = a + m
    adj = [0] * n
    for i in range(a):
        for j in range(i + 1, a):
            add_edge(adj, i, j)
        for j in range(a, n):
            add_edge(adj, i, j)
    return adj, n


def ring_books(num, m, a=9):
    """num copies of K_{a,m}; consecutive books share one A-side vertex."""
    # A_b = shared[b] + (a-1) fresh; B_b = m fresh.
    n = num * (a - 1 + m) + num  # shared vertices num, fresh A num*(a-1), B num*m
    adj = [0] * n
    shared = list(range(num))
    nxt = num
    for b in range(num):
        A = [shared[b]]
        for _ in range(a - 1):
            A.append(nxt)
            nxt += 1
        B = list(range(nxt, nxt + m))
        nxt += m
        for x in A:
            for y in B:
                add_edge(adj, x, y)
    assert nxt == n
    return adj, n


def bridge(g1, g2, u=0, v=0):
    adj1, n1 = g1
    adj2, n2 = g2
    n = n1 + n2
    adj = adj1 + adj2
    add_edge(adj, u, n1 + v)
    return adj, n


def disjoint_union(g1, g2):
    adj1, n1 = g1
    adj2, n2 = g2
    n = n1 + n2
    adj = adj1 + [a << n1 for a in adj2]
    return adj, n


def sum_1(g1, g2, u=0, v=0):
    """Identify u of g1 with v of g2 (one shared vertex)."""
    adj1, n1 = g1
    adj2, n2 = g2
    # map g2 vertices: v -> u, others -> n1 + offset
    n = n1 + n2 - 1
    remap = {}
    nxt = n1
    for i in range(n2):
        if i == v:
            remap[i] = u
        else:
            remap[i] = nxt
            nxt += 1
    assert nxt == n
    adj = [0] * n
    for i in range(n1):
        for j in range(n1):
            if (adj1[i] >> j) & 1:
                add_edge(adj, i, j)
    for i in range(n2):
        for j in range(i + 1, n2):
            if (adj2[i] >> j) & 1:
                add_edge(adj, remap[i], remap[j])
    return adj, n


def sum_2(g1, g2, e1=(0, 1), e2=(0, 1)):
    """2-sum: identify edge e1 of g1 with edge e2 of g2 (order preserving)."""
    adj1, n1 = g1
    adj2, n2 = g2
    a, b = e1
    c, d = e2
    remap = {c: a, d: b}
    nxt = n1
    for i in range(n2):
        if i not in remap:
            remap[i] = nxt
            nxt += 1
    n = nxt
    adj = [0] * n
    for i in range(n1):
        for j in range(i + 1, n1):
            if (adj1[i] >> j) & 1:
                add_edge(adj, i, j)
    for i in range(n2):
        for j in range(i + 1, n2):
            if (adj2[i] >> j) & 1:
                add_edge(adj, remap[i], remap[j])
    return adj, n


def sum_3(g1, g2, tri1, tri2):
    """3-sum: identify the 3 vertices tri1 of g1 with tri2 of g2 in order."""
    adj1, n1 = g1
    adj2, n2 = g2
    remap = {tri2[k]: tri1[k] for k in range(3)}
    nxt = n1
    for i in range(n2):
        if i not in remap:
            remap[i] = nxt
            nxt += 1
    n = nxt
    adj = [0] * n
    for i in range(n1):
        for j in range(i + 1, n1):
            if (adj1[i] >> j) & 1:
                add_edge(adj, i, j)
    for i in range(n2):
        for j in range(i + 1, n2):
            if (adj2[i] >> j) & 1:
                add_edge(adj, remap[i], remap[j])
    return adj, n


# ---------------------------------------------------------------------------
# P_Q (Wang-Zhao coset host), simple graph (loops deleted)
# ---------------------------------------------------------------------------

class GF:
    def __init__(self, j):
        self.j = j
        self.q = 3 ** j
        polys = {
            1: [0, 1],
            2: [1, 0, 1],
            3: [1, 2, 0, 1],
            4: [2, 1, 0, 0, 1],
        }
        self.mod = polys[j]
        self.red = [(-self.mod[i]) % 3 for i in range(j)]

    def add(self, a, b):
        return tuple((x + y) % 3 for x, y in zip(a, b))

    def sub(self, a, b):
        return tuple((x - y) % 3 for x, y in zip(a, b))

    def neg(self, a):
        return tuple((-x) % 3 for x in a)

    def mul(self, a, b):
        j = self.j
        res = [0] * (2 * j - 1)
        for i, x in enumerate(a):
            if x:
                for k, y in enumerate(b):
                    if y:
                        res[i + k] = (res[i + k] + x * y) % 3
        for d in range(2 * j - 2, j - 1, -1):
            c = res[d]
            if c:
                res[d] = 0
                for i in range(j):
                    res[d - j + i] = (res[d - j + i] + c * self.red[i]) % 3
        return tuple(res[:j])

    def elements(self):
        return [tuple(t) for t in product(range(3), repeat=self.j)]

    def zero(self):
        return tuple([0] * self.j)

    def coset(self, a):
        return tuple(a[1:])

    def rep(self, c):
        return tuple([0] + list(c))


def build_pq(j, simple=True):
    F = GF(j)
    cosets = [tuple(t) for t in product(range(3), repeat=j - 1)]
    verts = [(X, c) for X in F.elements() for c in cosets]
    idx = {v: i for i, v in enumerate(verts)}
    n = len(verts)
    adj = [0] * n
    loops = []
    for i, (X, c) in enumerate(verts):
        for A in F.elements():
            t = F.coset(F.mul(A, X))
            cp = tuple((t[k] - c[k]) % 3 for k in range(j - 1))
            k = idx[(A, cp)]
            if k == i:
                loops.append(i)
            elif not (simple and k == i):
                adj[i] |= 1 << k
    if simple:
        for i in range(n):
            adj[i] &= ~(1 << i)
    return F, verts, idx, adj, loops


def subgraph(adj, n, keep):
    """Induced subgraph on sorted vertex list keep."""
    keep = list(keep)
    m = len(keep)
    pos = {v: i for i, v in enumerate(keep)}
    out = [0] * m
    for i, u in enumerate(keep):
        for v in keep:
            if (adj[u] >> v) & 1:
                add_edge(out, i, pos[v])
    return out, m


def delete_vertices(adj, n, drop):
    keep = [i for i in range(n) if i not in set(drop)]
    return subgraph(adj, n, keep)


# ---------------------------------------------------------------------------
# PG(2,q) incidence graph (q prime power; q=3,5,7 fine)
# ---------------------------------------------------------------------------

def pg_points(q):
    """Points of PG(2,q): normalized nonzero triples over F_q, q prime."""
    pts = []
    for a in range(q):
        for b in range(q):
            for c in range(q):
                if (a, b, c) == (0, 0, 0):
                    continue
                # normalize first nonzero coordinate to 1
                t = (a, b, c)
                inv = None
                for x in t:
                    if x % q:
                        inv = pow(x, -1, q)
                        break
                t = tuple((x * inv) % q for x in t)
                if t not in pts:
                    pts.append(t)
    return pts


def pg_lines(q):
    """Lines of PG(2,q): normalized nonzero covectors."""
    return pg_points(q)


def pg_incidence(q):
    """Bipartite incidence graph of PG(2,q): points 0..v-1, lines v..2v-1."""
    pts = pg_points(q)
    lines = pg_lines(q)
    v = len(pts)
    n = 2 * v
    adj = [0] * n
    for i, p in enumerate(pts):
        for j, l in enumerate(lines):
            if sum(p[k] * l[k] for k in range(3)) % q == 0:
                add_edge(adj, i, v + j)
    return adj, n, pts, lines


def check_pg(q):
    pts = pg_points(q)
    lines = pg_lines(q)
    v = q * q + q + 1
    assert len(pts) == v, (q, len(pts), v)
    assert len(lines) == v, (q, len(lines), v)
    # every line has q+1 points, every point on q+1 lines
    for l in lines:
        cnt = sum(1 for p in pts if sum(p[k] * l[k] for k in range(3)) % q == 0)
        assert cnt == q + 1, (q, l, cnt)
    return True
