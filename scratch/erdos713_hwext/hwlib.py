"""Shared utilities for the Erdos713.i W-ext checker pass (worker/erdos713-hwext).

All graphs are simple, represented by a list of integer bitmasks (row i bit j set
iff i~j).  F is the 22-vertex Wang-Zhao graph: ten points with six triples and
two private witnesses per triple.

Nothing here proves W-ext or the target.  Scratch/checker material.
"""

from itertools import combinations

# ---------------------------------------------------------------------------
# F and F-subgraph search
# ---------------------------------------------------------------------------

F_TRIPLES = ["abp", "epq", "qcf", "bcr", "ers", "ast"]


def build_F():
    """Return (verts, edges, triples, points, witnesses) for F."""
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


def nbrs_from_adj(adj, n):
    return [set(j for j in range(n) if (adj[i] >> j) & 1) for i in range(n)]


def nbrs_to_adj(nbr, n):
    adj = [0] * n
    for i in range(n):
        for j in nbr[i]:
            adj[i] |= 1 << j
    return adj


def has_F_sat(adj, n, solver="cadical195", verbose=False):
    """Exact F-subgraph existence via SAT.  Returns a mapping or None."""
    from pysat.solvers import Solver

    verts, edges, triples, pts, wits = build_F()
    fv = {v: i for i, v in enumerate(verts)}
    nbr = nbrs_from_adj(adj, n)

    def var(f, v):
        return 1 + fv[f] * n + v

    clauses = []
    for f in verts:
        clauses.append([var(f, v) for v in range(n)])
        for v in range(n):
            for w in range(v + 1, n):
                clauses.append([-var(f, v), -var(f, w)])
    for v in range(n):
        for i, f in enumerate(verts):
            for g in verts[i + 1:]:
                clauses.append([-var(f, v), -var(g, v)])
    for f, g in edges:
        for u in range(n):
            clauses.append([-var(f, u)] + [var(g, w) for w in nbr[u]])
            clauses.append([-var(g, u)] + [var(f, w) for w in nbr[u]])
    with Solver(name=solver, bootstrap_with=clauses) as s:
        ok = s.solve()
        model = s.get_model() if ok else None
    if not ok:
        return None
    return {f: next(v for v in range(n) if model[var(f, v) - 1] > 0) for f in verts}


def verify_F_mapping(nbr, mapping):
    """Check that a mapping of the 22 F-vertices is injective and edge-preserving."""
    verts, edges, *_ = build_F()
    if len(set(mapping.values())) != len(verts):
        return False
    for f, g in edges:
        if mapping[g] not in nbr[mapping[f]]:
            return False
    return True


# ---------------------------------------------------------------------------
# W, codegrees, completions, coefficient
# ---------------------------------------------------------------------------

def stats(adj, n, do_completions=True):
    """Exact codegree/completion statistics of a simple graph.

    W = sum over pairs with >=2 completions of the pair codegree.
    """
    pairs = n * (n - 1) // 2
    c_hist = {}
    comp_hist = {}
    W = 0
    M = 0
    M3 = 0
    excess = 0
    S = 0
    for u, v in combinations(range(n), 2):
        C = adj[u] & adj[v]
        c = C.bit_count()
        c_hist[c] = c_hist.get(c, 0) + 1
        S += c
        ncomp = 0
        if do_completions and c >= 2:
            for z in range(n):
                if z == u or z == v:
                    continue
                if (adj[z] & C).bit_count() >= 2:
                    ncomp += 1
        comp_hist[ncomp] = comp_hist.get(ncomp, 0) + 1
        if ncomp >= 2:
            M += 1
            W += c
            if c == 3:
                M3 += 1
            if c > 3:
                excess += c - 3
    e = sum(a.bit_count() for a in adj) // 2
    return dict(
        n=n, e=e, pairs=pairs, S=S, L=sum(v for c, v in c_hist.items() if c <= 2),
        W=W, M=M, M3=M3, excess=excess,
        c_hist=dict(sorted(c_hist.items())),
        comp_hist=dict(sorted(comp_hist.items())),
        coeff=e / n ** 1.5, W_over_n2=W / n ** 2,
        maxcodegree=max(c_hist) if c_hist else 0,
    )


def fmt_stats(s):
    return (f"n={s['n']} e={s['e']} coeff={s['coeff']:.4f} "
            f"S={s['S']} W={s['W']} W/n^2={s['W_over_n2']:.4f} "
            f"M={s['M']} M3={s['M3']} c_hist={s['c_hist']}")


# ---------------------------------------------------------------------------
# Graph constructors
# ---------------------------------------------------------------------------

def complete_bipartite(a, b):
    n = a + b
    adj = [0] * n
    for i in range(a):
        for j in range(a, n):
            adj[i] |= 1 << j
            adj[j] |= 1 << i
    return adj, n


def cycle_blowup(k, t):
    """Lexicographic product C_{2k}[K_t]: 2k parts of size t in a cycle."""
    parts = 2 * k
    n = parts * t
    adj = [0] * n
    part_of = [i // t for i in range(n)]

    def add(i, j):
        adj[i] |= 1 << j
        adj[j] |= 1 << i

    for p in range(parts):
        for q in (p - 1) % parts, (p + 1) % parts:
            if p < q:
                for i in range(p * t, (p + 1) * t):
                    for j in range(q * t, (q + 1) * t):
                        add(i, j)
    return adj, n


def join_books(num, m):
    """Ring R_num(m): num books K_{9,m}, consecutive books share one A vertex."""
    # book b has A-set of 9 vertices, B-set of m vertices; B complete to A.
    # Consecutive books share one A vertex: use A_b = shared[b] plus 8 fresh.
    n = num * (8 + m)  # shared vertices counted once: num*8 fresh A + num*m B + num shared
    adj = [0] * n
    shared = list(range(num))  # indices 0..num-1 are shared A vertices of books b (shared[b],shared[b+1])
    nxt = num

    def add(i, j):
        adj[i] |= 1 << j
        adj[j] |= 1 << i

    for b in range(num):
        # A vertices of book b: shared[b] and 8 fresh
        A = [shared[b]]
        for _ in range(8):
            A.append(nxt)
            nxt += 1
        B = list(range(nxt, nxt + m))
        nxt += m
        for a in A:
            for x in B:
                add(a, x)
    assert nxt == n, (nxt, n)
    return adj, n


def line_book(n_points, tri, t):
    """A host with `t` outside vertices all adjacent to the 3 core points `tri`."""
    core = max(tri) + 1
    n = max(core, n_points) + t
    adj = [0] * n
    for x in range(t):
        w = n_points + x
        for u in tri:
            adj[w] |= 1 << u
            adj[u] |= 1 << w
    return adj, n
