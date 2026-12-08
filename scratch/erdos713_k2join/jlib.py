"""Shared utilities for the Erdos713.i K_2-join checker pass (worker/erdos713-k2join).

F is the 22-vertex Wang-Zhao graph: ten points, six triples, two private
witnesses per triple.  Edges are point-witness only.

Key exact fact used throughout (proved in the log, checked here):
  K_t v H contains F  <=>  H contains F - S for some S subset V(F), |S| <= t.
For t=2 this is 231 deletion graphs F - {u,v}.

Simple graphs are lists of integer bitmasks.  Scratch/checker material; no
target claim.
"""

from itertools import combinations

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
N_F = len(F_VERTS)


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


def adj_from_F_minus(drop):
    """Adjacency (on 0..N_F-1 with the dropped vertices still present but
    isolated) of F - drop, restricted-index-free: returns (adj, keep) where
    adj is on the full F index set and keep is the list of undeleted indices."""
    drop = set(drop)
    adj = [0] * N_F
    for a, b in F_EDGES:
        i, j = F_INDEX[a], F_INDEX[b]
        if i in drop or j in drop:
            continue
        add_edge(adj, i, j)
    keep = [i for i in range(N_F) if i not in drop]
    return adj, keep


def induced(adj, n, keep):
    keep = list(keep)
    m = len(keep)
    pos = {v: i for i, v in enumerate(keep)}
    out = [0] * m
    for i, u in enumerate(keep):
        au = adj[u]
        for v in keep:
            if (au >> v) & 1:
                out[i] |= 1 << pos[v]
    return out, m


def components(adj, n):
    seen = [False] * n
    comps = []
    for s in range(n):
        if seen[s]:
            continue
        stack = [s]
        seen[s] = True
        comp = []
        while stack:
            u = stack.pop()
            comp.append(u)
            au = adj[u]
            for v in range(n):
                if (au >> v) & 1 and not seen[v]:
                    seen[v] = True
                    stack.append(v)
        comps.append(sorted(comp))
    return comps


def c4_count(adj, n):
    """Number of (not necessarily induced) 4-cycles: sum_pairs C(c,2)."""
    tot = 0
    for u in range(n):
        au = adj[u]
        for v in range(u + 1, n):
            c = (au & adj[v]).bit_count()
            tot += c * (c - 1) // 2
    return tot


def codeg_hist(adj, n):
    h = {}
    for u in range(n):
        au = adj[u]
        for v in range(u + 1, n):
            c = (au & adj[v]).bit_count()
            h[c] = h.get(c, 0) + 1
    return dict(sorted(h.items()))


def bipartition(adj, n):
    """Return (side0, side1) or None if not bipartite."""
    color = [-1] * n
    for s in range(n):
        if color[s] != -1:
            continue
        color[s] = 0
        stack = [s]
        while stack:
            u = stack.pop()
            au = adj[u]
            for v in range(n):
                if (au >> v) & 1:
                    if color[v] == -1:
                        color[v] = 1 - color[u]
                        stack.append(v)
                    elif color[v] == color[u]:
                        return None
    s0 = [i for i in range(n) if color[i] == 0]
    s1 = [i for i in range(n) if color[i] == 1]
    return s0, s1


def triple_common(adj, n):
    """For each vertex z, the number of 3-subsets of N(z): doubled triples are
    those with >= 2 such witnesses.  Returns dict of pair-of-witness counts per
    triple (as frozenset) to keep memory small on big graphs."""
    from collections import defaultdict
    cnt = defaultdict(int)
    for z in range(n):
        nb = [v for v in range(n) if (adj[z] >> v) & 1]
        for tri in combinations(nb, 3):
            cnt[frozenset(tri)] += 1
    return cnt


def doubled_triples(adj, n, cap=10):
    """Triples with >= 2 common neighbours, capped (returns list)."""
    from collections import defaultdict
    cnt = defaultdict(int)
    for z in range(n):
        nb = [v for v in range(n) if (adj[z] >> v) & 1]
        for tri in combinations(nb, 3):
            cnt[tri] += 1
            if len(cnt) > 200000:
                break
    return [t for t, c in cnt.items() if c >= 2], cnt


# ---------------------------------------------------------------------------
# exact F subgraph search
# ---------------------------------------------------------------------------

def var(fi, v, n):
    return 1 + fi * n + v


def has_F_sat(adj, n, solver="cadical195"):
    """Exact non-induced F-subgraph existence: returns a mapping dict or None."""
    from pysat.solvers import Solver
    V = [var(i, v, n) for i in range(N_F) for v in range(n)]

    def x(i, v):
        return V[i * n + v]

    clauses = []
    for i in range(N_F):
        clauses.append([x(i, v) for v in range(n)])
        for v in range(n):
            for w in range(v + 1, n):
                clauses.append([-x(i, v), -x(i, w)])
    for v in range(n):
        for i in range(N_F):
            for j in range(i + 1, N_F):
                clauses.append([-x(i, v), -x(j, v)])
    for a, b in F_EDGES:
        i, j = F_INDEX[a], F_INDEX[b]
        for u in range(n):
            au = adj[u]
            cl = [-x(i, u)]
            for w in range(n):
                if (au >> w) & 1:
                    cl.append(x(j, w))
            clauses.append(cl)
            cl = [-x(j, u)]
            for w in range(n):
                if (au >> w) & 1:
                    cl.append(x(i, w))
            clauses.append(cl)
    with Solver(name=solver, bootstrap_with=clauses) as s:
        ok = s.solve()
        model = s.get_model() if ok else None
    if not ok:
        return None
    return {F_VERTS[i]: next(v for v in range(n) if model[x(i, v) - 1] > 0)
            for i in range(N_F)}


def verify_F_mapping(adj, n, mapping):
    if len(set(mapping.values())) != N_F:
        return False
    for a, b in F_EDGES:
        u, v = mapping[a], mapping[b]
        if not ((adj[u] >> v) & 1):
            return False
    return True


def has_subgraph_sat(adj, n, pat_adj, pat_n, solver="cadical195", conf_budget=None):
    """Generic non-induced subgraph existence (pattern given as adjacency).

    Returns (status, mapping): True (found), False (UNSAT), None (budget out)."""
    from pysat.solvers import Solver
    pe = edges_of(pat_adj, pat_n)

    def x(i, v):
        return 1 + i * n + v

    clauses = []
    for i in range(pat_n):
        clauses.append([x(i, v) for v in range(n)])
        for v in range(n):
            for w in range(v + 1, n):
                clauses.append([-x(i, v), -x(i, w)])
    for v in range(n):
        for i in range(pat_n):
            for j in range(i + 1, pat_n):
                clauses.append([-x(i, v), -x(j, v)])
    for a, b in pe:
        for u in range(n):
            au = adj[u]
            cl = [-x(a, u)]
            for w in range(n):
                if (au >> w) & 1:
                    cl.append(x(b, w))
            clauses.append(cl)
            cl = [-x(b, u)]
            for w in range(n):
                if (au >> w) & 1:
                    cl.append(x(a, w))
            clauses.append(cl)
    with Solver(name=solver, bootstrap_with=clauses) as s:
        if conf_budget is not None:
            s.conf_budget = conf_budget
        ok = s.solve_limited(expect_interrupt=True)
        model = s.get_model() if ok else None
    if ok is None:
        return None, None
    if not ok:
        return False, None
    return True, {i: next(v for v in range(n) if model[x(i, v) - 1] > 0)
                  for i in range(pat_n)}


def deletion_classes():
    """The 29 isomorphism classes of F - {u,v}, each as (adj, n, pair, keep).

    Uses exact graph isomorphism via networkx on 20-vertex graphs (fast)."""
    import networkx as nx

    def to_nx(adj, n):
        g = nx.Graph()
        g.add_nodes_from(range(n))
        for u, v in edges_of(adj, n):
            g.add_edge(u, v)
        return g

    reps = []          # list of (nxgraph, adj, n, pair)
    for u, v in combinations(range(N_F), 2):
        a, keep = adj_from_F_minus((u, v))
        d, m = induced(a, N_F, keep)
        g = to_nx(d, m)
        dup = False
        for h, _, _, _ in reps:
            if (g.number_of_nodes() == h.number_of_nodes()
                    and g.number_of_edges() == h.number_of_edges()
                    and sorted(dict(g.degree()).values()) ==
                        sorted(dict(h.degree()).values())
                    and nx.algorithms.isomorphism.GraphMatcher(g, h).is_isomorphic()):
                dup = True
                break
        if not dup:
            reps.append((g, d, m, (u, v)))
    return [(d, m, pair) for _, d, m, pair in reps]


def join_host(t, adj, n):
    N = n + t
    out = list(adj) + [0] * t
    for u in range(n, N):
        for v in range(n):
            add_edge(out, u, v)
    for u in range(n, N):
        for v in range(u + 1, N):
            add_edge(out, u, v)
    return out, N


def complete_bipartite(a, b):
    return from_edges(a + b, [(i, a + j) for i in range(a) for j in range(b)]), a + b


def disjoint_union(g1, g2):
    adj1, n1 = g1
    adj2, n2 = g2
    out = list(adj1) + [a << n1 for a in adj2]
    return out, n1 + n2


def sum_1(g1, g2, u=0, v=0):
    adj1, n1 = g1
    adj2, n2 = g2
    n = n1 + n2 - 1
    remap = {}
    nxt = n1
    for i in range(n2):
        if i == v:
            remap[i] = u
        else:
            remap[i] = nxt
            nxt += 1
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
