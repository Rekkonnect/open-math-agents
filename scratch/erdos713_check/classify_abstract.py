"""Abstract analysis of F-embeddings into t-fold incidence structures.

F is the incidence graph of six triples

    T1=abp, T2=epq, T3=qcf, T4=bcr, T5=ers, T6=ast

(10 points, 12 private witnesses = 2 copies per triple).

If the host is the t-fold incidence graph of a partial linear space
(points P, lines L, each line repeated t times), then an F-copy must map
the 10-point side of F into one bipartition class of the host and the
12 witnesses into the other.

Primal orientation (10 points -> P, witnesses -> line copies):
each triple Ti must be collinear on some underlying line L_i.  Two
triples may share an underlying line, but then they need 2 distinct
copies each.  The underlying line labels induce a partition of the six
triples.  If the quotient incidence graph (10 points + line classes)
contains a cycle of length < 12, it cannot live in a girth-12 incidence
graph (generalized hexagon).  If it is the all-one-line star, 12 copies
of one line are needed.

Dual orientation (10 points -> line copies, witnesses -> P):
each triple of line copies needs 2 common point-neighbours.  In a
partial linear space two distinct lines share at most one point, so the
three copies must be copies of one line; connectivity forces all six
triples onto one line, needing 10 distinct line copies (and 12 witness
points on it).

This script enumerates the partitions abstractly and reports which ones
are *not* excluded by girth/copy counting.  A feasible partition means
a girth-12 host might contain F; an infeasible one is ruled out for all
such hosts.
"""

from itertools import combinations

TRIPLES = [
    ("a", "b", "p"),
    ("e", "p", "q"),
    ("q", "c", "f"),
    ("b", "c", "r"),
    ("e", "r", "s"),
    ("a", "s", "t"),
]
POINTS = sorted(set("".join("".join(t) for t in TRIPLES)))
print("points", POINTS, len(POINTS))


def partitions(n):
    """All set partitions of range(n) as lists of blocks."""
    if n == 0:
        yield []
        return
    first = 0
    for rest in partitions(n - 1):
        # add element n-1 to existing blocks or new block
        yield from _add(rest, n - 1)


def _add(part, x):
    for i in range(len(part)):
        new = [list(b) for b in part]
        new[i].append(x)
        yield from _add(new, x + 1)
    yield [list(b) for b in part] + [[x]]


def all_partitions(n):
    out = []

    def rec(i, blocks):
        if i == n:
            out.append([list(b) for b in blocks])
            return
        for b in blocks:
            b.append(i)
            rec(i + 1, blocks)
            b.pop()
        blocks.append([i])
        rec(i + 1, blocks)
        blocks.pop()

    rec(0, [])
    return out


def quotient_graph(part):
    """Bipartite graph: 10 point nodes, one node per block of triples."""
    pt_index = {p: i for i, p in enumerate(POINTS)}
    # line class id per triple
    cls = {}
    for bi, block in enumerate(part):
        for ti in block:
            cls[ti] = bi
    k = len(part)
    adj = {("P", i): set() for i in range(len(POINTS))}
    adj.update({("L", j): set() for j in range(k)})
    edges = set()
    for ti, tri in enumerate(TRIPLES):
        for p in tri:
            u = ("P", pt_index[p])
            v = ("L", cls[ti])
            adj[u].add(v)
            adj[v].add(u)
            edges.add((u, v))
    return adj, edges, cls


def girth_bipartite(adj):
    """Shortest cycle length (exact, small graph)."""
    best = 10 ** 9
    nodes = list(adj)
    for s in nodes:
        dist = {s: 0}
        parent = {s: None}
        stack = [s]
        while stack:
            u = stack.pop(0)
            for v in adj[u]:
                if v not in dist:
                    dist[v] = dist[u] + 1
                    parent[v] = u
                    stack.append(v)
                elif parent[u] != v:
                    best = min(best, dist[u] + dist[v] + 1)
    return best


def main():
    parts = all_partitions(6)
    print("partitions", len(parts))
    rows = []
    for part in parts:
        adj, edges, cls = quotient_graph(part)
        g = girth_bipartite(adj)
        maxclass = max(len(b) for b in part)
        # copies needed for 2 witnesses per triple on the same line
        copies_needed = 2 * maxclass
        rows.append((part, g, maxclass, copies_needed, len(part)))
    for t in range(4, 13):
        feasible = [r for r in rows if r[1] >= 12 and r[3] <= t]
        # also ignore the all-one-line star: it needs 12 copies (12 witnesses)
        feasible = [r for r in feasible if not (len(r[0]) == 1)]
        print(f"t={t}: feasible partitions with girth>=12, copies<={t}: {len(feasible)}")
        for part, g, mc, cn, nl in feasible[:20]:
            print("   ", part, "girth", g, "maxclass", mc, "lines", nl)
    # print the minimum girth partitions by maxclass
    print("\nminimum girth over partitions with maxclass<=2:")
    sub = [r for r in rows if r[2] <= 2]
    print("  count", len(sub), "min girth", min(r[1] for r in sub))
    print("\nall partitions with girth>=12 (any maxclass):")
    for part, g, mc, cn, nl in rows:
        if g >= 12:
            print("   ", part, "girth", g, "maxclass", mc, "copies", cn)


if __name__ == "__main__":
    main()
