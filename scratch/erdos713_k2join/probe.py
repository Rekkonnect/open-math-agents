"""Probe candidate hosts H for the K_2-join question.

K_2 v H is F-free  <=>  H contains no F - {u,v} (231 graphs, 29 classes).

Use: python probe.py <name> [args...]
"""

import sys, time
from itertools import combinations
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from jlib import *

CLASSES = deletion_classes()
print(f"deletion isomorphism classes: {len(CLASSES)}", flush=True)


def contains_any_deletion(adj, n, verbose=True, conf_budget=None):
    e = edge_count(adj, n)
    unknown = []
    for i, (d, m, pair) in enumerate(CLASSES):
        if m > n or edge_count(d, m) > e:
            continue
        st, sol = has_subgraph_sat(adj, n, d, m, conf_budget=conf_budget)
        if st:
            return i, pair, sol
        if st is None:
            unknown.append((i, pair))
    if unknown:
        return "unknown", unknown, None
    return None, None, None


def stats(adj, n):
    e = edge_count(adj, n)
    return f"n={n} e={e} coeff={e / n ** 1.5:.4f}"


def report(name, adj, n, do_join=None, conf_budget=None):
    print(f"--- {name}: {stats(adj, n)}", flush=True)
    t0 = time.time()
    idx, pair, sol = contains_any_deletion(adj, n, conf_budget=conf_budget)
    tag = ("PRESENT class %s pair %s" % (idx, pair)) if idx not in (None, "unknown") \
        else ("UNKNOWN " + str(pair) if idx == "unknown" else "NONE")
    print(f"    deletion: {tag}  ({time.time() - t0:.1f}s)", flush=True)
    if do_join is None:
        do_join = n + 2 <= 44
    if do_join:
        t0 = time.time()
        jadj, jn = join_host(2, adj, n)
        m = has_F_sat(jadj, jn)
        print(f"    join F: {'NO' if m is None else 'YES'}  ({time.time() - t0:.1f}s)",
              flush=True)
        if m is not None:
            print(f"    verified={verify_F_mapping(jadj, jn, m)}", flush=True)
    return idx


# ---------------------------------------------------------------------------
# constructors
# ---------------------------------------------------------------------------

def polarity(q):
    pts = []
    for a in range(q):
        for b in range(q):
            for c in range(q):
                if (a, b, c) == (0, 0, 0):
                    continue
                t = (a, b, c)
                for x in t:
                    if x % q:
                        inv = pow(x, -1, q)
                        break
                t = tuple((y * inv) % q for y in t)
                if t not in pts:
                    pts.append(t)
    n = len(pts)
    adj = [0] * n
    for i in range(n):
        for j in range(i + 1, n):
            if sum(pts[i][k] * pts[j][k] for k in range(3)) % q == 0:
                add_edge(adj, i, j)
    return adj, n


def twin(adj, n, verts):
    verts = sorted(set(verts))
    out = list(adj) + [0] * len(verts)
    tw = {v: n + i for i, v in enumerate(verts)}
    for v in verts:
        w = tw[v]
        add_edge(out, v, w)
        for u in range(n):
            if (adj[v] >> u) & 1:
                add_edge(out, w, u)
    return out, n + len(verts)


def fan(adj, n, v, m):
    out = list(adj) + [0] * m
    for i in range(m):
        add_edge(out, v, n + i)
    return out, n + m


def k24():
    return from_edges(6, [(i, 2 + j) for i in range(2) for j in range(4)]), 6


def two_sum(g1, g2, e1, e2):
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
    out = [0] * n
    for i in range(n1):
        for j in range(i + 1, n1):
            if (adj1[i] >> j) & 1:
                add_edge(out, i, j)
    for i in range(n2):
        for j in range(i + 1, n2):
            if (adj2[i] >> j) & 1:
                add_edge(out, remap[i], remap[j])
    return out, n


def main():
    name = sys.argv[1] if len(sys.argv) > 1 else "k99"
    if name == "k99":
        report("K_{9,9}", *complete_bipartite(9, 9))
    elif name == "k77":
        report("K_{7,12}", *complete_bipartite(7, 12))
    elif name == "k8m":
        m = int(sys.argv[2]) if len(sys.argv) > 2 else 12
        report(f"K_{{8,{m}}}", *complete_bipartite(8, m))
    elif name == "pol":
        q = int(sys.argv[2]) if len(sys.argv) > 2 else 3
        report(f"polarity({q})", *polarity(q))
    elif name == "poltwin":
        q = int(sys.argv[2]) if len(sys.argv) > 2 else 3
        k = int(sys.argv[3]) if len(sys.argv) > 3 else 6
        adj, n = polarity(q)
        adj, n = twin(adj, n, list(range(min(k, n))))
        report(f"polarity({q})+{min(k, len(adj) - k)} twins", adj, n)
    elif name == "polfan":
        q = int(sys.argv[2]) if len(sys.argv) > 2 else 3
        m = int(sys.argv[3]) if len(sys.argv) > 3 else 13
        adj, n = polarity(q)
        adj, n = fan(adj, n, 0, m)
        report(f"polarity({q})+fan{m}", adj, n)
    else:
        raise SystemExit(f"unknown candidate {name}")


if __name__ == "__main__":
    main()
