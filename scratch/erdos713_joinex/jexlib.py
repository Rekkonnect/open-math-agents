"""Shared utilities for the Erdos713 Join-ex checker pass.

Builds on scratch/erdos713_k2join/jlib.py (F, deletions, SAT subgraph search).
No target claim; scratch/checker material.
"""

import sys
from itertools import combinations
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "erdos713_k2join"))

from jlib import (
    N_F, F_VERTS, F_EDGES, F_POINTS, F_WITS,
    add_edge, from_edges, edges_of, degrees, edge_count,
    adj_from_F_minus, induced, components, c4_count, codeg_hist,
    bipartition, has_subgraph_sat, has_F_sat, verify_F_mapping,
    deletion_classes, join_host, complete_bipartite, disjoint_union,
)

_CLASSES = None


def classes():
    global _CLASSES
    if _CLASSES is None:
        _CLASSES = deletion_classes()
    return _CLASSES


def pq_graph(j):
    """Simple graph P_Q (Wang-Zhao coset host), loops removed, as bitmasks."""
    sys.path.insert(0, str(HERE.parent / "erdos713_check"))
    from pq import build_pq
    F, verts, idx, adj, loops = build_pq(j)
    n = len(verts)
    out = [0] * n
    for i in range(n):
        for k in range(i + 1, n):
            if (adj[i] >> k) & 1:
                add_edge(out, i, k)
    return out, n


def find_deletion(adj, n, solver="cadical195", classes_list=None, skip=(), conf_budget=None,
                  verbose=False):
    """Find one deletion copy. Returns (idx, pair, sol) or None/('unknown', ...)."""
    cs = classes_list if classes_list is not None else classes()
    e = edge_count(adj, n)
    unknown = []
    for i, (d, m, pair) in enumerate(cs):
        if i in skip:
            continue
        if m > n or edge_count(d, m) > e:
            continue
        st, sol = has_subgraph_sat(adj, n, d, m, solver=solver, conf_budget=conf_budget)
        if st:
            return i, pair, sol
        if st is None:
            unknown.append((i, pair))
    if unknown:
        return "unknown", unknown, None
    return None


def mapped_edges(pat_adj, pat_n, sol):
    return [(sol[u], sol[v]) for u, v in edges_of(pat_adj, pat_n)]
