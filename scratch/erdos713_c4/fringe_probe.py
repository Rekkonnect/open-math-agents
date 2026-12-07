"""Fringe probes for K_{a,M}, a <= 9: how much structure on the large side is allowed?

Prior K9 fringe lemma: for K_{9,M}, an outside vertex with two large-side
neighbours creates F; the large-side induced graph must be a matching.

Question: for smaller a, can several outside vertices sharing two large-side
neighbours create F by supplying the missing F-points?  If yes, the book
fringe is rigid for every a, not just a=9.
"""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from c4lib import *


def k_book_plus(a, m, outside_edges, extra_edges=()):
    """K_{a,m} with parts A=0..a-1, B=a..a+m-1, plus outside vertices
    a+m .. and edges given as (outside_index, target_vertex) plus extra host edges."""
    n = a + m + len({u for u, v in outside_edges})
    # ensure contiguous outside labels 0..k-1
    outs = sorted({u for u, v in outside_edges})
    remap = {u: a + m + i for i, u in enumerate(outs)}
    n = a + m + len(outs)
    adj = [0] * n
    for i in range(a):
        for j in range(a, a + m):
            add_edge(adj, i, j)
    for u, v in outside_edges:
        add_edge(adj, remap[u], v)
    for u, v in extra_edges:
        add_edge(adj, u, v)
    return adj, n


def run(label, adj, n, timeout=None):
    s = stats(adj, n)
    print(f"{label}: n={n} e={s['e']} coeff={s['coeff']:.4f} W={s['W']} "
          f"maxc={s['maxc']}", flush=True)
    mapping = has_F_sat(adj, n)
    if mapping is None:
        print("   F: NO")
    else:
        ok = verify_F_mapping(adj, n, mapping)
        print(f"   F: YES verified={ok}")


def main():
    a = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    m = int(sys.argv[2]) if len(sys.argv) > 2 else 12
    print(f"== K_{a},{m} fringe probes ==")
    # baseline
    adj, n = k_book_plus(a, m, [])
    run("baseline", adj, n)
    # one outside vertex with 2 B-neighbours
    adj, n = k_book_plus(a, m, [(0, a), (0, a + 1)])
    run("z-2B (one outside)", adj, n)
    # two outside vertices sharing the same 2 B-neighbours
    adj, n = k_book_plus(a, m, [(0, a), (0, a + 1), (1, a), (1, a + 1)])
    run("z1,z2 share 2B", adj, n)
    # two outside vertices sharing 3 B-neighbours
    adj, n = k_book_plus(a, m, [(0, a), (0, a + 1), (0, a + 2),
                                (1, a), (1, a + 1), (1, a + 2)])
    run("z1,z2 share 3B", adj, n)
    # path of length 2 in B
    adj, n = k_book_plus(a, m, [], [(a, a + 1), (a + 1, a + 2)])
    run("B-path2", adj, n)
    # matching in B (should stay F-free by prior K9 result for a=9)
    adj, n = k_book_plus(a, m, [], [(a, a + 1), (a + 2, a + 3)])
    run("B-matching2", adj, n)
    # a B vertex complete to 3 outside vertices: outside vertices independent,
    # each has 1 B-neighbour -> no triple among them, but they are points?
    adj, n = k_book_plus(a, m, [(0, a), (1, a), (2, a)])
    run("3 outs share 1B", adj, n)


if __name__ == "__main__":
    main()
