"""Overlap probes: attach a small book (K_{2,4} or K_{9,M}) to a dense
F-free host by a 2-sum (shared edge) or 3-sum (shared independent triple).

The F 2-cut {a,s} splits into 17+3; the 3-vertex star can live in a K_{2,4}.
The question is whether a dense host supplies the 17-vertex component.
"""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from c4lib import *


def pg3sum(q):
    adjp, np_, _, _ = pg_incidence(q)
    k, nk = complete_bipartite(2, 4)
    # K_{2,4}: A=0,1; B=2,3,4,5.  Identify B vertices 2,3,4 with P,Q,R in PG.
    # PG points are 0..v-1 (lines are v..2v-1); pick 0,1,2.
    return sum_3((adjp, np_), (k, nk), (0, 1, 2), (2, 3, 4))


def p9_3sum():
    _, _, _, adj, _ = build_pq(2)
    n = len(adj)
    k, nk = complete_bipartite(2, 4)
    # pick three core points in different columns if possible: 0,1,9
    return sum_3((adj, n), (k, nk), (0, 1, 9), (2, 3, 4))


def k11_k24_2sum():
    a, na = complete_bipartite(11, 11)
    k, nk = complete_bipartite(2, 4)
    return sum_2((a, na), (k, nk), (0, 11), (0, 1))


def k10_k24_2sum():
    a, na = complete_bipartite(10, 10)
    k, nk = complete_bipartite(2, 4)
    return sum_2((a, na), (k, nk), (0, 10), (0, 1))


def k9m_k24_2sum(m):
    a, na = complete_bipartite(9, m)
    k, nk = complete_bipartite(2, 4)
    return sum_2((a, na), (k, nk), (0, 9), (0, 1))


def k11_k24_3sum():
    a, na = complete_bipartite(11, 11)
    k, nk = complete_bipartite(2, 4)
    # identify three B-side vertices (2,3,4) of K24 with three A-side vertices of K11,11
    return sum_3((a, na), (k, nk), (0, 1, 2), (2, 3, 4))


def k11_k9m_3sum(m):
    a, na = complete_bipartite(11, 11)
    b, nb = complete_bipartite(9, m)
    # identify 3 A-side vertices of the K_{9,m} with 3 A-side vertices of K_{11,11}
    return sum_3((a, na), (b, nb), (0, 1, 2), (0, 1, 2))


CASES = {
    "pg3sum_q3": lambda: pg3sum(3),
    "p9_3sum": p9_3sum,
    "k11_k24_2sum": k11_k24_2sum,
    "k10_k24_2sum": k10_k24_2sum,
    "k9m12_k24_2sum": lambda: k9m_k24_2sum(12),
    "k11_k24_3sum": k11_k24_3sum,
    "k11_k9m12_3sum": lambda: k11_k9m_3sum(12),
}


def main():
    names = sys.argv[1:] or list(CASES)
    for name in names:
        adj, n = CASES[name]()
        s = stats(adj, n)
        print(f"== {name}: n={n} e={s['e']} coeff={s['coeff']:.4f} "
              f"W={s['W']} W/n^2={s['W_over_n2']:.4f} maxc={s['maxc']}", flush=True)
        mapping = has_F_sat(adj, n)
        if mapping is None:
            print("   F: NO", flush=True)
        else:
            print(f"   F: YES verified={verify_F_mapping(adj, n, mapping)}", flush=True)


if __name__ == "__main__":
    main()
