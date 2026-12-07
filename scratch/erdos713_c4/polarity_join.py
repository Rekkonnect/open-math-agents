"""Orthogonal polarity graph of PG(2,q): a C4-free host with
e ~ (1/2) q^3.  Join K_2 and check F.

By the C4 obstruction (F minus any <=5 vertices contains a C4), K_t v H is
F-free for t<=5 whenever H is C4-free.  This gives an infinite codegree>=4,
W=Theta(n^2) F-free family at coefficient -> 1/2.
"""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from c4lib import *
from join_hosts import join_host


def polarity_graph(q):
    pts = pg_points(q)
    n = len(pts)
    adj = [0] * n
    for i in range(n):
        for j in range(i + 1, n):
            if sum(pts[i][k] * pts[j][k] for k in range(3)) % q == 0:
                add_edge(adj, i, j)
    return adj, n


def count_c4(adj, n):
    # count pairs of vertices with >=2 common neighbours (each gives a C4)
    cnt = 0
    for u in range(n):
        for v in range(u + 1, n):
            c = (adj[u] & adj[v]).bit_count()
            if c >= 2:
                cnt += c * (c - 1) // 2
    return cnt


def run(q, t=2):
    adj, n = polarity_graph(q)
    c4 = count_c4(adj, n)
    s = stats(adj, n)
    print(f"polarity PG(2,{q}): n={n} e={s['e']} coeff={s['coeff']:.4f} "
          f"C4s={c4} maxc={s['maxc']}", flush=True)
    jadj, jn = join_host(t, (adj, n))
    js = stats(jadj, jn)
    print(f"K_{t} v polarity: n={jn} e={js['e']} coeff={js['coeff']:.4f} "
          f"W={js['W']} W/n^2={js['W_over_n2']:.4f} maxc={js['maxc']}", flush=True)
    m = has_F_sat(jadj, jn)
    if m is None:
        print("   F: NO", flush=True)
    else:
        print(f"   F: YES verified={verify_F_mapping(jadj, jn, m)}", flush=True)


def main():
    q = int(sys.argv[1]) if len(sys.argv) > 1 else 3
    t = int(sys.argv[2]) if len(sys.argv) > 2 else 2
    run(q, t)


if __name__ == "__main__":
    main()
