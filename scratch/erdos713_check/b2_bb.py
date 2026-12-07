"""Targeted B-B 2-sum test.

Shared pair: two B-side vertices of K_{9,M} (absolute N+9, N+10) and a P_Q
pair with no common neighbours (e.g. same column).  The shared pair are
witness-side in the book; the 1+19 cuts need an isolated point adjacent to
both, which a no-common-neighbour P_Q pair blocks.  The 17+3 cuts need the
shared pair to be points; the book bipartition can be swapped, so this is not
an absolute parity obstruction.  SAT decides.

Run q=2 (Q=9) first; if F-free, the same gluing at Q=27 is the interesting
asymptotic test.
"""

import sys, time

sys.path.insert(0, r"scratch\erdos713_check")
from b2_stress import two_sum, stats, W_book
from satF import solve_subgraph


def run(j, m, pair, book_pair):
    N = 3 ** (2 * j) // 3  # Q^2/3
    u2 = N + book_pair[0]
    v2 = N + book_pair[1]
    n, nbr = two_sum(j, m, pair[0], pair[1], u2, v2)
    e, bic, bip = stats(n, nbr)
    W = W_book(m)
    gap = 3 ** 0.5 / 2 - e / n ** 1.5
    ratio = W / (gap * gap * n * n) if gap > 1e-12 else float("inf")
    print(f"Q={3**j} M={m} P{pair} book{book_pair}: n={n} e={e} "
          f"bic={bic} bip={bip} coeff={e/n**1.5:.4f} gap={gap:.4f} "
          f"W={W} W/n^2={W/n**2:.4f} ratio={ratio:.2f}", flush=True)
    st = time.time()
    mp = solve_subgraph(n, nbr)
    print(f"  F={mp is not None} time={time.time()-st:.1f}s", flush=True)
    return mp


if __name__ == "__main__":
    which = sys.argv[1] if len(sys.argv) > 1 else "q9"
    if which == "q9":
        run(2, 12, (0, 1), (9, 10))
    elif which == "q9m22":
        run(2, 22, (0, 1), (9, 10))
    elif which == "q27":
        run(3, 12, (0, 1), (9, 10))
