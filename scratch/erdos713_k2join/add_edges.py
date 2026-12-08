"""Add k random edges to Furedi's K_{2,3}-free graph (t=2) and test whether
K_2 v H acquires F.  The KST threshold for K_{2,3} is (sqrt2/2) n^{3/2}; if the
K_2-join threshold is exactly that constant, a few added edges should suffice.

Also supports 'path' mode: add the k edges of a fixed pattern.
"""

import sys, random, itertools
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from jlib import *
from furedi import furedi
from probe import contains_any_deletion

def add_random(adj, n, k, seed):
    rng = random.Random(seed)
    out = list(adj)
    es = edges_of(adj, n)
    non = [(u, v) for u in range(n) for v in range(u + 1, n)
           if not ((out[u] >> v) & 1)]
    rng.shuffle(non)
    for u, v in non[:k]:
        add_edge(out, u, v)
    return out


def run(q, k, seed=1, t=2):
    adj, n, _ = furedi(q, t)
    adj = add_random(adj, n, k, seed)
    e = edge_count(adj, n)
    thr = (2 ** 0.5 / 2) * n ** 1.5
    print(f"Furedi t={t} q={q} + {k} edges (seed {seed}): n={n} e={e} "
          f"coeff={e / n ** 1.5:.4f} KSTthr={thr:.1f}", flush=True)
    idx, pair, _ = contains_any_deletion(adj, n)
    print(f"   deletion: {'NONE' if idx is None else idx} "
          f"{'' if pair is None else pair}", flush=True)


if __name__ == "__main__":
    q = int(sys.argv[1]) if len(sys.argv) > 1 else 7
    ks = [int(x) for x in sys.argv[2:]] or [1, 2, 3]
    for k in ks:
        run(q, k, seed=1)
