"""Single outside vertex attached to t vertices of the large side of K_{a,M}.

Hypothesis: in an F-free host, an outside vertex has at most f(a) large-side
neighbours, with f(9)=1 (prior lemma: 2 creates F) and f(a) increasing as a
decreases.  This is the generalized K9 fringe.
"""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from c4lib import *


def build(a, m, t, extra=0):
    n = a + m + 1 + extra
    adj = [0] * n
    for i in range(a):
        for j in range(a, a + m):
            add_edge(adj, i, j)
    z = a + m
    for j in range(a, a + t):
        add_edge(adj, z, j)
    return adj, n


def main():
    a = int(sys.argv[1])
    t = int(sys.argv[2])
    m = int(sys.argv[3]) if len(sys.argv) > 3 else 20
    adj, n = build(a, m, t)
    s = stats(adj, n)
    print(f"K_{a},{m} + z-{t}B: n={n} e={s['e']} coeff={s['coeff']:.4f} "
          f"W={s['W']} maxc={s['maxc']}", flush=True)
    mapping = has_F_sat(adj, n)
    if mapping is None:
        print("F: NO", flush=True)
    else:
        print(f"F: YES verified={verify_F_mapping(adj, n, mapping)}", flush=True)


if __name__ == "__main__":
    main()
