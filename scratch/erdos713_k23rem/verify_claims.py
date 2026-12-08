"""Verify the specific deletion mappings reported in K23REM_LOG.md."""

import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent.parent / "erdos713_k2join"))
sys.path.insert(0, str(Path(__file__).parent))
from jlib import *
from probe import CLASSES, has_subgraph_sat
from boundary_certs import verify_pattern


def check(name, adj, n, cls):
    d, m, pair = CLASSES[cls]
    t0 = time.time()
    st, sol = has_subgraph_sat(adj, n, d, m, solver="cadical195")
    dt = time.time() - t0
    ok = verify_pattern(adj, n, d, m, sol) if st else False
    print(f"{name}: class {cls} pair {pair} status={st} verified={ok} ({dt:.1f}s)", flush=True)


def main():
    from triplane import pg32_triplane
    adj, n = pg32_triplane()
    check("PG(3,2) triplane", adj, n, 0)

    from triplane_search import develop_cyclic
    D = [0, 2, 6, 7, 8, 10]
    adj, n = develop_cyclic(D, 11)
    check("(11,6,3) triplane", adj, n, 7)

    from bq_dirs import bq_dirs
    adj, n = bq_dirs(9, [0, 1, 2])
    check("B_Q Q=9 D=3", adj, n, 0)

    from furedi import furedi
    adj0, n0, _ = furedi(13, 2)
    n = n0 + 2
    adj = list(adj0) + [0, 0]
    for u in (44, 82, 10, 15):
        add_edge(adj, n0, u)
    for u in (44, 82, 10, 49):
        add_edge(adj, n0 + 1, u)
    check("Furedi high 2-vertex gadget", adj, n, 11)


if __name__ == "__main__":
    main()
