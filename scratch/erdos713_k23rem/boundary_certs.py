"""Save and verify the finite boundary certificates of this pass.

1. partition host: Furedi q=13 partitioned into 7 three-limited 12-blocks,
   one new vertex per block.  n=91 e=624 coeff=0.7188 p3=441; has a deletion.
2. fatal 4-set host: new vertex on S=[60,4,39,43].  n=85 e=544 p3=8; deletion.
3. safe 4-set host: new vertex on S=[55,73,61,33].  n=85 e=544 p3=3; deletion-free.
"""

import sys
import json
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent.parent / "erdos713_k2join"))
sys.path.insert(0, str(Path(__file__).parent))
from jlib import *
from furedi import furedi
from partition_add import find_partition, build_host
from probe import contains_any_deletion, CLASSES


def verify_pattern(adj, n, d, m, sol):
    """Verify an injective edge-preserving map of the pattern d into the host."""
    if sol is None:
        return False
    vals = [sol[i] for i in range(m)]
    if len(set(vals)) != m:
        return False
    for i in range(m):
        for j in range(i + 1, m):
            if (d[i] >> j) & 1:
                u, v = sol[i], sol[j]
                if not ((adj[u] >> v) & 1):
                    return False
    return True


def save_with_deletion(path, name, adj, n, notes):
    e = edge_count(adj, n)
    h = codeg_hist(adj, n)
    t0 = time.time()
    idx, pair, sol = contains_any_deletion(adj, n, conf_budget=300000)
    dt = time.time() - t0
    deletion = None
    if idx not in (None, "unknown"):
        d, m, p = CLASSES[idx]
        ok = verify_pattern(adj, n, d, m, sol)
        deletion = dict(cls=idx, pair=[int(pair[0]), int(pair[1])] if pair else None,
                        mapping={str(k): int(v) for k, v in sol.items()},
                        verified=ok, solver="cadical195", seconds=dt)
        print(f"  deletion class {idx} pair {pair} verified={ok} ({dt:.1f}s)", flush=True)
    data = dict(name=name, n=n, e=e, coeff=e / n ** 1.5, maxcodeg=max(h),
                codegree_hist={str(k): v for k, v in h.items()},
                p3=h.get(3, 0), edges=[[u, v] for u, v in edges_of(adj, n)],
                deletion=deletion, notes=notes)
    json.dump(data, open(path, "w"), indent=1)
    print(f"saved {path}: n={n} e={e} p3={data['p3']} deletion={idx}", flush=True)


def main():
    outdir = Path(__file__).parent
    adj0, n0, _ = furedi(13, 2)

    # partition host
    block, viol = find_partition(adj0, n0, 7, seed=1, steps=100000)
    print("partition violation", viol, flush=True)
    if viol == 0:
        adj, n = build_host(adj0, n0, block, 7)
        save_with_deletion(outdir / "cert_partition91.json",
                           "Furedi q=13 partitioned into 7 three-limited 12-blocks + 7 vertices",
                           adj, n,
                           f"block assignment: {block}; e=624 coeff=0.7188; above sqrt2/2")

    # 4-set hosts
    for S, name, tag in [([60, 4, 39, 43], "Fatal 4-set new vertex", "cert_4set_fatal.json"),
                         ([55, 73, 61, 33], "Safe 4-set new vertex", "cert_4set_safe.json")]:
        n = n0 + 1
        adj = list(adj0) + [0]
        for u in S:
            add_edge(adj, n0, u)
        print(f"{tag}: S={S} n={n} e={edge_count(adj,n)} p3={codeg_hist(adj,n).get(3,0)}",
              flush=True)
        save_with_deletion(outdir / tag, name, adj, n, f"S={S}")


if __name__ == "__main__":
    main()
