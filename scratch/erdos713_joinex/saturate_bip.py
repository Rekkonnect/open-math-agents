"""Bipartite saturation of a deletion-free bipartite host.

Only cross-part missing edges are considered, so the graph stays bipartite.
Starts from the B_Q Q=9 deletion-free subgraph (n=54, e=151).
"""

import sys, json, random, time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from jexlib import *
from bq import build_bq


def saturate_bip(adj, n, part, max_checks=500, seed=1, verbose=True):
    rng = random.Random(seed)
    cur = list(adj)
    present = set(tuple(sorted(e)) for e in edges_of(cur, n))
    missing = [(u, v) for u in part[0] for v in part[1] if (min(u, v), max(u, v)) not in present]
    rng.shuffle(missing)
    added = 0
    checks = 0
    t0 = time.time()
    for u, v in missing:
        if checks >= max_checks:
            break
        checks += 1
        add_edge(cur, u, v)
        res = find_deletion(cur, n)
        if res is None:
            added += 1
            if verbose:
                print(f"  kept ({u},{v}); e={edge_count(cur,n)} "
                      f"coeff={edge_count(cur,n)/n**1.5:.4f}", flush=True)
        else:
            cur[u] &= ~(1 << v)
            cur[v] &= ~(1 << u)
        if verbose and checks % 50 == 0:
            print(f"  checks={checks} added={added} e={edge_count(cur,n)} "
                  f"({time.time()-t0:.1f}s)", flush=True)
    return cur, added, checks


if __name__ == "__main__":
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    max_checks = int(sys.argv[2]) if len(sys.argv) > 2 else 400
    adj0, n = build_bq(2)
    N = n // 2
    part = (list(range(N)), list(range(N, n)))
    data = json.load(open(HERE / "hitset_bq2_random_3.json"))
    cur = list(adj0)
    for u, v in data["deaths"]:
        cur[u] &= ~(1 << v)
        cur[v] &= ~(1 << u)
    e0 = edge_count(cur, n)
    print(f"start bipartite: n={n} e={e0} coeff={e0/n**1.5:.4f}", flush=True)
    cur, added, checks = saturate_bip(cur, n, part, max_checks=max_checks, seed=seed)
    e = edge_count(cur, n)
    print(f"RESULT n={n} e={e} added={added} checks={checks} coeff={e/n**1.5:.4f}",
          flush=True)
    out = HERE / f"saturate_bip_{seed}.json"
    out.write_text(json.dumps({"n": n, "e0": e0, "e": e, "added": added,
                               "checks": checks, "edges": edges_of(cur, n)}),
                   encoding="utf-8")
    print(f"saved {out}", flush=True)
