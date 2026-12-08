"""Saturate a deletion-free host: add missing edges while staying deletion-free.

This gives a lower bound on the finite deletion-free extremal number at fixed n.
"""

import sys, json, random, time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from jexlib import *
from bq import build_bq


def saturate(adj, n, max_checks=500, seed=1, verbose=True):
    rng = random.Random(seed)
    cur = list(adj)
    present = set(tuple(sorted(e)) for e in edges_of(cur, n))
    missing = [(u, v) for u in range(n) for v in range(u + 1, n) if (u, v) not in present]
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
                print(f"  kept edge ({u},{v}); e={edge_count(cur,n)} "
                      f"coeff={edge_count(cur,n)/n**1.5:.4f}", flush=True)
        else:
            cur[u] &= ~(1 << v)
            cur[v] &= ~(1 << u)
        if verbose and checks % 50 == 0:
            print(f"  checks={checks} added={added} e={edge_count(cur,n)} "
                  f"({time.time()-t0:.1f}s)", flush=True)
    return cur, added, checks


if __name__ == "__main__":
    which = sys.argv[1] if len(sys.argv) > 1 else "bq9best"
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    max_checks = int(sys.argv[3]) if len(sys.argv) > 3 else 500
    if which == "bq9best":
        adj0, n = build_bq(2)
        data = json.load(open(HERE / "hitset_bq2_random_3.json"))
        cur = list(adj0)
        for u, v in data["deaths"]:
            cur[u] &= ~(1 << v)
            cur[v] &= ~(1 << u)
    elif which == "pq9best":
        adj0, n = pq_graph(2)
        data = json.load(open(HERE / "hitset_pq9_max_1.json"))
        cur = list(adj0)
        for u, v in data["deaths"]:
            cur[u] &= ~(1 << v)
            cur[v] &= ~(1 << u)
    elif which.startswith("json:"):
        data = json.load(open(which[5:]))
        n = data["n"]
        cur = from_edges(n, [tuple(e) for e in data["edges"]])
    elif which.startswith("furedi"):
        _, t, q = which.split("-")
        sys.path.insert(0, str(HERE.parent / "erdos713_k2join"))
        from furedi import furedi
        adj0, n, _ = furedi(int(q), int(t))
        cur = list(adj0)
    else:
        raise SystemExit("unknown")
    e0 = edge_count(cur, n)
    print(f"start {which}: n={n} e={e0} coeff={e0/n**1.5:.4f}", flush=True)
    cur, added, checks = saturate(cur, n, max_checks=max_checks, seed=seed)
    e = edge_count(cur, n)
    print(f"RESULT n={n} e={e} added={added} checks={checks} coeff={e/n**1.5:.4f}",
          flush=True)
    out = HERE / f"saturate_{which}_{seed}.json"
    out.write_text(json.dumps({"host": which, "n": n, "e0": e0, "e": e,
                               "added": added, "checks": checks,
                               "edges": edges_of(cur, n)}), encoding="utf-8")
    print(f"saved {out}", flush=True)
