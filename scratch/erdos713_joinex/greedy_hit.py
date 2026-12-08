"""Greedy edge-deletion hitting set for the 29 deletion patterns.

Start from a host H, repeatedly find a copy of some F-{u,v}, pick one edge of
the copy, delete it, and repeat.  Stops when no copy is found (deletion-free).
Reports the number of deleted edges and the coefficient of the remaining graph.

This is a heuristic upper bound on the edge-transversal number; it is a valid
certificate that the printed graph is deletion-free only after the final
find_deletion returns None.
"""

import sys, random, time, json
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from jexlib import *

import jlib


def remove_edges(adj, n, deaths):
    out = list(adj)
    for u, v in deaths:
        out[u] &= ~(1 << v)
        out[v] &= ~(1 << u)
    return out


def greedy(adj, n, mode="random", seed=1, max_steps=10000, verbose=True):
    rng = random.Random(seed)
    cur = list(adj)
    deaths = []
    counts = {}
    t0 = time.time()
    for step in range(max_steps):
        res = find_deletion(cur, n)
        if res is None:
            if verbose:
                print(f"  deletion-free after {len(deaths)} deletions ({time.time()-t0:.1f}s)",
                      flush=True)
            return deaths, cur
        idx, pair, sol = res
        if idx == "unknown":
            if verbose:
                print(f"  UNKNOWN patterns {pair} at step {step}", flush=True)
            return None, cur
        d, m, p = classes()[idx]
        med = mapped_edges(d, m, sol)
        for e in med:
            counts[e] = counts.get(e, 0) + 1
        if mode == "random":
            u, v = rng.choice(med)
        elif mode == "max":
            u, v = max(med, key=lambda e: (counts.get(e, 0), rng.random()))
        elif mode == "min":
            u, v = min(med, key=lambda e: (counts.get(e, 0), rng.random()))
        else:
            raise ValueError(mode)
        if (v, u) in deaths or (u, v) in deaths:
            # should not happen: the edge is present
            continue
        deaths.append((u, v))
        cur = remove_edges(adj, n, deaths)
        if verbose and step % 10 == 0:
            print(f"  step {step}: class={idx} deaths={len(deaths)} "
                  f"e={edge_count(cur,n)}", flush=True)
    print("  max_steps reached", flush=True)
    return deaths, cur


if __name__ == "__main__":
    which = sys.argv[1] if len(sys.argv) > 1 else "pq9"
    mode = sys.argv[2] if len(sys.argv) > 2 else "max"
    seed = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    max_steps = int(sys.argv[4]) if len(sys.argv) > 4 else 10000
    if which == "pq9":
        adj, n = pq_graph(2)
    elif which == "pq27":
        adj, n = pq_graph(3)
    elif which.startswith("bq"):
        j = int(which[2:]) if len(which) > 2 else 2
        from bq import build_bq
        adj, n = build_bq(j)
    elif which.startswith("furedi"):
        # furedi-t-q
        _, t, q = which.split("-")
        sys.path.insert(0, str(HERE.parent / "erdos713_k2join"))
        from furedi import furedi
        adj, n, _ = furedi(int(q), int(t))
    else:
        raise SystemExit("unknown host")
    e = edge_count(adj, n)
    print(f"host {which}: n={n} e={e} coeff={e/n**1.5:.4f} mode={mode} seed={seed}", flush=True)
    deaths, cur = greedy(adj, n, mode=mode, seed=seed, max_steps=max_steps)
    if deaths is not None:
        e2 = edge_count(cur, n)
        print(f"RESULT n={n} e0={e} deleted={len(deaths)} e={e2} "
              f"coeff={e2/n**1.5:.4f} threshold_edge={(2**0.5/2)*n**1.5:.1f}",
              flush=True)
        out = HERE / f"hitset_{which}_{mode}_{seed}.json"
        out.write_text(json.dumps({"host": which, "n": n, "e": e,
                                   "deleted": len(deaths), "e2": e2,
                                   "deaths": deaths}), encoding="utf-8")
        print(f"saved {out}", flush=True)
