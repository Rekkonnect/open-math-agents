"""CEGAR minimum edge-transversal for the deletion patterns.

For a fixed budget k: clauses (one per found deletion copy) express that at
least one edge of the copy is deleted; a cardinality constraint allows at most
k deletions.  Solve, check the resulting graph for a deletion, add a clause for
the copy found, and repeat.  UNSAT at budget k proves that no set of <=k edges
hits all copies *that appear in the clause set*; since the clause set is a
subset of all copies, this is a valid lower bound on the full transversal.

If a valid hitting set is found, the graph is deletion-free and the script
prints it as a certificate (edge list).
"""

import sys, time, json, argparse
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from jexlib import *
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver


def edge_index(adj, n):
    es = edges_of(adj, n)
    return es, {e: i + 1 for i, e in enumerate(es)}  # orientation u<v


def solve_budget(adj, n, k, max_rounds=100000, time_limit=None, verbose=True):
    es, idx = edge_index(adj, n)
    clauses = []
    t0 = time.time()
    seen = set()
    for rnd in range(max_rounds):
        if time_limit and time.time() - t0 > time_limit:
            return "timeout", None, clauses
        card = CardEnc.atmost(list(idx.values()), bound=k, top_id=len(es),
                              encoding=EncType.seqcounter)
        with Solver(name="cadical195", bootstrap_with=clauses + card.clauses) as s:
            ok = s.solve()
            model = s.get_model() if ok else None
        if not ok:
            if verbose:
                print(f"  UNSAT at k={k} after {rnd} rounds, {len(clauses)} clauses "
                      f"({time.time()-t0:.1f}s)", flush=True)
            return "unsat", None, clauses
        # deleted set
        deaths = [es[i - 1] for i in range(1, len(es) + 1) if model[i - 1] > 0]
        if len(deaths) > k:
            print("  BUG: model exceeds budget", len(deaths), k, flush=True)
            return "bug", None, clauses
        cur = list(adj)
        for u, v in deaths:
            cur[u] &= ~(1 << v)
            cur[v] &= ~(1 << u)
        res = find_deletion(cur, n)
        if res is None:
            if verbose:
                print(f"  VALID hitting set k={len(deaths)} after {rnd} rounds, "
                      f"{len(clauses)} clauses ({time.time()-t0:.1f}s)", flush=True)
            return "sat", deaths, clauses
        ci, pair, sol = res
        if ci == "unknown":
            return "unknown", None, clauses
        d, m, p = classes()[ci]
        med = mapped_edges(d, m, sol)
        cl = []
        for u, v in med:
            if u > v:
                u, v = v, u
            cl.append(idx[(u, v)])
        key = tuple(sorted(cl))
        if key in seen:
            # the clause is already there; should not happen
            print("  WARN duplicate clause", ci, flush=True)
        seen.add(key)
        clauses.append(cl)
        if verbose and rnd % 20 == 0:
            print(f"  round {rnd}: k={k}, clauses={len(clauses)}, last class={ci}, "
                  f"deaths={len(deaths)}", flush=True)
    return "max_rounds", None, clauses


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("host", default="pq9")
    ap.add_argument("k", type=int, default=17)
    ap.add_argument("--rounds", type=int, default=100000)
    ap.add_argument("--time", type=float, default=None)
    args = ap.parse_args()
    which = args.host
    if which == "pq9":
        adj, n = pq_graph(2)
    elif which == "pq27":
        adj, n = pq_graph(3)
    elif which.startswith("furedi"):
        _, t, q = which.split("-")
        sys.path.insert(0, str(HERE.parent / "erdos713_k2join"))
        from furedi import furedi
        adj, n, _ = furedi(int(q), int(t))
    else:
        raise SystemExit("unknown host")
    e = edge_count(adj, n)
    print(f"host {which}: n={n} e={e} coeff={e/n**1.5:.4f} budget k={args.k}", flush=True)
    status, deaths, clauses = solve_budget(adj, n, args.k, max_rounds=args.rounds,
                                           time_limit=args.time)
    print(f"status={status} clauses={len(clauses)}", flush=True)
    if status == "sat":
        e2 = e - len(deaths)
        print(f"RESULT n={n} e0={e} deleted={len(deaths)} e={e2} "
              f"coeff={e2/n**1.5:.4f}", flush=True)
        out = HERE / f"cegar_{which}_k{args.k}.json"
        out.write_text(json.dumps({"host": which, "n": n, "e": e, "k": args.k,
                                   "status": status, "deleted": len(deaths),
                                   "e2": e2, "deaths": deaths,
                                   "clauses": [sorted(c) for c in clauses]}),
                       encoding="utf-8")
        print(f"saved {out}", flush=True)
    else:
        out = HERE / f"cegar_{which}_k{args.k}.json"
        out.write_text(json.dumps({"host": which, "n": n, "e": e, "k": args.k,
                                   "status": status,
                                   "clauses": [sorted(c) for c in clauses]}),
                       encoding="utf-8")
        print(f"saved {out}", flush=True)


if __name__ == "__main__":
    main()
