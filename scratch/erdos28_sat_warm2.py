"""Warm-started SAT search from the L=347 cap-7 witness.

The L=347 witness covers [0,347].  For L=348,349,... build the CNF, set the
x phases to the previous witness, and solve.  This is a SAT hunt; an UNSAT
answer should be re-checked with a proof run.
"""
import sys
import time

from pysat.solvers import Cadical195

from erdos28_sat import build

S347 = [0, 1, 2, 3, 4, 5, 6, 9, 10, 12, 20, 21, 25, 36, 43, 50, 52, 63, 72,
        80, 87, 94, 100, 108, 122, 135, 148, 161, 174, 187, 200, 204, 217,
        230, 243, 256, 269, 282, 298, 311, 324, 340, 346, 347]


def main(LMAX=420):
    prev = set(S347)
    for L in range(348, LMAX + 1):
        t = time.time()
        pool, x, pairs, clauses, top = build(L)
        s = Cadical195(bootstrap_with=clauses)
        phases = [x[a] if a in prev else -x[a] for a in range(L + 1)]
        try:
            s.set_phases(phases)
        except Exception as e:
            print("set_phases failed", e, flush=True)
        r = s.solve()
        dt = time.time() - t
        if r:
            m = s.get_model()
            prev = {a for a in range(L + 1) if m[x[a] - 1] > 0}
            print(f"L={L}: SAT size={len(prev)} ({dt:.1f}s) last={sorted(prev)[-3:]}", flush=True)
            print(f"  S={sorted(prev)}", flush=True)
        else:
            print(f"L={L}: UNSAT ({dt:.1f}s) -- candidate threshold", flush=True)
            s.delete()
            return
        s.delete()


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 420)
