"""Warm-started SAT search for cap-7 interval covers.

Solves L=330, then for each next L reuses the previous model as the initial
phase for the x variables.  This is a SAT hunt; an UNSAT answer is reported
but should be re-checked with a proof run.
"""
import sys
import time

from pysat.solvers import Cadical195

sys.path.insert(0, ".")
from erdos28_sat import build


def main(L0=330, LMAX=420):
    prev = None
    for L in range(L0, LMAX + 1):
        t = time.time()
        pool, x, pairs, clauses, top = build(L)
        s = Cadical195(bootstrap_with=clauses)
        if prev is not None:
            phases = [x[a] if a in prev else -x[a] for a in range(L + 1)]
            try:
                s.set_phases(phases)
            except Exception:
                pass
        r = s.solve()
        dt = time.time() - t
        if r:
            m = s.get_model()
            S = {a for a in range(L + 1) if m[x[a] - 1] > 0}
            prev = S
            print(f"L={L}: SAT size={len(S)} ({dt:.1f}s) last={sorted(S)[-3:]}", flush=True)
        else:
            print(f"L={L}: UNSAT ({dt:.1f}s) -- candidate threshold", flush=True)
            s.delete()
            return
        s.delete()


if __name__ == "__main__":
    L0 = int(sys.argv[1]) if len(sys.argv) > 1 else 330
    LMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 420
    main(L0, LMAX)
