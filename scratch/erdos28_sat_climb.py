"""Climb the cap-7 interval threshold with warm-started Cadical.

Starts from the L=364 witness (found by the previous warm-start run) and
solves L=365,366,...; each model seeds the next phase.  Saves the latest
witness to witness_latest.txt so the climb can be resumed.  Stops at the
first UNSAT or at LMAX.

Usage: python erdos28_sat_climb.py [LMAX] [start]
"""
import sys
import time

from pysat.solvers import Cadical195

from erdos28_sat import build

S364 = [0, 1, 2, 3, 4, 5, 6, 9, 10, 12, 20, 21, 25, 36, 43, 50, 52, 63,
        72, 80, 87, 94, 100, 108, 122, 135, 148, 161, 174, 187, 200, 204,
        217, 230, 243, 256, 269, 282, 295, 311, 324, 337, 353, 364]


def save(S):
    with open("witness_latest.txt", "w") as f:
        f.write(" ".join(map(str, sorted(S))) + "\n")


def main(LMAX=1320, start=365, seed=None):
    prev = set(seed if seed is not None else S364)
    for L in range(start, LMAX + 1):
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
            save(prev)
            if L % 10 == 0 or L < start + 20:
                print(f"L={L}: SAT size={len(prev)} ({dt:.1f}s) last={sorted(prev)[-3:]}", flush=True)
        else:
            print(f"L={L}: UNSAT ({dt:.1f}s) -- THRESHOLD CANDIDATE", flush=True)
            s.delete()
            return L
        s.delete()
    print(f"reached LMAX={LMAX} with SAT", flush=True)
    return None


if __name__ == "__main__":
    LMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 1320
    start = int(sys.argv[2]) if len(sys.argv) > 2 else 365
    print(f"climb LMAX={LMAX} start={start}", flush=True)
    main(LMAX, start)
