"""Emit DIMACS CNF + DRAT proof for the finite cap-g interval-cover problem,
then verify the proof with drat-trim.

For odd g = 2m+1 the cap on ordered representations is exactly "at most m
off-diagonal unordered pairs per sum" (the diagonal adds at most 1), so the
encoding is the same as erdos28_sat.py with bound m.

Usage:
  python erdos28_sat_proof.py L g [timeout] [--check]
"""
import os
import subprocess
import sys
import threading
import time

from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Cadical195


def build(L, g):
    assert g % 2 == 1
    max_off = (g - 1) // 2
    pool = IDPool()
    x = {a: pool.id(("x", a)) for a in range(L + 1)}
    pairs = {}
    for a in range(L + 1):
        for b in range(a + 1, L + 1):
            if a + b > L:
                break
            var = pool.id(("y", a, b))
            pairs.setdefault(a + b, []).append((a, b, var))
    clauses = [[x[0]]]
    for n, lst in pairs.items():
        for a, b, var in lst:
            clauses.append([-var, x[a]])
            clauses.append([-var, x[b]])
            clauses.append([-x[a], -x[b], var])
    top = pool.top
    for n, lst in pairs.items():
        lits = [var for _, _, var in lst]
        if len(lits) <= max_off:
            continue
        cnf = CardEnc.atmost(lits=lits, bound=max_off, top_id=top, encoding=EncType.seqcounter)
        clauses.extend(cnf.clauses)
        top = max(top, cnf.nv)
    for n in range(L + 1):
        clause = []
        if n % 2 == 0:
            clause.append(x[n // 2])
        for a, b, var in pairs.get(n, []):
            clause.append(var)
        clauses.append(clause)
    return x, clauses, top


def write_cnf(path, clauses, top):
    with open(path, "w") as f:
        f.write(f"p cnf {top} {len(clauses)}\n")
        for c in clauses:
            f.write(" ".join(map(str, c)) + " 0\n")


def main():
    L = int(sys.argv[1])
    g = int(sys.argv[2])
    timeout = int(sys.argv[3]) if len(sys.argv) > 3 else 1200
    check = "--check" in sys.argv
    t0 = time.time()
    x, clauses, top = build(L, g)
    base = f"erdos28_L{L}_g{g}"
    write_cnf(base + ".cnf", clauses, top)
    print(f"CNF {base}.cnf: vars={top} clauses={len(clauses)} build={time.time()-t0:.1f}s", flush=True)

    s = Cadical195(bootstrap_with=clauses, with_proof=True)
    timer = threading.Timer(max(1, timeout), s.interrupt)
    timer.daemon = True
    timer.start()
    try:
        ok = s.solve_limited(expect_interrupt=True)
    finally:
        timer.cancel()
    dt = time.time() - t0
    print(f"solve: {'SAT' if ok else ('UNSAT' if ok is False else 'TIMEOUT')} ({dt:.1f}s)", flush=True)
    if ok is False:
        proof = s.get_proof()
        with open(base + ".drat", "w") as f:
            for line in proof:
                f.write(str(line).strip() + "\n")
        print(f"proof lines={len(proof)} size={os.path.getsize(base + '.drat')} bytes", flush=True)
        if check:
            exe = os.path.join(os.getcwd(), "drat-trim.exe")
            r = subprocess.run([exe, base + ".cnf", base + ".drat"],
                               capture_output=True, text=True)
            print(r.stdout[-2000:], flush=True)
            print(r.stderr[-500:], flush=True)
    elif ok:
        model = s.get_model()
        S = [a for a in range(L + 1) if model[x[a] - 1] > 0]
        print("witness size", len(S), S, flush=True)
    s.delete()


if __name__ == "__main__":
    main()
