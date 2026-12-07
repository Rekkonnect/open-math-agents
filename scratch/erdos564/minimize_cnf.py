"""Deletion-based minimization of an UNSAT CNF."""
import sys
from pysat.formula import CNF
from pysat.solvers import Glucose3

path = sys.argv[1]
outpath = sys.argv[2]
cnf = CNF(from_file=path)
core = list(cnf.clauses)
print("start", len(core), flush=True)
for cl in list(core):
    test = [c for c in core if c != cl]
    with Glucose3(bootstrap_with=test) as s:
        if not s.solve():
            core = test
print("final", len(core), "saved to", outpath)
out = CNF()
for cl in core:
    out.append(cl)
out.to_file(outpath)
