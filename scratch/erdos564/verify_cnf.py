"""Verify a DIMACS CNF with independent PySAT solvers."""
import sys
from pysat.formula import CNF
import pysat.solvers as S

path = sys.argv[1]
cnf = CNF(from_file=path)
print(f"{path}: {cnf.nv} vars, {len(cnf.clauses)} clauses")
names = ["Cadical195", "Kissat404", "Minisat22", "Glucose3", "Glucose4", "MapleChrono"]
for name in names:
    Solver = getattr(S, name, None)
    if Solver is None:
        continue
    try:
        with Solver(bootstrap_with=cnf.clauses) as s:
            sat = s.solve()
            print(f"{name}: {'SAT' if sat else 'UNSAT'}")
    except Exception as e:
        print(f"{name}: error {e}")
