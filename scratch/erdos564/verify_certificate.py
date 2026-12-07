"""Audit a CEGIS lazy-UNSAT certificate.

The CNF must be:
  * 42 tautologies [v, -v], one per ordered pair variable;
  * then one clause per line of the sets file, where the line is `b v1 ... vk`
    and the clause is exactly the negation of "this k-set is monochromatic of
    colour b" in the LCA colouring.

If the audited CNF is UNSAT, no G on d levels avoids all the listed
monochromatic k-sets, hence no G has no monochromatic k-set at all.
"""
import sys
from pysat.formula import CNF
from pysat.solvers import Glucose3, Minisat22, Glucose4
from cegis_lca import blocking_clause


def load_sets(path):
    out = []
    with open(path, encoding="utf-8") as f:
        for line in f:
            parts = line.split()
            if not parts:
                continue
            out.append((int(parts[0]), [int(x) for x in parts[1:]]))
    return out


def main(cnf_path, sets_path, d, k):
    cnf = CNF(from_file=cnf_path)
    sets = load_sets(sets_path)
    nvars = d * (d - 1)
    assert len(cnf.clauses) == nvars + len(sets), (len(cnf.clauses), nvars, len(sets))
    for v in range(1, nvars + 1):
        assert set(cnf.clauses[v - 1]) == {v, -v}, (v, cnf.clauses[v - 1])
    for i, (b, S) in enumerate(sets):
        # The inner SAT asks for "at least k"; the CEGIS clause and the
        # certificate use the first k elements of the sorted witness.
        S = sorted(S)[:k]
        assert len(S) == k, (i, len(S))
        assert len(set(S)) == k, (i, S)
        assert all(0 <= x < (1 << d) for x in S), (i, S)
        expected = set(blocking_clause(d, None, S, k, b))
        actual = set(cnf.clauses[nvars + i])
        assert expected == actual, (i, b, S, expected, actual)
    print(f"audited {len(sets)} clauses for {nvars} variables; all have the expected form")
    for Solver in (Glucose3, Minisat22, Glucose4):
        with Solver(bootstrap_with=cnf.clauses) as s:
            sat = s.solve()
            print(f"{Solver.__name__}: {'SAT' if sat else 'UNSAT'}")


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]))
