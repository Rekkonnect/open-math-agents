"""Cross-solver UNSAT confirmation for the finite exceptions."""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from c4lib import *
from overlap_probe import k10_k24_2sum, k9m_k24_2sum, k11_k24_2sum


def check(name, g):
    adj, n = g
    s = stats(adj, n)
    print(f"{name}: n={n} e={s['e']} coeff={s['coeff']:.4f} W={s['W']}", flush=True)
    for solver in ["cadical195", "glucose3", "minisat22"]:
        m = has_F_sat(adj, n, solver=solver)
        print(f"   {solver}: {'NO' if m is None else 'YES verified=' + str(verify_F_mapping(adj, n, m))}", flush=True)


if __name__ == "__main__":
    check("K10,10+K24 2sum", k10_k24_2sum())
    check("K9,12+K24 2sum", k9m_k24_2sum(12))
