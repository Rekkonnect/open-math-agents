"""Check the near-pencil linear space: the only F-hexagon pattern is the
all-on-one-line star, which needs 12 line copies, so the 4-fold near-pencil
is F-free.  This is the extremal high-W linear example for Lemma B^2:
W = Theta(m^2), e = O(m).
"""

import sys

sys.path.insert(0, r"scratch\erdos713_check")
from classify_linearspaces import near_pencil
from classify_designs import Incidence, find_hexagon


def report(v):
    pts, lines = near_pencil(v)
    inc = Incidence(pts, lines)
    res = find_hexagon(inc, limit=1)
    print(f"near-pencil v={v}: star hexagon found: {bool(res)}")
    if res:
        Ts, Ls = res[0]
        cnt = {}
        for L in Ls:
            cnt[L] = cnt.get(L, 0) + 1
        print("  line multiplicities:", sorted(cnt.values()))
    res2 = find_hexagon(inc, limit=1, max_per_line=2)
    print(f"  hexagon with at most 2 triples per line (t=4): {'FOUND' if res2 else 'NONE'}")
    # W for the 4-fold near-pencil
    t = 4
    b = len(lines)
    e = sum(len(L) for L in lines)
    n = v + t * b
    W = t * (v - 1) * (v - 2) // 2  # collinear pairs on the big line, c=t
    print(f"  4-fold: n={n} e={t*e} e/n={(t*e)/n:.3f} W={W} W/n^2={W/n**2:.4f}")


if __name__ == "__main__":
    for v in (11, 15, 25, 51, 101):
        report(v)
