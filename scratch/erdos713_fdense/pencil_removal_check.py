"""Checker (Erdos713 FDENSITY): numerical sanity check of the pencil-removal
step in the dense-coefficient theorem.

The proof removes, repeatedly, all lines through a point p with
r_p >= delta * N (delta = 1/log N).  Each removed pencil has at most v + r_p
incidences; after O(log N) removals the incidence loss is O(v log N)=o(v^{3/2}),
and the incidence lower bound keeps N = Omega(v).  The process must therefore
stop with max r_p < delta N = o(N).

This script runs the removal on dense examples and reports the trajectory.
"""
import itertools, math, sys
sys.path.insert(0, r"scratch\erdos713_check")
from classify_designs import pg2, ag2
from classify_nets import net


def data(v, lines):
    lines = [L for L in lines if len(L) >= 3]
    r = [0] * v
    for L in lines:
        for x in L:
            r[x] += 1
    e = sum(len(L) for L in lines)
    I = 0
    sets = [set(L) for L in lines]
    for i in range(len(lines)):
        for j in range(i + 1, len(lines)):
            if sets[i] & sets[j]:
                I += 1
    return lines, r, e, I


def remove_pencils(name, v, lines, delta_mode="log"):
    lines, r, e, I = data(v, lines)
    N = len(lines)
    if N == 0:
        return
    print(f"{name}: v={v} N={N} e={e} I={I} maxr={max(r)}", flush=True)
    step = 0
    while N >= 2:
        delta = 1.0 / math.log(max(N, 3)) if delta_mode == "log" else 0.1
        thresh = delta * N
        p = max(range(v), key=lambda x: r[x])
        if r[p] < thresh:
            print(f"  stop at step {step}: N={N} e={e} I={I} maxr={max(r)} "
                  f"thresh={thresh:.2f} delta={delta:.4f}", flush=True)
            return
        removed = [L for L in lines if p in L]
        lines = [L for L in lines if p not in L]
        e -= sum(len(L) for L in removed)
        N = len(lines)
        r = [0] * v
        for L in lines:
            for x in L:
                r[x] += 1
        I = 0
        sets = [set(L) for L in lines]
        for i in range(len(lines)):
            for j in range(i + 1, len(lines)):
                if sets[i] & sets[j]:
                    I += 1
        step += 1
        print(f"  step {step}: removed {len(removed)} lines through p={p}; "
              f"N={N} e={e} I={I} maxr={max(r) if r else 0}", flush=True)
    print(f"  ended with N={N}", flush=True)


def main():
    for q in (5, 7):
        pts, lines = pg2(q)
        remove_pencils(f"PG(2,{q})", len(pts), lines)
    for q in (5, 7):
        pts, lines = ag2(q)
        remove_pencils(f"AG(2,{q})", len(pts), lines)
    for r in (3, 6, 11):
        pts, lines = net(11, list(range(r)), vertical=False)
        remove_pencils(f"net q=11 r={r}", len(pts), lines)


if __name__ == "__main__":
    main()
