"""Checker (Erdos713 FDENSITY): search for F-free partial linear spaces with
high t-fold coefficient, by taking subsets of the lines of known dense spaces.

The dense-coefficient theorem says: for fixed t>=2 and c>0, every partial
linear space of lines of size >=3 with E/n^{3/2} >= c contains F, for v large.
This script tests the finite boundary: exhaustive subsets for small planes,
random/greedy subsets for larger ones.
"""
import itertools, random, sys, time
sys.path.insert(0, r"scratch\erdos713_check")
from classify_designs import pg2, ag2, doily_gq22, Incidence, find_hexagon, line_multiplicity_ok
from classify_nets import net


def coeff(v, lines, t=4):
    bL = len(lines)
    eL = sum(len(L) for L in lines)
    n = v + t * bL
    return t * eL / n ** 1.5 if n else 0.0


def has_F(v, lines, t=4):
    long = [L for L in lines if len(L) >= 3]
    if len(long) < 6:
        return False
    inc = Incidence(list(range(v)), long)
    res = find_hexagon(inc, limit=1, max_per_line=t // 2)
    if not res:
        return False
    Ts, Ls = res[0]
    ok, _ = line_multiplicity_ok(Ts, Ls, t)
    return ok


def exhaustive(name, v, all_lines, t=4, limit_subsets=None):
    b = len(all_lines)
    best_free = (-1.0, None, None)   # coeff, subset, (bL,eL)
    best_any = (-1.0, None, None)
    cnt = 0
    st = time.time()
    for mask in range(1 << b):
        if limit_subsets is not None and cnt >= limit_subsets:
            break
        cnt += 1
        sub = [all_lines[i] for i in range(b) if (mask >> i) & 1]
        c = coeff(v, sub, t)
        if c > best_any[0]:
            best_any = (c, mask, (len(sub), sum(len(L) for L in sub)))
        if c <= best_free[0]:
            continue
        if not has_F(v, sub, t):
            best_free = (c, mask, (len(sub), sum(len(L) for L in sub)))
    dt = time.time() - st
    print(f"{name}: b={b} subsets={cnt} time={dt:.2f}s", flush=True)
    print(f"  best coefficient overall: {best_any[0]:.5f} "
          f"(bL,eL)={best_any[2]}", flush=True)
    print(f"  best F-free coefficient: {best_free[0]:.5f} "
          f"(bL,eL)={best_free[2]}", flush=True)
    if best_free[1] is not None:
        sub = [all_lines[i] for i in range(b) if (best_free[1] >> i) & 1]
        print(f"  F-free lines: {[tuple(sorted(L)) for L in sub]}", flush=True)
    return best_free, best_any


def random_search(name, v, all_lines, t=4, trials=300, seed=1):
    rng = random.Random(seed)
    best_free = (-1.0, None)
    for _ in range(trials):
        p = rng.choice([0.2, 0.35, 0.5, 0.65, 0.8, 0.9])
        sub = [L for L in all_lines if rng.random() < p]
        c = coeff(v, sub, t)
        if c <= best_free[0]:
            continue
        if not has_F(v, sub, t):
            best_free = (c, sub)
    print(f"{name}: trials={trials} best F-free coeff={best_free[0]:.5f} "
          f"bL={len(best_free[1]) if best_free[1] else 0} "
          f"eL={sum(len(L) for L in best_free[1]) if best_free[1] else 0}", flush=True)
    return best_free


def main():
    print("=== exhaustive subsets: PG(2,3), AG(2,3) ===")
    pts, lines = pg2(3)
    exhaustive("PG(2,3)", len(pts), lines)
    pts, lines = ag2(3)
    exhaustive("AG(2,3)", len(pts), lines)
    print("\n=== exhaustive: GQ(2,2) (15 lines of size 3) ===")
    pts, lines = doily_gq22()
    exhaustive("GQ(2,2)", len(pts), lines)
    print("\n=== random subsets: PG(2,5), AG(2,5), nets q=11 ===")
    pts, lines = pg2(5)
    random_search("PG(2,5)", len(pts), lines, trials=200)
    pts, lines = ag2(5)
    random_search("AG(2,5)", len(pts), lines, trials=200)
    pts, lines = net(11, [0, 1, 2], vertical=False)
    random_search("net q=11 r=3", len(pts), lines, trials=100)
    pts, lines = net(11, [0, 1, 2, 3], vertical=False)
    random_search("net q=11 r=4", len(pts), lines, trials=100)


if __name__ == "__main__":
    main()
