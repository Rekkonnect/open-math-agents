"""Remaining exact diagnostics:
1. Residue-class tradeoff for the Bhalla packet.
2. Singer difference-set blocks: spike and cross-correlation.
3. Ding-Sun-Zhao finite bases at m=40,41: coverage, max r, cross-correlation.
"""
import sys, math
sys.path.insert(0, "scratch/erdos28_build")
import numpy as np
from bhalla_block import bhalla_block, is_prime


def packet(p, k):
    A, _ = bhalla_block(p)
    m = 2 * p * p
    Q = np.array(sorted({a + j * m for j in range(k) for a in A}), dtype=np.int64)
    return Q, m


def residue_tradeoff(p, k):
    Q, m = packet(p, k)
    print(f"packet p={p} k={k} |Q|={len(Q)} length={k*m}")
    for q in [p, 2 * p, 4 * p, 8 * p, 16 * p]:
        counts = np.bincount(Q % q, minlength=q)
        occupied = int(np.count_nonzero(counts))
        print(f"  q={q:5d} occupied={occupied:5d}/{q} maxclass={int(counts.max()):4d} "
              f"avg={len(Q)/q:.2f} keep_fraction={counts.max()/len(Q):.4f}")


def find_difference_set(v, k):
    """Backtracking for a (v,k,1) difference set, normalized 0 in D."""
    D = [0]
    used = set()

    def rec(start, D, used):
        if len(D) == k:
            return list(D)
        for x in range(start, v):
            if x in D:
                continue
            new = set()
            ok = True
            for y in D:
                d1 = (x - y) % v
                d2 = (y - x) % v
                if d1 in used or d2 in used:
                    ok = False
                    break
                new.add(d1); new.add(d2)
            if not ok:
                continue
            if new & used:
                continue
            for d in new:
                used.add(d)
            D.append(x)
            r = rec(x + 1, D, used)
            if r is not None:
                return r
            D.pop()
            for d in new:
                used.remove(d)
        return None
    return rec(1, D, used)


def singer_block(v, k):
    D = find_difference_set(v, k)
    if D is None:
        return None
    D = sorted(D)
    # r_{D+D}
    rd = np.zeros(v, dtype=np.int64)
    for a in D:
        for b in D:
            rd[(a + b) % v] += 1
    A = sorted(set(D) | {(-d) % v for d in D})
    ra = np.zeros(v, dtype=np.int64)
    for a in A:
        for b in A:
            ra[(a + b) % v] += 1
    return D, rd, A, ra


def ding_sun_zhao(m, q=20):
    A = set(range(q)) | {(q * j) % m for j in range(q)}
    A = sorted(A)
    r = np.zeros(m, dtype=np.int64)
    for a in A:
        for b in A:
            r[(a + b) % m] += 1
    return A, r


if __name__ == "__main__":
    print("=== residue tradeoff")
    residue_tradeoff(101, 4)

    print("\n=== Singer difference sets")
    blocks = {}
    for v, k in [(7, 3), (13, 4), (21, 5), (31, 6)]:
        res = singer_block(v, k)
        if res is None:
            print(f"v={v} k={k}: no difference set found")
            continue
        D, rd, A, ra = res
        print(f"v={v} k={k} D={D} max r_D+D={rd.max()} at {np.argmax(rd)} "
              f"uniform_else={sorted(set(rd.tolist()))} |A|={len(A)} max r_A={ra.max()} "
              f"coverage={np.count_nonzero(ra)}/{v}")
        blocks[v] = A

    print("\n=== Singer cross-correlations")
    for v in blocks:
        for w in blocks:
            if v >= w:
                continue
            A, B = blocks[v], blocks[w]
            # cross-correlation on integers (not mod)
            mx = 0
            for a in A:
                for b in B:
                    pass
            # use a dict for exact integer sums
            from collections import Counter
            c = Counter()
            for a in A:
                for b in B:
                    c[a + b] += 1
            mx = max(c.values())
            print(f"v={v} w={w} |A|={len(A)} |B|={len(B)} max_cross={mx}")

    print("\n=== Ding-Sun-Zhao bases m=40,41,43")
    bases = {}
    for m in [40, 41, 43]:
        A, r = ding_sun_zhao(m)
        print(f"m={m} |A|={len(A)} maxr={r.max()} coverage={np.count_nonzero(r)}/{m}")
        bases[m] = A
    from collections import Counter
    for m in bases:
        for n in bases:
            if m >= n:
                continue
            c = Counter()
            for a in bases[m]:
                for b in bases[n]:
                    c[a + b] += 1
            print(f"m={m} n={n} max_cross={max(c.values())}")
