"""Probe A2: sanity checks for the constant-codegree classification.

1. Exhaustive graphs on n<=7: constant codegree 3 only K5.
2. The symplectic PG(3,2) complement graph is constant codegree 4.
3. General constant-codegree-lambda trace condition: s^2 = k-lambda, s | lambda.

Run: python scratch/erdos713_hwext/probe_A2.py
"""
import sys, itertools, time
sys.path.insert(0, r"scratch/erdos713_hwext")
from hwlib import stats, fmt_stats


def codegrees(adj, n):
    out = []
    for u, v in itertools.combinations(range(n), 2):
        out.append((adj[u] & adj[v]).bit_count())
    return out


def exhaustive_constant3(n):
    pairs = list(itertools.combinations(range(n), 2))
    bad = []
    count = 0
    for mask in range(1 << len(pairs)):
        adj = [0] * n
        m = mask
        i = 0
        while m:
            if m & 1:
                u, v = pairs[i]
                adj[u] |= 1 << v
                adj[v] |= 1 << u
            m >>= 1
            i += 1
        cs = codegrees(adj, n)
        count += 1
        if all(c == 3 for c in cs):
            bad.append(mask)
    print(f"n={n}: {count} graphs, constant-codegree-3 graphs: {len(bad)}")
    for mask in bad[:5]:
        adj = [0] * n
        m = mask
        i = 0
        while m:
            if m & 1:
                u, v = pairs[i]
                adj[u] |= 1 << v
                adj[v] |= 1 << u
            m >>= 1
            i += 1
        print("  edges:", [(u, v) for u, v in pairs if (adj[u] >> v) & 1])
    return bad


def symplectic_pg32():
    # points = nonzero vectors in F_2^4; x~y iff B(x,y)=1,
    # B(x,y)=x1y2+x2y1+x3y4+x4y3 (alternating, nondegenerate).
    pts = [v for v in itertools.product(range(2), repeat=4) if any(v)]
    idx = {v: i for i, v in enumerate(pts)}
    n = len(pts)
    adj = [0] * n
    for v in pts:
        for w in pts:
            if v == w:
                continue
            B = (v[0]*w[1] + v[1]*w[0] + v[2]*w[3] + v[3]*w[2]) % 2
            if B:
                adj[idx[v]] |= 1 << idx[w]
    return adj, n


def main():
    for n in range(3, 8):
        t0 = time.time()
        exhaustive_constant3(n)
        print(f"  time {time.time()-t0:.1f}s")
    adj, n = symplectic_pg32()
    cs = codegrees(adj, n)
    print("\nsymplectic PG(3,2) graph: n", n,
          "codegree set", sorted(set(cs)), "e", sum(a.bit_count() for a in adj)//2)
    s = stats(adj, n)
    print("  stats:", fmt_stats(s))

    print("\nconstant codegree lambda: k(k-1)=lambda(m-1), trace needs s^2=k-lambda, s|lambda")
    for lam in range(1, 21):
        sols = []
        for k in range(2, 500):
            num = k * (k - 1)
            if num % lam:
                continue
            m = 1 + num // lam
            s2 = k - lam
            if s2 < 0:
                continue
            s = int(round(s2 ** 0.5))
            if s * s != s2 or s == 0:
                continue
            if lam % s != 0:
                continue
            sols.append((m, k, s))
        if sols:
            print(f"  lambda={lam}: {sols[:8]}")


if __name__ == "__main__":
    main()
