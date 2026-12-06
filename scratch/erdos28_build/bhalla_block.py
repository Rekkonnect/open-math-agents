"""Exact finite verification of the Bhalla/Chen/Liang-Zhang-Zuo modular block.

Block A(p) subset [0, 2p^2):
  B = Q_a u Q_b u Q_c in F_p^2, Q_k = {(u, k u^2)},
  A1 = {u + 2 p v : (u,v) in B},
  A = A1 u (A1 + p).
Claims (Bhalla, "On an upper-density variant of an Erdos problem"):
  r_A(n) <= 72 for all n,
  for every residue r mod 2p^2, at least one of r, r+2p^2 is in A+A,
  every interval of length < 2p meets A in at most 18 points.
"""

from collections import defaultdict


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    i = 3
    while i * i <= n:
        if n % i == 0:
            return False
        i += 2
    return True


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def choose_m(p):
    for m in range(2, p):
        if legendre(m, p) != -1:
            continue
        if (m + 1) % p == 0 or (3 * m + 1) % p == 0 or (m + 3) % p == 0:
            continue
        return m
    raise ValueError("no admissible nonresidue")


def bhalla_block(p, m=None):
    if m is None:
        m = choose_m(p)
    a, b, c = m + 1, m * (m + 1), 2 * m
    B = set()
    for k in (a, b, c):
        for u in range(p):
            B.add((u, (k * u * u) % p))
    A1 = {u + 2 * p * v for (u, v) in B}
    A = A1 | {x + p for x in A1}
    return A, dict(p=p, m=m, a=a % p, b=b % p, c=c % p, A1=A1)


def reps(A, limit=None):
    """Ordered representation counts r_A(n) for n in [0, 2*max(A)] (or limit)."""
    mx = max(A)
    hi = 2 * mx if limit is None else min(limit, 2 * mx)
    r = [0] * (hi + 1)
    Al = sorted(A)
    for x in Al:
        for y in Al:
            s = x + y
            if s <= hi:
                r[s] += 1
    return r


def verify_block(p, verbose=True):
    A, meta = bhalla_block(p)
    m = 2 * p * p
    assert all(0 <= x < m for x in A)
    r = reps(A)
    maxr = max(r)
    # one-step residue coverage
    hit = [0] * m
    for n, c in enumerate(r):
        if c > 0 and n < m:
            hit[n] = 1
        elif c > 0 and n < 2 * m:
            hit[n - m] = 1
    uncovered = [i for i in range(m) if not hit[i]]
    # short interval sparsity: every interval of length < 2p meets A in <=18
    Al = sorted(A)
    worst = 0
    for start in range(0, m):
        cnt = 0
        for x in Al:
            if start <= x < start + 2 * p - 1:
                cnt += 1
        if cnt > worst:
            worst = cnt
    if verbose:
        print(f"p={p} m={meta['m']} |A|={len(A)} maxr={maxr} "
              f"uncovered_residues={len(uncovered)} worst_short_interval={worst}")
    return dict(p=p, A=A, meta=meta, maxr=maxr, uncovered=uncovered, worst=worst, r=r)


if __name__ == "__main__":
    for p in [13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71]:
        if is_prime(p):
            verify_block(p)
