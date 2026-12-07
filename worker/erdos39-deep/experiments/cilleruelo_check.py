"""
Cilleruelo discrete-log construction: small finite truncations.

This checks the Sidon property of the *base* sequence A_{q,c} (before any
deletion) for c below and above the threshold (3-sqrt(5))/2 ~ 0.381966.
The asymptotic exponent c = sqrt(2)-1 ~ 0.414214 is only reached after the
deletion step and at much larger block indices; the small truncations here
are a consistency check, not a measurement of the exponent.
"""
from math import log, sqrt

def is_prime(n):
    if n < 2: return False
    if n % 2 == 0: return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0: return False
        d += 2
    return True

def primes_in(lo, hi):
    lo = max(2, int(lo) + 1 if int(lo) < lo else int(lo))
    return [p for p in range(lo, int(hi) + 1) if is_prime(p)]

def factor(n):
    f = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1: f[n] = f.get(n, 0) + 1
    return f

def primitive_root(p):
    if p == 2: return 1
    phi = p - 1
    fac = factor(phi).keys()
    for g in range(2, p):
        if all(pow(g, phi // q, p) != 1 for q in fac):
            return g
    raise RuntimeError

def dlog(p, g, q):
    x = 0
    y = 1
    while y != p % q:
        y = (y * g) % q
        x += 1
        if x > q + 2:
            raise RuntimeError("no dlog")
    return x

def cilleruelo(K, c):
    qs = []
    for j in range(1, K + 1):
        lo = 1 << max(1, 2*j - 1)
        hi = 1 << (2*j + 1)
        ps = primes_in(lo, hi)
        qs.append(ps[0])
    weights = [1]
    for j in range(K - 1):
        weights.append(weights[-1] * 4 * qs[j])
    A = []
    blocks = {}
    for k in range(1, K + 1):
        lo = 1 << max(1, int(c * (k - 1) ** 2) - 3)
        hi = 1 << max(1, int(c * k * k) - 3)
        ps = primes_in(lo, hi)
        vals = []
        for p in ps:
            ok = True
            digits = []
            for j in range(1, k + 1):
                q = qs[j - 1]
                if p % q == 0:
                    ok = False
                    break
                x = dlog(p, primitive_root(q), q)
                digits.append(q + 1 + x)
            if not ok:
                continue
            a = sum(d * w for d, w in zip(digits, weights))
            vals.append(a)
            A.append(a)
        blocks[k] = len(vals)
    return qs, sorted(A), blocks

def is_sidon(A):
    A = sorted(set(A))
    sums = {}
    for i, a in enumerate(A):
        for b in A[i:]:
            s = a + b
            if s in sums:
                return False, (sums[s], (a, b))
            sums[s] = (a, b)
    return True, None

print("Cilleruelo base construction A_{q,c}, K=5")
print("threshold (3-sqrt5)/2 =", (3 - sqrt(5)) / 2)
for c in (0.30, 0.35, 0.381966, 0.414214, 0.45, 0.49):
    qs, A, blocks = cilleruelo(5, c)
    ok, wit = is_sidon(A)
    print(f"c={c:.6f}: |A|={len(A):3d}, blocks={blocks}, Sidon={ok}")
    if not ok:
        print("   first collision:", wit)
