"""
Erdos #39: computational survey of infinite-Sidon constructions.

Each experiment is self-contained and prints:
  - the construction,
  - the measured counting exponent (log count / log scale),
  - the Sidon check / obstruction.

No randomness is used except where stated.
"""
from math import log, sqrt, isqrt
from itertools import combinations
import random

# ---------------------------------------------------------------- utilities

def is_sidon(A):
    """Check the Sidon property for a finite set of ints (all pairwise sums)."""
    A = sorted(set(A))
    sums = {}
    for i, a in enumerate(A):
        for b in A[i:]:
            s = a + b
            if s in sums:
                return False, (sums[s], (a, b))
            sums[s] = (a, b)
    return True, None

def exponent(counts):
    """Least-squares slope of log(count) against log(scale)."""
    xs = [log(n) for n, c in counts if n > 1 and c > 0]
    ys = [log(c) for n, c in counts if n > 1 and c > 0]
    if len(xs) < 2:
        return float("nan")
    mx = sum(xs) / len(xs)
    my = sum(ys) / len(ys)
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    den = sum((x - mx) ** 2 for x in xs)
    return num / den

# ---------------------------------------------------------------- 1. greedy

def greedy_sidon(limit_count):
    A = [1]
    used_sums = {2}          # sums a+b for a,b in A (a<=b)
    m = 2
    while len(A) < limit_count:
        ok = True
        # adding m: new sums are m+m and m+a for a in A
        if 2 * m in used_sums:
            ok = False
        else:
            for a in A:
                if m + a in used_sums:
                    ok = False
                    break
        if ok:
            new_sums = {2 * m} | {m + a for a in A}
            used_sums |= new_sums
            A.append(m)
        m += 1
    return A

print("=== 1. greedy / Mian-Chowla ===")
G = greedy_sidon(400)
print("first 12:", G[:12])
print("greedy a_n at n=50,100,200,400:", G[49], G[99], G[199], G[399])
for n in (50, 100, 200, 400):
    print(f"  n={n:4d}: a_n={G[n-1]:12d}, log(a_n)/log(n)={log(G[n-1])/log(n):.4f}")
print("Sidon check:", is_sidon(G)[0])

# ---------------------------------------------------------------- 2. Singer

def is_prime(n):
    if n < 2: return False
    if n % 2 == 0: return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0: return False
        d += 2
    return True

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

def find_nonresidue(p):
    for r in range(2, p):
        if pow(r, (p - 1) // 2, p) == p - 1:
            return r
    raise RuntimeError

class Fp2:
    """F_p[t]/(t^2 - r), elements a + b t."""
    def __init__(self, p, r):
        self.p, self.r = p, r
    def mul(self, x, y):
        a, b = x; c, d = y
        return ((a*c + b*d*self.r) % self.p, (a*d + b*c) % self.p)
    def pow(self, x, e):
        res = (1, 0)
        base = x
        while e:
            if e & 1: res = self.mul(res, base)
            base = self.mul(base, base)
            e >>= 1
        return res

def singer_set(q):
    """Singer difference set of size q+1 in Z_{q^2-1} for prime q."""
    p = q
    r = find_nonresidue(p)
    F = Fp2(p, r)
    # find a generator of F_{p^2}^*
    order = p*p - 1
    fac = factor(order).keys()
    for a in range(p):
        for b in range(1, p):
            g = (a, b)
            if all(F.pow(g, order // ell) != (1, 0) for ell in fac):
                # exponents i with coefficient of t equal to 1
                S = []
                x = (1, 0)
                for i in range(order):
                    if x[1] == 1:
                        S.append(i if i > 0 else order)
                    x = F.mul(x, g)
                if len(S) >= q:
                    return sorted(S)
    raise RuntimeError("no generator found")

print("\n=== 2. Singer difference sets ===")
for q in (3, 5, 7, 11, 13):
    S = singer_set(q)
    ok, wit = is_sidon(S)
    print(f"q={q:2d}: |S|={len(S):2d}, max={max(S):3d}, Sidon={ok}")
    # prefix counts at dyadic scales
    pts = []
    for t in range(1, len(S) + 1):
        n = max(1, int((q*q - 1) * t / len(S)))
        c = sum(1 for x in S if x <= n)
        pts.append((n, c))
    print("   prefix exponent (crude):", round(exponent(pts), 3))

# ---------------------------------------------------------------- 3. Bose-Chowla / quadratic

def bose_quadratic(q):
    """Bose's quadratic Sidon set in [1, 2q^2] of size q."""
    return sorted({2*q*x + (x*x % q) for x in range(q)})

print("\n=== 3. Bose-Chowla quadratic set ===")
for q in (5, 7, 11, 13, 17):
    B = bose_quadratic(q)
    ok, wit = is_sidon(B)
    print(f"q={q:2d}: |B|={len(B):2d}, max={max(B):3d}, Sidon={ok}, ratio max/q^2={max(B)/q**2:.3f}")

# ---------------------------------------------------------------- 4. Cilleruelo discrete log

def primes_in(lo, hi):
    return [p for p in range(max(2, lo), hi + 1) if is_prime(p)]

def cilleruelo(K, c, verbose=False):
    """Build the Cilleruelo A_{q,c} for j=1..K (no deletion)."""
    qs = []
    for j in range(1, K + 1):
        lo = 1 << max(1, 2*j - 1)
        hi = 1 << (2*j + 1)
        ps = primes_in(lo, hi)
        if not ps:
            raise RuntimeError("no prime")
        qs.append(ps[0])
    bases = [4*q for q in qs]
    # positional weights: w_j = prod_{i<j} base_i
    w = [1]
    for b in bases[:-1]:
        w.append(w[-1] * b)
    A = []
    for k in range(1, K + 1):
        lo = 1 << max(1, int(c*(k-1)**2) - 3)
        hi = 1 << max(1, int(c*k*k) - 3)
        ps = primes_in(lo, hi)
        for p in ps:
            a = 0
            for j in range(1, k + 1):
                q = qs[j-1]
                if p % q == 0:
                    break
                g = primitive_root(q)
                # discrete log of p mod q
                x = 0
                y = 1
                while y != p % q:
                    y = (y * g) % q
                    x += 1
                digit = q + 1 + x  # in [q+1, 2q-1]
                a += digit * w[j-1]
            A.append(a)
    A = sorted(set(A))
    return qs, A

print("\n=== 4. Cilleruelo discrete-log construction (finite truncations) ===")
for c in (0.30, 0.382, 0.4142, 0.45, 0.49):
    try:
        qs, A = cilleruelo(4, c)
        ok, wit = is_sidon(A)
        # counting exponent from total size vs max value
        exp_total = log(len(A)) / log(max(A)) if max(A) > 1 else float('nan')
        print(f"c={c:.4f}: K=4, |A|={len(A):4d}, max={max(A):10d}, Sidon={ok}, "
              f"log|A|/log(max)={exp_total:.3f}")
        if not ok:
            print("   first collision:", wit)
    except Exception as e:
        print(f"c={c:.4f}: error {e}")

# ---------------------------------------------------------------- 5. 2D grid Sidon

def grid_sidon(p):
    """S = {(x, x^2 mod p)} in Z_p^2, mapped to x + M*y with M=2p+1."""
    S = [(x, (x*x) % p) for x in range(p)]
    M = 2*p + 1
    return sorted({x + M*y for x, y in S}), M

print("\n=== 5. 2D grid construction ===")
for p in (7, 11, 13, 17, 19):
    A, M = grid_sidon(p)
    ok, wit = is_sidon(A)
    print(f"p={p:2d}: |A|={len(A):2d}, max={max(A):3d} (~2p^2={2*p*p}), Sidon={ok}")

# ---------------------------------------------------------------- 6. block gluing with dyadic gaps

def greedy_sidon_in_interval(lo, hi, target):
    """Greedy Sidon set inside [lo,hi], trying to reach target elements."""
    A = []
    used = set()
    x = lo
    while x <= hi and len(A) < target:
        ok = True
        for a in A:
            if 2*x in used or x + a in used:
                ok = False
                break
            # also need new sums distinct among themselves: handled by used
        if ok:
            new = {2*x} | {x + a for a in A}
            used |= new
            A.append(x)
        x += 1
    return A

def glue_blocks(alpha, K):
    """Blocks at t_k = 2^k of size ~2^(alpha k), length n_k^2."""
    A = []
    used = set()
    sizes = []
    for k in range(1, K + 1):
        n = max(1, int(2 ** (alpha * k)))
        t = 1 << k
        L = n*n
        # find n elements in [t, t+L] extending A
        block = []
        x = t
        while x <= t + L and len(block) < n:
            ok = True
            for a in A:
                if 2*x in used or x + a in used:
                    ok = False; break
            if ok:
                for b in block:
                    if 2*x in used or x + b in used:
                        ok = False; break
            if ok:
                new = {2*x} | {x + a for a in A} | {x + b for b in block}
                used |= new
                block.append(x)
            x += 1
        sizes.append(len(block))
        A.extend(block)
    return A, sizes

print("\n=== 6. dyadic block gluing (greedy) ===")
for alpha in (0.30, 0.35, 0.40, 0.4142, 0.45, 0.49):
    try:
        A, sizes = glue_blocks(alpha, 9)
        ok, wit = is_sidon(A)
        print(f"alpha={alpha:.4f}: total={len(A):4d}, sizes={sizes}, Sidon={ok}")
    except Exception as e:
        print(f"alpha={alpha:.4f}: error {e}")

# ---------------------------------------------------------------- 7. random alteration

print("\n=== 7. random alteration in [1,N] ===")
random.seed(1)
for N in (500, 1000, 2000):
    for mult in (0.5, 1.0, 1.5, 2.0):
        p = mult / sqrt(N)
        A = [x for x in range(1, N+1) if random.random() < p]
        # delete one element from each collision iteratively
        for _ in range(10):
            sums = {}
            bad = set()
            for i, a in enumerate(A):
                for b in A[i:]:
                    s = a + b
                    if s in sums:
                        bad.add(a); bad.add(b)
                    else:
                        sums[s] = (a,b)
            if not bad:
                break
            A = [a for a in A if a not in bad]
        print(f"N={N:4d}, c={mult:.1f}, |A|/sqrt(N)={len(A)/sqrt(N):.3f}, "
              f"exponent={log(len(A))/log(N):.3f}")
