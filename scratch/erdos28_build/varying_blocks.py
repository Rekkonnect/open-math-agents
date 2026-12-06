"""Door B: six scale-varying block families, exact max r and coverage.

All sets are built as A = union_j (Q_j + x_j), with x_j = M_j unless noted.
The representation function is computed exactly by FFT on the indicator of A.
"""
import sys, math
sys.path.insert(0, "scratch/erdos28_build")
import numpy as np
from scipy.signal import fftconvolve
from bhalla_block import bhalla_block, choose_m, is_prime
from offset_random import primes_ratio


def packet(p, k, m=None):
    A, _ = bhalla_block(p, m=m)
    mm = 2 * p * p
    Q = np.array(sorted({a + j * mm for j in range(k) for a in A}), dtype=np.int64)
    return Q, k * mm


def exact_stats(A, lo=None, hi=None, C=3):
    A = np.unique(np.array(sorted(A), dtype=np.int64))
    if hi is None:
        hi = 2 * int(A.max())
    a = np.zeros(hi + 1, dtype=np.float64)
    a[A[A <= hi]] = 1.0
    c = fftconvolve(a, a)
    c = np.rint(c).astype(np.int64)
    r = c[:hi + 1]
    if lo is None:
        lo = 0
    seg = r[lo:]
    return dict(size=len(A), maxr=int(r.max()), cov=int(np.count_nonzero(seg)),
                tot=len(seg), maxcov=int(r.max()))


def family_fixed(primes, k=4):
    parts = []
    for p in primes:
        Q, M = packet(p, k)
        parts.append(Q + M)
    return np.concatenate(parts), [packet(p, k)[1] for p in primes]


def family_vary_m(primes, ms, k=4):
    parts = []
    for p, m in zip(primes, ms):
        Q, M = packet(p, k, m=m)
        parts.append(Q + M)
    return np.concatenate(parts), [packet(p, k)[1] for p in primes]


def family_vary_k(primes, ks, m=2):
    parts = []
    Ms = []
    for p, k in zip(primes, ks):
        Q, M = packet(p, k, m=m)
        parts.append(Q + M)
        Ms.append(M)
    return np.concatenate(parts), Ms


def family_nested_same_p(p, ks):
    parts = []
    Ms = []
    for k in ks:
        Q, M = packet(p, k, m=2)
        parts.append(Q + M)
        Ms.append(M)
    return np.concatenate(parts), Ms


def family_random_thin(primes, k=4, keep=0.5, seed=0):
    rng = np.random.default_rng(seed)
    parts = []
    Ms = []
    for p in primes:
        Q, M = packet(p, k)
        Q = Q[rng.random(len(Q)) < keep]
        parts.append(Q + M)
        Ms.append(M)
    return np.concatenate(parts), Ms


def family_alternating_m(primes, ms, k=4):
    return family_vary_m(primes, ms, k)


def admissible_ms(p):
    out = []
    for m in range(2, p):
        if pow(m, (p - 1) // 2, p) != p - 1:
            continue
        if (m + 1) % p == 0 or (3 * m + 1) % p == 0 or (m + 3) % p == 0:
            continue
        out.append(m)
    return out


def family_selfsimilar(primes, k=4, levels=3):
    """Nested super-block: B_{j+1} = B_j u (B_j + shift), then place copies."""
    B, M = packet(primes[0], k)
    Ms = [M]
    shift = M
    for lev in range(levels):
        B = np.unique(np.concatenate([B, B + shift]))
        shift *= 2
        Ms.append(shift)
    return B + Ms[-1], Ms


def family_dsz(moduli):
    parts = []
    Ms = []
    for m in moduli:
        A = set(range(20)) | {(20 * j) % m for j in range(20)}
        A = np.array(sorted(A), dtype=np.int64)
        parts.append(A + m)
        Ms.append(m)
    return np.concatenate(parts), Ms


if __name__ == "__main__":
    k = 4
    primes = primes_ratio(101, 6, (4.0 / 3.0) ** 0.5)
    print("primes", primes)
    families = {}
    A, Ms = family_fixed(primes, k)
    families["fixed m=2"] = (A, Ms)
    ms = []
    for j, p in enumerate(primes):
        adm = admissible_ms(p)
        ms.append(adm[j % len(adm)] if adm else choose_m(p))
    families["vary m"] = family_vary_m(primes, ms, k)
    ks = [2, 3, 4, 5, 6, 7]
    families["increasing k"] = family_vary_k(primes, ks)
    families["decreasing k"] = family_vary_k(primes, list(reversed(ks)))
    families["nested same p"] = family_nested_same_p(101, [2, 3, 4, 5, 6, 7])
    families["random thin 50%"] = family_random_thin(primes, k, 0.5)
    families["self-similar"] = family_selfsimilar(primes, k, levels=3)
    families["DSZ m=40.."] = family_dsz([40, 41, 43, 47, 53, 59])

    for name, (A, Ms) in families.items():
        hi = 4 * max(Ms) + 10
        st = exact_stats(A, lo=0, hi=hi)
        print(f"{name:20s} |A|={st['size']:6d} maxr={st['maxr']:5d} "
              f"coverage={st['cov']}/{st['tot']}={st['cov']/st['tot']:.4f}", flush=True)
