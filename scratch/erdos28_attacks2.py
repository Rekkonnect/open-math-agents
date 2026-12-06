"""A5: cumulative-average error for a sqrt-density set (Erdos-Fuchs scale).
A1: cap-dependent support bound values and the two-point extremal.
"""
import math


def A_count(x):
    # A = {floor(k^2/2)}; count of a <= x is #{k: k^2//2 <= x}
    if x < 0:
        return 0
    return int(math.isqrt(2 * x + 1)) + 1


def cumulative(N):
    # S(N) = sum_{n<=N} r(n) = sum_{a in A, a<=N} A(N-a)
    s = 0
    k = 0
    while True:
        a = k * k // 2
        if a > N:
            break
        s += A_count(N - a)
        k += 1
    return s


print("A5: S(N)=sum_{n<=N} r(n), A={floor(k^2/2)}")
for N in [10**2, 10**3, 10**4, 10**5, 10**6]:
    S = cumulative(N)
    # main term: c_A = sqrt(2) (A(x) ~ sqrt(2x)); c = c_A^2*pi/4 = pi/2
    main = math.pi / 2 * N
    print(f"  N={N:7d}: S/N={S/N:.6f}  main/N={math.pi/2:.6f}  "
          f"residual={S-main:.1f}  residual/sqrt(N)={(S-main)/math.sqrt(N):.2f}  "
          f"N^(1/4)={N**0.25:.1f}")

print("\nA1: support bound (sqrt(a)-sqrt(2))^2 vs fourth-order barrier 1.074")
for a in [4, 5, 6, 7, 8, 9, 10, 12, 16, 20]:
    val = (math.sqrt(a) - math.sqrt(2)) ** 2
    print(f"  a={a:2d}: bound={val:.6f}  exceeds 1.07403: {val > 1.07403}")
