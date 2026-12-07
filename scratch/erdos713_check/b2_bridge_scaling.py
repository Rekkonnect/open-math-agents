"""B2 counterexample by bridge scaling.

G(N, alpha) = P_Q(N)  --bridge--  K_{9,M},  M = alpha * N.

F is 2-connected, so every F-copy lies in a 2-connected block; the bridge is
a cut edge.  P_Q is F-free and K_{9,M} is F-free, hence G is F-free.

e = e(P_Q) + 9M + 1,
W = 9 C(M,2) + O(M)  (the P_Q part has W=0; cross terms are lower order),
m = N + M + 9.

With N = Q^2/3 and e(P_Q) = Q(Q^2-3)/6:

  e/m^{3/2} -> (sqrt(3)/2) / (1+alpha)^{3/2},
  W/m^2     -> (9/2) alpha^2 / (1+alpha)^2.

For every fixed alpha > 0, W = Theta(m^2) and e = omega(m), but the
coefficient is below sqrt(3)/2 by a constant gap.  As alpha -> 0 the
coefficient approaches sqrt(3)/2 while W/m^2 -> 0.  Thus B2 (W=Omega(m^2)
=> e=O(m)) fails, and even "high W => coefficient bounded away from
sqrt(3)/2" fails.  The correct statement must be relative to the
coefficient gap (B2-quant) or the extremal coefficient (W-ext).
"""

import math


def params(q, alpha, t=4):
    # P_Q
    N = q * q // 3  # Q^2/3 for Q=3^j; for general q use round
    N = (q * q) // 3
    ePQ = q * (q * q - 3) // 6
    M = max(1, int(alpha * N))
    m = N + M + 9
    e = ePQ + 9 * M + 1
    W = 9 * M * (M - 1) // 2
    return dict(q=q, N=N, M=M, m=m, e=e, W=W,
                coeff=e / m ** 1.5, Wn2=W / m ** 2,
                gap=math.sqrt(3) / 2 - e / m ** 1.5)


if __name__ == "__main__":
    print(f"{'q':>5} {'N':>10} {'alpha':>7} {'M':>10} {'m':>11} {'e':>14} "
          f"{'coeff':>8} {'gap':>8} {'W/m^2':>8}")
    for q in (27, 81, 243, 729):
        for alpha in (1.0, 0.5, 0.2, 0.1, 0.05, 0.01):
            d = params(q, alpha)
            print(f"{d['q']:>5} {d['N']:>10} {alpha:>7.2f} {d['M']:>10} {d['m']:>11} "
                  f"{d['e']:>14} {d['coeff']:>8.4f} {d['gap']:>8.4f} {d['Wn2']:>8.4f}")
        print()
    print("asymptotic: coeff -> (sqrt3/2)/(1+alpha)^{3/2}, W/m^2 -> 4.5 alpha^2/(1+alpha)^2")
    print("gap ~ (3 sqrt3 / 4) alpha, W/m^2 ~ (8/3) gap^2 for small alpha")
