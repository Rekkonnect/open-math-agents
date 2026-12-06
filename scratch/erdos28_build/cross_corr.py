"""Cross-correlation experiments for Bhalla blocks and packets.

For finite sets X,Y the cross representation function is
  r_{X,Y}(n) = #{(x,y) in X x Y : x + y = n}.
We measure max_n r_{X,Y}(n) for
  * blocks A(p), A(q) at the same scale,
  * packets Q(p,k), Q(q,k) with p ~ q (comparable scales),
  * packets at scales with ratio 2, 4, ...
This quantifies the cross-term obstruction to lower-density gluing.
"""

from collections import Counter
from bhalla_block import bhalla_block, is_prime


def cross_reps(X, Y):
    c = Counter()
    for x in X:
        for y in Y:
            c[x + y] += 1
    return c


def packet(p, k):
    A, _ = bhalla_block(p)
    m = 2 * p * p
    Q = set()
    for j in range(k):
        Q |= {a + j * m for a in A}
    return Q, m


def stats(name, X, Y):
    c = cross_reps(X, Y)
    mx = max(c.values()) if c else 0
    # average over the full sum range 0..maxX+maxY
    span = max(X) + max(Y) + 1
    avg = sum(c.values()) / span
    print(f"{name}: |X|={len(X)} |Y|={len(Y)} span={span} "
          f"max_cross={mx} avg_cross={avg:.3f} ratio_max_avg={mx/avg if avg else 0:.2f}")
    return mx, avg, c


if __name__ == "__main__":
    print("== blocks at comparable primes ==")
    pairs = [(13, 17), (17, 19), (13, 29), (19, 23), (23, 29), (29, 31),
             (31, 37), (37, 41), (41, 43), (43, 47)]
    for p, q in pairs:
        A, _ = bhalla_block(p)
        B, _ = bhalla_block(q)
        stats(f"A({p}) + A({q})", A, B)

    print("\n== packets (k=4) at comparable primes ==")
    for p, q in [(13, 17), (17, 19), (23, 29), (29, 31), (37, 41)]:
        P, mp = packet(p, 4)
        Q, mq = packet(q, 4)
        stats(f"Q({p},4) + Q({q},4)", P, Q)

    print("\n== packets at ratio 2 (p and 2p-ish) ==")
    for p, q in [(11, 23), (13, 29), (17, 31), (19, 37), (23, 47)]:
        P, mp = packet(p, 2)
        Q, mq = packet(q, 2)
        stats(f"Q({p},2) + Q({q},2)", P, Q)

    print("\n== packets at ratio 4 ==")
    for p, q in [(11, 43), (13, 53), (17, 67)]:
        P, mp = packet(p, 2)
        Q, mq = packet(q, 2)
        stats(f"Q({p},2) + Q({q},2)", P, Q)

    print("\n== packet vs single block at comparable scale ==")
    for p, q in [(17, 13), (29, 19), (41, 31)]:
        P, mp = packet(p, 4)
        B, _ = bhalla_block(q)
        stats(f"Q({p},4) + A({q})", P, B)
