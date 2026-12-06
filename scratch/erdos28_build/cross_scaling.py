"""Larger-prime cross-correlation scaling for Bhalla blocks."""
from collections import Counter
from bhalla_block import bhalla_block, is_prime


def cross_max(X, Y):
    c = Counter()
    # iterate the smaller set in the outer loop for speed
    if len(X) > len(Y):
        X, Y = Y, X
    Ys = sorted(Y)
    # simple double loop (no numpy dependency)
    for x in X:
        for y in Ys:
            c[x + y] += 1
    return max(c.values()) if c else 0, len(c)


if __name__ == "__main__":
    primes = [53, 71, 101, 127, 151, 181, 211, 251, 307]
    prev = None
    for p in primes:
        if not is_prime(p):
            continue
        A, _ = bhalla_block(p)
        if prev is not None:
            q, B = prev
            mx, distinct = cross_max(A, B)
            print(f"p={p} q={q} |A|={len(A)} |B|={len(B)} max_cross={mx} distinct={distinct}")
        prev = (p, A)
