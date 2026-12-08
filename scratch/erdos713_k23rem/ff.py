"""Generic small finite field GF(p^j), elements as coefficient tuples over F_p."""

from itertools import product


def _poly_mod(p, P, q, qdeg):
    P = P[:]
    while len(P) > qdeg:
        c = P.pop()
        if c:
            shift = len(P) - qdeg
            for i in range(qdeg):
                P[shift + i] = (P[shift + i] - c * q[i]) % p
    while len(P) < qdeg:
        P.append(0)
    return P


def _poly_mul(p, a, b, q, qdeg):
    out = [0] * max(1, len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] = (out[i + j] + x * y) % p
    return _poly_mod(p, out, q, qdeg)


def _poly_add(p, a, b):
    n = max(len(a), len(b))
    out = [0] * n
    for i in range(n):
        out[i] = ((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % p
    return out


def _poly_neg(p, a):
    return [(-x) % p for x in a]


def _eval(q, x, p):
    out = 0
    for c in reversed(q):
        out = (out * x + c) % p
    return out


def _poly_divmod(p, a, b):
    a = [x % p for x in a]
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    db = len(b) - 1
    if len(a) < len(b):
        return [0], a
    inv = pow(b[-1], -1, p)
    out = [0] * (len(a) - db)
    while len(a) >= len(b) and any(a):
        d = len(a) - 1 - db
        c = (a[-1] * inv) % p
        out[d] = c
        for i in range(len(b)):
            a[d + i] = (a[d + i] - c * b[i]) % p
        while len(a) > 1 and a[-1] == 0:
            a.pop()
    return out, a


def _irreducible(p, j):
    for tail in product(range(p), repeat=j):
        q = list(tail) + [1]
        ok = True
        for d in range(1, j // 2 + 1):
            for btail in product(range(p), repeat=d):
                b = list(btail) + [1]
                _, r = _poly_divmod(p, q, b)
                if not any(r):
                    ok = False
                    break
            if not ok:
                break
        if ok:
            return q
    raise RuntimeError("no irreducible")


class GF:
    def __init__(self, p, j=1):
        self.p = p
        self.j = j
        self.q = p ** j
        self.poly = _irreducible(p, j) if j > 1 else [0, 1]
        self.elems = []
        for code in range(p ** j):
            x = code
            c = []
            for _ in range(j):
                c.append(x % p)
                x //= p
            self.elems.append(c)
        self.index = {tuple(e): i for i, e in enumerate(self.elems)}

    def add(self, a, b):
        return _poly_add(self.p, a, b)

    def sub(self, a, b):
        return _poly_add(self.p, a, _poly_neg(self.p, b))

    def neg(self, a):
        return _poly_neg(self.p, a)

    def mul(self, a, b):
        return _poly_mul(self.p, a, b, self.poly, self.j)

    def const(self, c):
        out = [0] * self.j
        out[0] = c % self.p
        return out

    def is_zero(self, a):
        return all(x == 0 for x in a)

    def scalar(self, k, a):
        return [(k * x) % self.p for x in a]

    def pow(self, a, n):
        r = self.const(1)
        b = a[:]
        while n:
            if n & 1:
                r = self.mul(r, b)
            b = self.mul(b, b)
            n >>= 1
        return r

    def inv(self, a):
        return self.pow(a, self.q - 2)

    def zero(self):
        return [0] * self.j

    def one(self):
        return self.const(1)
