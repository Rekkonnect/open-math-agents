"""Small F_{3^j} arithmetic for the B_Q hosts (checker scratch)."""


def poly_mod(p, q, qdeg):
    """Remainder of polynomial p (coeff list, low first) mod q (monic deg qdeg)."""
    p = p[:]
    while len(p) > qdeg:
        c = p.pop()
        if c:
            shift = len(p) - qdeg
            for i in range(qdeg):
                p[shift + i] = (p[shift + i] - c * q[i]) % 3
    while len(p) < qdeg:
        p.append(0)
    return p


def poly_mul(a, b, q, qdeg):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] = (out[i + j] + x * y) % 3
    return poly_mod(out, q, qdeg)


def poly_add(a, b):
    n = max(len(a), len(b))
    out = [0] * n
    for i in range(n):
        out[i] = ((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % 3
    return out


def poly_neg(a):
    return [(-x) % 3 for x in a]


def find_irreducible(j):
    """Find a monic irreducible degree-j polynomial over F_3 by brute force."""
    from itertools import product
    for tail in product(range(3), repeat=j):
        q = [tail[i] for i in range(j)] + [1]
        # test irreducibility: no roots and no factor of lower degree; brute
        # force over all monic divisors is fine for the small j used here.
        if not has_root(q, j):
            if j <= 2 or irreducible_bruteforce(q, j):
                return q
    raise RuntimeError("no irreducible found")


def eval_poly(q, x):
    out = 0
    for c in reversed(q):
        out = (out * x + c) % 3
    return out


def has_root(q, deg):
    return any(eval_poly(q, x) == 0 for x in range(3))


def poly_divmod(a, b):
    a = a[:]
    db = len(b) - 1
    inv = pow(b[-1], -1, 3)
    out = [0] * max(0, len(a) - db)
    while len(a) >= len(b) and any(a):
        d = len(a) - db
        c = (a[-1] * inv) % 3
        out[d] = c
        for i in range(len(b)):
            a[d + i] = (a[d + i] - c * b[i]) % 3
        while a and a[-1] == 0:
            a.pop()
    return out, a


def irreducible_bruteforce(q, deg):
    from itertools import product
    for d in range(1, deg // 2 + 1):
        for tail in product(range(3), repeat=d):
            b = list(tail) + [1]
            _, r = poly_divmod(q, b)
            if not any(r):
                return False
    return True


class F3j:
    def __init__(self, j):
        self.j = j
        self.q = find_irreducible(j)
        self.qdeg = j
        self.elems = []
        for code in range(3 ** j):
            x = code
            c = []
            for _ in range(j):
                c.append(x % 3)
                x //= 3
            self.elems.append(c)
        self.index = {tuple(e): i for i, e in enumerate(self.elems)}

    def add(self, a, b):
        return poly_add(a, b)

    def sub(self, a, b):
        return poly_add(a, poly_neg(b))

    def mul(self, a, b):
        return poly_mul(a, b, self.q, self.qdeg)

    def neg(self, a):
        return poly_neg(a)

    def const(self, c):
        out = [0] * self.j
        out[0] = c % 3
        return out

    def nonconst(self, a):
        """The unique coset representative with constant coefficient 0."""
        out = a[:]
        out[0] = 0
        return out

    def scalar(self, k, a):
        return [(k * x) % 3 for x in a]

    def zero(self):
        return [0] * self.j
