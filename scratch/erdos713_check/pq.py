"""Wang-Zhao ordinary coset host P_Q, Q=3^j, with exact finite-field arithmetic.

Vertices: (X, c) where X in F_Q and c = [Y] in F_Q/F_3 (additive quotient).
Adjacency: [Y+B] = [A X] for vertices (X,[Y]) and (A,[B]).
Representative of a coset is the vector of non-prime-field coefficients of the
field element in the power basis 1, alpha, alpha^2, ...
"""

from itertools import combinations


class GF:
    """F_{3^j} in the power basis with an explicit irreducible polynomial."""

    def __init__(self, j):
        self.j = j
        self.q = 3 ** j
        # irreducible polynomials over F_3, monic, encoded low->high
        # x^2+1 ; x^3+2x+1 ; x^4+x+2 (check below)
        polys = {
            1: [0, 1],          # x
            2: [1, 0, 1],       # x^2+1
            3: [1, 2, 0, 1],    # x^3+2x+1
            4: [2, 1, 0, 0, 1], # x^4+x+2
        }
        self.mod = polys[j]
        # reduction: x^j = -(mod[0..j-1])
        self.red = [(-self.mod[i]) % 3 for i in range(j)]

    def add(self, a, b):
        return tuple((x + y) % 3 for x, y in zip(a, b))

    def sub(self, a, b):
        return tuple((x - y) % 3 for x, y in zip(a, b))

    def neg(self, a):
        return tuple((-x) % 3 for x in a)

    def mul(self, a, b):
        j = self.j
        res = [0] * (2 * j - 1)
        for i, x in enumerate(a):
            if x:
                for k, y in enumerate(b):
                    if y:
                        res[i + k] = (res[i + k] + x * y) % 3
        # reduce degrees >= j
        for d in range(2 * j - 2, j - 1, -1):
            c = res[d]
            if c:
                res[d] = 0
                # x^d = x^(d-j) * x^j = x^(d-j) * sum red[i] x^i
                for i in range(j):
                    res[d - j + i] = (res[d - j + i] + c * self.red[i]) % 3
        return tuple(res[:j])

    def inv(self, a):
        # brute force for small q
        one = tuple([1] + [0] * (self.j - 1))
        for b in self.elements():
            if self.mul(a, b) == one:
                return b
        raise ZeroDivisionError(a)

    def elements(self):
        from itertools import product
        return [tuple(t) for t in product(range(3), repeat=self.j)]

    def zero(self):
        return tuple([0] * self.j)

    def one(self):
        return tuple([1] + [0] * (self.j - 1))

    def scalar(self, n):
        return tuple([n % 3] + [0] * (self.j - 1))

    def is_zero(self, a):
        return all(x == 0 for x in a)

    def coset(self, a):
        """Coset of a modulo the prime field F_3: nonconstant coefficients."""
        return tuple(a[1:])

    def rep(self, c):
        """Canonical representative of the coset c."""
        return tuple([0] + list(c))


def build_pq(j):
    F = GF(j)
    q = F.q
    cosets = [tuple(t) for t in __import__('itertools').product(range(3), repeat=j - 1)]
    # vertices: (X, c)
    verts = [(X, c) for X in F.elements() for c in cosets]
    idx = {v: i for i, v in enumerate(verts)}
    n = len(verts)
    adj = [0] * n
    loops = []
    for i, (X, c) in enumerate(verts):
        for A in F.elements():
            # [B] = [A X] - c
            t = F.coset(F.mul(A, X))
            cprime = tuple((t[k] - c[k]) % 3 for k in range(j - 1))
            k = idx[(A, cprime)]
            if k == i:
                loops.append(i)
            adj[i] |= 1 << k
    return F, verts, idx, adj, loops


def popcount(x):
    return x.bit_count()


def stats(j, do_completions=True, max_pairs=None):
    F, verts, idx, adj, loops = build_pq(j)
    n = len(verts)
    print(f"Q={F.q} j={j} n={n} loops={len(loops)}")
    degs = [popcount(a) for a in adj]
    print("  degrees:", sorted(set(degs)), "edges:", sum(degs) // 2)
    codeg = {}
    W = 0
    L = 0
    M = 0
    M3 = 0
    comp_hist = {}
    c_hist = {}
    checked = 0
    for u, v in combinations(range(n), 2):
        C = adj[u] & adj[v]
        c = popcount(C)
        c_hist[c] = c_hist.get(c, 0) + 1
        if c <= 2:
            L += 1
        ncomp = 0
        if do_completions and c > 0:
            zbits = 0
            # a completion z (z != u,v) has >=2 neighbours in C
            for z in range(n):
                if z == u or z == v:
                    continue
                if popcount(adj[z] & C) >= 2:
                    zbits |= 1 << z
            ncomp = popcount(zbits)
        comp_hist[ncomp] = comp_hist.get(ncomp, 0) + 1
        if ncomp >= 2:
            M += 1
            W += c
            if c == 3:
                M3 += 1
        checked += 1
        if max_pairs and checked >= max_pairs:
            break
    print("  codegree histogram:", dict(sorted(c_hist.items())))
    print("  completion-count histogram:", dict(sorted(comp_hist.items())))
    print(f"  |L|={L} |M|={M} |M3|={M3} W={W} n^2={n*n} W/n^2={W/(n*n):.6f}")
    S = sum(c * cnt for c, cnt in c_hist.items())
    rhs = 3 * (n * (n - 1) // 2) - (2 / 3) * L + (3 / 5) * M3
    # high excess omitted (c>3 in M); report it separately
    excess = 0
    # recompute exact RHS including high excess
    # (we did not store per-pair c for M; redo quickly)
    hi = 0
    for u, v in combinations(range(n), 2):
        C = adj[u] & adj[v]
        c = popcount(C)
        if c > 3:
            ncomp = 0
            for z in range(n):
                if z == u or z == v:
                    continue
                if popcount(adj[z] & C) >= 2:
                    ncomp += 1
            if ncomp >= 2:
                hi += c - 3
    rhs_exact = 3 * (n * (n - 1) // 2) - (2 / 3) * L + hi + (3 / 5) * M3
    print(f"  S={S}  3C(n,2)={3*(n*(n-1)//2)}  RHS_bound={rhs_exact}  S<=RHS: {S<=rhs_exact}")
    return dict(n=n, W=W, L=L, M=M, M3=M3, c_hist=c_hist, comp_hist=comp_hist, S=S,
                loops=len(loops), edges=sum(degs) // 2)


if __name__ == "__main__":
    import sys
    j = int(sys.argv[1]) if len(sys.argv) > 1 else 2
    stats(j)
