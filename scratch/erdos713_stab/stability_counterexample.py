"""The literal 'stability to a constant-codegree-3 graph' is false: P_Q.

P_Q is the Wang-Zhao coset host: V = F_Q x (F_Q/F_3), and (X,[Y]) ~ (A,[B])
iff [Y+B] = [A X], loops deleted.  Facts used (Wang-Zhao Prop. 2.1, verified
here for Q=9,27 with exact F_Q arithmetic):

  * two distinct vertices in the same column (same first coordinate X) have
    no common neighbour, hence codegree 0;
  * two vertices in different columns have exactly 3 common neighbours.

Therefore:
  * P_Q has all but Q*C(Q/3,2) = O(Q^3) = o(n^2) pairs of codegree 3;
  * every induced subgraph with two vertices in one column has a pair of
    codegree 0, so a constant-codegree-3 induced subgraph uses at most one
    vertex per column and has at most Q = o(n) vertices;
  * P_Q is F-free (Wang-Zhao Prop. 2.1) and W(P_Q) = 0 (unique completion
    z = -x-y; verified for Q=9,27).

So P_Q is near-constant-codegree-3 at the extremal coefficient, is F-free
with W=0, but has no induced subgraph of size omega(n) that is
constant-codegree-3.  The structural 'stability to a constant-codegree-3
graph' statement fails on P_Q; the correct extraction is the partial Steiner
triple system / group model of Wang-Zhao Lemma 3.2.

The GF class and build_pq are adapted from
scratch/erdos713_check/pq.py (checker file) and kept self-contained here.

Run: python scratch/erdos713_stab/stability_counterexample.py
"""
from itertools import combinations, product


class GF:
    """F_{3^j} in the power basis with an explicit irreducible polynomial."""

    def __init__(self, j):
        self.j = j
        self.q = 3 ** j
        polys = {
            1: [0, 1],
            2: [1, 0, 1],          # x^2+1
            3: [1, 2, 0, 1],       # x^3+2x+1
            4: [2, 1, 0, 0, 1],    # x^4+x+2
        }
        self.mod = polys[j]
        self.red = [(-self.mod[i]) % 3 for i in range(j)]

    def add(self, a, b):
        return tuple((x + y) % 3 for x, y in zip(a, b))

    def mul(self, a, b):
        j = self.j
        res = [0] * (2 * j - 1)
        for i, x in enumerate(a):
            if x:
                for k, y in enumerate(b):
                    if y:
                        res[i + k] = (res[i + k] + x * y) % 3
        for d in range(2 * j - 2, j - 1, -1):
            c = res[d]
            if c:
                res[d] = 0
                for i in range(j):
                    res[d - j + i] = (res[d - j + i] + c * self.red[i]) % 3
        return tuple(res[:j])

    def elements(self):
        return [tuple(t) for t in product(range(3), repeat=self.j)]

    def coset(self, a):
        return tuple(a[1:])

    def zero(self):
        return tuple([0] * self.j)


def build_pq(j):
    F = GF(j)
    cosets = [tuple(t) for t in product(range(3), repeat=j - 1)]
    verts = [(X, c) for X in F.elements() for c in cosets]
    idx = {v: i for i, v in enumerate(verts)}
    n = len(verts)
    adj = [0] * n
    loops = 0
    for i, (X, c) in enumerate(verts):
        for A in F.elements():
            t = F.coset(F.mul(A, X))
            cprime = tuple((t[k] - c[k]) % 3 for k in range(j - 1))
            k = idx[(A, cprime)]
            if k == i:
                loops += 1
            adj[i] |= 1 << k
    return F, verts, adj, loops


def popcount(x):
    return x.bit_count()


def analysis(j):
    F, verts, adj, loops = build_pq(j)
    n = len(adj)
    Q = F.q
    e = sum(popcount(a) for a in adj) // 2
    same = cross = 0
    bad = []
    cdist = {}
    for u, v in combinations(range(n), 2):
        c = popcount(adj[u] & adj[v])
        cdist[c] = cdist.get(c, 0) + 1
        if verts[u][0] == verts[v][0]:
            same += 1
            if c != 0:
                bad.append((u, v, c))
        else:
            cross += 1
            if c != 3:
                bad.append((u, v, c))
    # completions and W
    M = W = 0
    compdist = {}
    for u, v in combinations(range(n), 2):
        C = adj[u] & adj[v]
        if C == 0:
            cnt = 0
        else:
            cnt = 0
            for z in range(n):
                if z == u or z == v:
                    continue
                if popcount(adj[z] & C) >= 2:
                    cnt += 1
        compdist[cnt] = compdist.get(cnt, 0) + 1
        if cnt >= 2:
            M += 1
            W += popcount(C)
    total = same + cross
    lines = [
        f"Q={Q} (j={j}): n={n} e={e} columns={Q} column_size={Q//3} loops={loops}",
        f"  pairs: same-column={same} cross-column={cross} total={total}",
        f"  codegree distribution: {dict(sorted(cdist.items()))}",
        f"  violations of (same-column -> 0, cross-column -> 3): {len(bad)}",
        f"  completion distribution: {dict(sorted(compdist.items()))}",
        f"  |M|={M} W={W}  (P_Q has unique completions: expect 0,0)",
        f"  same-column defect fraction = {same/total:.8f};  1/Q = {1/Q:.8f};  Q/n = {Q/n:.8f}",
        f"  upper bound on a constant-codegree-3 induced subgraph: {Q} vertices = o(n)",
    ]
    return lines


def main():
    all_lines = []
    for j in (2, 3):
        all_lines += analysis(j)
    open("scratch/erdos713_stab/stability_counterexample.out", "w",
         encoding="utf-8").write("\n".join(all_lines) + "\n")
    print("\n".join(all_lines))


if __name__ == "__main__":
    main()
