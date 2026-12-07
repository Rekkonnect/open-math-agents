"""Explicit construction check for the column-confinement claim:
two outside vertices sharing 4 core neighbours in one column create F."""

import random
import sys
from pq import build_pq, GF


def label_sum(F, labels):
    X = F.zero()
    c = tuple(0 for _ in range(F.j - 1))
    for (Xv, cv) in labels:
        X = F.add(X, Xv)
        c = tuple((c[k] + cv[k]) % 3 for k in range(F.j - 1))
    return (X, c)


def neg(F, lab):
    X, c = lab
    return (F.neg(X), tuple((-x) % 3 for x in c))


def sub(F, a, b):
    return label_sum(F, [a, neg(F, b)])


def common_witnesses(F, verts, adj, triple):
    # triple: vertex indices; return indices of common neighbours
    C = adj[triple[0]] & adj[triple[1]] & adj[triple[2]]
    return [k for k in range(len(verts)) if (C >> k) & 1]


def try_construct(j, seed=0, trials=20000):
    F, verts, idx, adj, loops = build_pq(j)
    N = len(verts)
    adjS = [a & ~(1 << i) for i, a in enumerate(adj)]
    # group by column
    cols = {}
    for i, v in enumerate(verts):
        cols.setdefault(v[0], []).append(i)
    rng = random.Random(seed)
    # choose a column with at least 4 vertices
    bigcols = [c for c in cols.values() if len(c) >= 4]
    if not bigcols:
        print("no column with >=4 vertices")
        return None
    C = bigcols[0]
    # find q,c,f,x in C with f != -q-c
    found = None
    for q, c_, f in __import__('itertools').combinations(C, 3):
        lab_q, lab_c, lab_f = verts[q], verts[c_], verts[f]
        if label_sum(F, [lab_q, lab_c, lab_f]) != (F.zero(), tuple(0 for _ in range(F.j - 1))):
            found = (q, c_, f)
            break
    if not found:
        print("no non-zero-sum triple in column")
        return None
    q, c_, f = found
    print(f"Q={F.q}: q,c,f = {verts[q]}, {verts[c_]}, {verts[f]}, sum={label_sum(F,[verts[q],verts[c_],verts[f]])}")
    # w1,w2 are new outside vertices adjacent to q,c,f,x; in the construction
    # they are the two witnesses of qcf.  We do not need x further.
    for t in range(trials):
        b = rng.randrange(N)
        e = rng.randrange(N)
        if len({b, e, q, c_, f}) < 5:
            continue
        lab_q, lab_c, lab_f = verts[q], verts[c_], verts[f]
        lab_b, lab_e = verts[b], verts[e]
        # a = q+e-b, p=-q-e, r=-b-c, s=b+c-e, t=-q-c = f (by zero-sum)
        lab_a = label_sum(F, [lab_q, lab_e, neg(F, lab_b)])
        lab_p = label_sum(F, [neg(F, lab_q), neg(F, lab_e)])
        lab_r = label_sum(F, [neg(F, lab_b), neg(F, lab_c)])
        lab_s = label_sum(F, [lab_b, lab_c, neg(F, lab_e)])
        # find indices
        if lab_a not in idx or lab_p not in idx or lab_r not in idx or lab_s not in idx:
            continue
        a, p, r, s = idx[lab_a], idx[lab_p], idx[lab_r], idx[lab_s]
        pts = {q, c_, f, a, b, e, p, r, s}
        if len(pts) < 9:
            continue
        triples = [(a, b, p), (e, p, q), (b, c_, r), (e, r, s), (a, s, f)]
        # collect common witnesses
        wits = []
        ok = True
        for tri in triples:
            W = [k for k in common_witnesses(F, verts, adjS, tri) if k not in pts]
            if len(W) < 2:
                ok = False
                break
            wits.append(W)
        if not ok:
            continue
        # choose 2 per triple, all distinct and avoiding points
        import itertools
        for choice in itertools.product(*[list(itertools.combinations(W, 2)) for W in wits]):
            flat = [x for pair in choice for x in pair]
            if len(set(flat)) == 10 and not (set(flat) & pts):
                print("  FOUND F with b,e =", b, e)
                print("  points", [verts[i] for i in [q,c_,f,a,b,e,p,r,s]])
                print("  witness pairs", [[verts[x] for x in pair] for pair in choice])
                return (q, c_, f, a, b, e, p, r, s, choice)
    print("  no construction found in", trials, "trials")
    return None


if __name__ == "__main__":
    for j in (3,):
        try_construct(j, seed=1, trials=5000)
