"""Structure of the 231 deletion graphs F - {u,v}.

Classifies them up to isomorphism, reports bipartition sizes, connectivity,
C4 counts, distinguished vertex roles, and the number of 'doubled triples'
(triples of points with >=2 common witnesses).  This is the exact family H
must avoid for K_2 v H to be F-free.
"""

import sys
from itertools import combinations
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
import networkx as nx
from jlib import *

# ---------------------------------------------------------------------------
# Build all deletions on a common 22-index ground set, then induced on keep.
# ---------------------------------------------------------------------------

def deletion_adj(drop):
    return adj_from_F_minus(drop)


def to_nx(adj, n, keep=None):
    if keep is None:
        keep = list(range(n))
    g = nx.Graph()
    g.add_nodes_from(keep)
    for i, u in enumerate(keep):
        for v in keep[i + 1:]:
            if (adj[u] >> v) & 1:
                g.add_edge(u, v)
    return g


class Deletion:
    def __init__(self, pair, adj, keep):
        self.pair = pair
        self.adj, self.n = induced(adj, N_F, keep)
        self.keep = keep
        self.kept_names = [F_VERTS[i] for i in keep]
        # local index -> global index
        self.loc2glob = {i: keep[i] for i in range(len(keep))}
        self.deg = degrees(self.adj, self.n)
        self.e = sum(self.deg) // 2
        self.comps = components(self.adj, self.n)
        self.bip = bipartition(self.adj, self.n)
        self.c4 = c4_count(self.adj, self.n)
        from collections import defaultdict
        cnt = defaultdict(int)
        for z in range(self.n):
            nb = [v for v in range(self.n) if (self.adj[z] >> v) & 1]
            for tri in combinations(nb, 3):
                cnt[tri] += 1
        self.triple_cnt = cnt
        self.doubled = [t for t, c in cnt.items() if c >= 2]
        self.max_triple_mult = max(cnt.values()) if cnt else 0


dels = []
for u, v in combinations(range(N_F), 2):
    adj, keep = deletion_adj((u, v))
    dels.append(Deletion((u, v), adj, keep))

# ---------------------------------------------------------------------------
# Isomorphism classes
# ---------------------------------------------------------------------------

graphs = [to_nx(d.adj, d.n) for d in dels]
rep_of = list(range(len(dels)))
for i in range(len(dels)):
    if rep_of[i] != i:
        continue
    gi = graphs[i]
    for j in range(i + 1, len(dels)):
        if rep_of[j] != j:
            continue
        if graphs[j].number_of_nodes() != gi.number_of_nodes():
            continue
        if graphs[j].number_of_edges() != gi.number_of_edges():
            continue
        if sorted(dict(graphs[j].degree()).values()) != sorted(dict(gi.degree()).values()):
            continue
        gm = nx.algorithms.isomorphism.GraphMatcher(gi, graphs[j])
        if gm.is_isomorphic():
            rep_of[j] = i

classes = {}
for i, r in enumerate(rep_of):
    classes.setdefault(r, []).append(i)

print(f"deletions: {len(dels)}   isomorphism classes: {len(classes)}")
print()

def describe(d):
    pt_roles = []
    for g in d.loc2glob.values():
        nm = F_VERTS[g]
        if nm in F_POINTS:
            deg = sum(1 for e in F_EDGES if nm in e)
            pt_roles.append((nm, deg))
    pair_names = tuple(F_VERTS[g] for g in d.pair)
    b = d.bip
    bstr = f"{len(b[0])}/{len(b[1])}" if b else "non-bip"
    return (f"pair({pair_names[0]},{pair_names[1]}) n={d.n} e={d.e} "
            f"comp_sizes={[len(c) for c in d.comps]} bip={bstr} C4s={d.c4} "
            f"doubled_triples={len(d.doubled)} maxmult={d.max_triple_mult} "
            f"maxdeg={max(d.deg)} mindeg={min(d.deg)}")

rows = []
for r, members in classes.items():
    d = dels[r]
    rows.append((len(members), r, d, describe(d)))

rows.sort(key=lambda x: (-x[0], x[1]))
for cnt, r, d, text in rows:
    print(f"[{cnt:3d}x] {text}")

print()
print("pair-type summary (point/witness roles):")
from collections import Counter
sig = Counter()
for d in dels:
    roles = tuple(sorted('P' if F_VERTS[g] in F_POINTS else 'W' for g in d.pair))
    sig[roles] += 1
print(dict(sig))
